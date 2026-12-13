module

public import RhoFloor.Mul5EntanglementMCFloor

/-!
# Wave 38-Mac — General Bit-Parallel Tier-1 Zero-SAT Engine, Theorem 33.1 (Homomorphism Drop-by-1), Hyperplane Restriction, `G(n_a, n_b)` Symmetries, & Explicit 17-AND `Mul_6` Circuit

This core module supplies the complete, zero-gap, pure-kernel Lean 4
machinery for the unconditional world record **`14 ≤ MC(Mul_6 : 𝔽₂¹² → 𝔽₂¹¹) ≤ 17`** (and full-`B₂`
transfer `14 ≤ C_{B_2}^{nl}(Mul_6)`), with `#print axioms` strictly `⊆ [propext, Classical.choice, Quot.sound]`:

1. **Section 1 — `OneSlackSealed` & Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one`):**
   - Arbitrary-depth, arbitrary-feedback Homomorphism Drop-by-1 theorem reducing 2-slack closure
     (`r₁ + 3 ≤ C.mcSize` and `r₁ + 3 ≤ C.nonlinearGateCount`) to `OneSlackSealed` on affine
     restrictions `φ : (Fin d' → Bool) → (Fin d → Bool)`.
2. **Section 2 — General Alternating Quadratic Forms, Exact ANF `deg_2 / deg_3 / deg_4`, Pfaffians, & RREF Dual Lemma:**
   - Universal alternating quadratic map `quadFunOfAlt`, exact `deg_4`, `deg_3`, `deg_2` product
     formulas, zero-`det` `4×4` & `6×6` Pfaffian rank bounds, discrete-derivative divisibility
     (`eq_mul_of_mul_eq_zero_quad`), and the RREF dual-annihilator spanning lemma.
3. **Section 3 — Packed Bit-Parallel `Tier1Cert`, `SigTrie` `checkTier1Cert`, & Master Soundness (`oneSlackSealed_of_tier1Cert`)**
4. **Section 4 — Hyperplane Embeddings, Translation Invariance, `G(n_a, n_b)` Symmetries, & Q-Orb Embeddings**
5. **Section 5 — Explicit `17`-AND `Mul_6` Bilinear Circuit (`polyMulF2_6_mc_le_17`)**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Mul6ExactMC14Core

open scoped BigOperators Matrix
open RhoFloor.CircuitDefs
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.BeyondDegreeMCFloor
open RhoFloor.WalshDivisibilityMCFloor
open RhoFloor.GradedQuotientMCFloor
open RhoFloor.SecpBeyond256MCFloor
open RhoFloor.Mul5EntanglementMCFloor

/-! ## Section 1: Basic `ZMod 2` / `polySubspace` Utilities, `OneSlackSealed`, & Theorem 33.1 -/

theorem z2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem z2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

theorem z2_mul_self (a : ZMod 2) : a * a = a := by
  rcases z2_eq_zero_or_one a with rfl | rfl <;> decide

theorem f2fun_add_self {d : ℕ} (f : F2Fun d) : f + f = 0 := by
  funext x; exact z2_add_self (f x)

theorem f2fun_mul_self {d : ℕ} (f : F2Fun d) : f * f = f := by
  funext x; exact z2_mul_self (f x)

theorem boolToZ2_inj {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem monomialEvalZ2_singleton {d : ℕ} (k : Fin d) (x : Fin d → Bool) :
    monomialEvalZ2 ({k} : Finset (Fin d)) x = boolToZ2 (x k) := by
  simp [monomialEvalZ2]

theorem monomialEvalZ2_pair {d : ℕ} {a b : Fin d} (hab : a ≠ b) (x : Fin d → Bool) :
    monomialEvalZ2 ({a, b} : Finset (Fin d)) x = boolToZ2 (x a) * boolToZ2 (x b) := by
  simp [monomialEvalZ2, hab]

theorem monomialEvalZ2_mul {d : ℕ} (S T : Finset (Fin d)) :
    monomialEvalZ2 S * monomialEvalZ2 T = monomialEvalZ2 (S ∪ T) := by
  funext x
  exact monomialEvalZ2_union S T x

theorem polySubspace_mono {d a b : ℕ} (hab : a ≤ b) :
    polySubspace d a ≤ polySubspace d b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, rfl⟩
  exact monomialEvalZ2_mem_polySubspace (hS.trans hab)

theorem polySubspace_mul_mem {d a b : ℕ} {f g : F2Fun d}
    (hf : f ∈ polySubspace d a) (hg : g ∈ polySubspace d b) :
    f * g ∈ polySubspace d (a + b) := by
  refine Submodule.span_induction (p := fun u _ => u * g ∈ polySubspace d (a + b)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨A, hA, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ => monomialEvalZ2 A * v ∈ polySubspace d (a + b)) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨B, hB, rfl⟩
      rw [monomialEvalZ2_mul]
      exact monomialEvalZ2_mem_polySubspace ((Finset.card_union_le A B).trans (Nat.add_le_add hA hB))
    · simp
    · intro v₁ v₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
    · intro r v _ hv; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv
  · simp
  · intro u₁ u₂ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

theorem polySubspace_one_eq_affineSubspace (d : ℕ) :
    polySubspace d 1 = affineSubspace d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨S, hS, rfl⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]
      have h1f : monomialEvalZ2 (∅ : Finset (Fin d)) = (1 : F2Fun d) := by
        funext x; simp [monomialEvalZ2]
      rw [h1f]; exact one_mem_affineSubspace d
    · rcases Finset.card_eq_one.mp h1 with ⟨k, rfl⟩
      have hk : monomialEvalZ2 ({k} : Finset (Fin d)) = fun x => boolToZ2 (x k) := by
        funext x; exact monomialEvalZ2_singleton k x
      rw [hk]; exact coord_mem_affineSubspace d k
  · exact affineSubspace_le_polySubspace (by decide)

theorem mem_polySubspace_iff_f2Degree_le {d k : ℕ} (f : F2Fun d) :
    f ∈ polySubspace d k ↔ f2Degree (f2ToBool f) ≤ k := by
  constructor
  · intro hf
    rw [f2Degree_le_iff]
    intro S hne
    by_contra hgt
    have hlt : k < S.card := by omega
    have hker : polySubspace d k ≤ LinearMap.ker (anfCoeffAt S) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨A, hA, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ∑ x ∈ f2Cube S, monomialEvalZ2 A x = 0
      rw [f2MonomialCoeff_monomial]
      have hne' : A ≠ S := fun h => by rw [h] at hA; omega
      simp [hne']
    have hz : anfCoeffAt S f = 0 := LinearMap.mem_ker.mp (hker hf)
    rw [← boolFunToZ2_f2ToBool f, anfCoeffAt_boolFunToZ2] at hz
    exact hne hz
  · intro hdeg
    rw [← boolFunToZ2_f2ToBool f]
    exact boolFunToZ2_mem_polySubspace_of_f2Degree_le hdeg

theorem anfCoeffAt_eq_zero_of_mem_polySubspace {d k : ℕ} {S : Finset (Fin d)}
    (hS : k < S.card) {f : F2Fun d} (hf : f ∈ polySubspace d k) :
    anfCoeffAt S f = 0 := by
  rw [← boolFunToZ2_f2ToBool f]
  exact anfCoeffAt_eq_zero_of_f2Degree_le hS ((mem_polySubspace_iff_f2Degree_le f).mp hf)

theorem mem_polySubspace_of_anfCoeffAt_eq_zero {d k : ℕ} {f : F2Fun d}
    (h : ∀ S : Finset (Fin d), k < S.card → anfCoeffAt S f = 0) :
    f ∈ polySubspace d k := by
  rw [mem_polySubspace_iff_f2Degree_le, f2Degree_le_iff]
  intro S hne
  by_contra hgt
  have hlt : k < S.card := by omega
  have hz := h S hlt
  rw [← boolFunToZ2_f2ToBool f, anfCoeffAt_boolFunToZ2] at hz
  exact hne hz

theorem anfCoeffAt_monomialEvalZ2 {d : ℕ} (S T : Finset (Fin d)) :
    anfCoeffAt S (monomialEvalZ2 T) = if T = S then 1 else 0 := by
  change ∑ x ∈ f2Cube S, monomialEvalZ2 T x = if T = S then 1 else 0
  exact f2MonomialCoeff_monomial T S

theorem linForm_mem_affineSubspace {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w ∈ affineSubspace d := by
  have heq : linForm w = ∑ k : Fin d, w k • (fun x : Fin d → Bool => boolToZ2 (x k)) := by
    funext x; simp [linForm]
  rw [heq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (coord_mem_affineSubspace d k)

theorem constFun_mem_affineSubspace {d : ℕ} (c : ZMod 2) :
    constFun (d := d) c ∈ affineSubspace d := by
  have heq : constFun (d := d) c = c • (1 : F2Fun d) := by funext x; simp [constFun]
  rw [heq]
  exact Submodule.smul_mem _ _ (one_mem_affineSubspace d)

theorem affineSubspace_eq_const_add_linForm {d : ℕ} {f : F2Fun d}
    (hf : f ∈ affineSubspace d) :
    ∃ (c : ZMod 2) (w : Fin d → ZMod 2), f = constFun c + linForm w := by
  refine Submodule.span_induction (p := fun u _ => ∃ c w, u = constFun c + linForm w)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨idx, rfl⟩
    refine Fin.cases ?_ ?_ idx
    · exact ⟨1, 0, by funext x; simp [affineBasis, constFun, linForm]⟩
    · intro k
      refine ⟨0, Pi.single k 1, ?_⟩
      funext x
      simp only [affineBasis, Pi.add_apply, constFun, linForm, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
  · exact ⟨0, 0, by funext x; simp [constFun, linForm]⟩
  · rintro u v _ _ ⟨cu, wu, rfl⟩ ⟨cv, wv, rfl⟩
    exact ⟨cu + cv, wu + wv, by
      funext x; simp [constFun, linForm, add_mul, Finset.sum_add_distrib]; ring⟩
  · rintro r u _ ⟨cu, wu, rfl⟩
    exact ⟨r * cu, r • wu, by
      funext x; simp [constFun, linForm, mul_add, Finset.mul_sum, mul_assoc]⟩

theorem linForm_eq_sum {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w = ∑ k : Fin d, w k • monomialEvalZ2 ({k} : Finset (Fin d)) := by
  funext x
  simp [linForm, monomialEvalZ2_singleton]

/-! ### 1.1 Affine Maps, Ring Homomorphism Pullback, `OneSlackSealed`, & Theorem 33.1 -/

/-- An `𝔽₂`-affine map `φ : (Fin d' → Bool) → (Fin d → Bool)`: every output coordinate is affine. -/
def IsAffineMap {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) : Prop :=
  ∀ i : Fin d, (fun y : Fin d' → Bool => boolToZ2 (φ y i)) ∈ affineSubspace d'

/-- Pointwise pullback along `φ` as a ring homomorphism `F2Fun d →+* F2Fun d'`. -/
def pullbackRingHom {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) :
    F2Fun d →+* F2Fun d' where
  toFun := fun f y => f (φ y)
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

/-- Pointwise pullback along `φ` as a `ZMod 2`-linear map `F2Fun d →ₗ[ZMod 2] F2Fun d'`. -/
def pullbackLin {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) :
    F2Fun d →ₗ[ZMod 2] F2Fun d' where
  toFun := fun f y => f (φ y)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

@[simp] theorem pullbackLin_apply {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool))
    (f : F2Fun d) (y : Fin d' → Bool) :
    pullbackLin φ f y = f (φ y) := rfl

@[simp] theorem pullbackLin_mul {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool))
    (f g : F2Fun d) :
    pullbackLin φ (f * g) = pullbackLin φ f * pullbackLin φ g := rfl

@[simp] theorem pullbackLin_one {d' d : ℕ} (φ : (Fin d' → Bool) → (Fin d → Bool)) :
    pullbackLin φ (1 : F2Fun d) = (1 : F2Fun d') := rfl

theorem pullbackLin_mem_polySubspace {d' d k : ℕ} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hφ : IsAffineMap φ) {f : F2Fun d} (hf : f ∈ polySubspace d k) :
    pullbackLin φ f ∈ polySubspace d' k := by
  refine Submodule.span_induction
    (p := fun u _ => pullbackLin φ u ∈ polySubspace d' k) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    have hprod : ∀ (T : Finset (Fin d)),
        pullbackLin φ (monomialEvalZ2 T) ∈ polySubspace d' T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          have h1 : pullbackLin φ (monomialEvalZ2 (∅ : Finset (Fin d))) =
              monomialEvalZ2 (∅ : Finset (Fin d')) := by
            funext y; simp [monomialEvalZ2]
          rw [h1]; exact monomialEvalZ2_mem_polySubspace le_rfl
      | @insert a s ha ih =>
          have hstep : pullbackLin φ (monomialEvalZ2 (insert a s)) =
              (fun y => boolToZ2 (φ y a)) * pullbackLin φ (monomialEvalZ2 s) := by
            funext y; simp [monomialEvalZ2, Finset.prod_insert ha]
          rw [hstep, Finset.card_insert_of_notMem ha, add_comm]
          have ha1 : (fun y => boolToZ2 (φ y a)) ∈ polySubspace d' 1 := by
            rw [polySubspace_one_eq_affineSubspace]; exact hφ a
          exact polySubspace_mul_mem ha1 ih
    exact polySubspace_mono hS (hprod S)
  · exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro r u _ hu; rw [map_smul]; exact Submodule.smul_mem _ r hu

theorem pullbackLin_mem_affineSubspace {d' d : ℕ} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hφ : IsAffineMap φ) {f : F2Fun d} (hf : f ∈ affineSubspace d) :
    pullbackLin φ f ∈ affineSubspace d' := by
  rw [← polySubspace_one_eq_affineSubspace] at hf ⊢
  exact pullbackLin_mem_polySubspace hφ hf

theorem pullbackLin_ambientSubspace_le {d' d r₁ : ℕ}
    {φ : (Fin d' → Bool) → (Fin d → Bool)} (hφ : IsAffineMap φ)
    (F : (Fin d → Bool) → Fin r₁ → Bool) :
    Submodule.map (pullbackLin φ) (ambientSubspace F) ≤ ambientSubspace (fun y => F (φ y)) := by
  rw [Submodule.map_le_iff_le_comap]
  apply sup_le
  · intro f hf
    exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hφ hf)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)

theorem pullbackLin_rk2Closure_le {d' d : ℕ}
    {φ : (Fin d' → Bool) → (Fin d → Bool)} (hφ : IsAffineMap φ)
    {A : Submodule (ZMod 2) (F2Fun d)} {A' : Submodule (ZMod 2) (F2Fun d')}
    (hA : Submodule.map (pullbackLin φ) A ≤ A') :
    Submodule.map (pullbackLin φ) (rk2Closure A) ≤ rk2Closure A' := by
  rw [Submodule.map_le_iff_le_comap]
  apply sup_le
  · intro f hf
    exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hφ hf)
  · apply Submodule.span_le.mpr
    rintro f ⟨hfA, a, b, ha, hb, rfl⟩
    refine Submodule.mem_sup_right (Submodule.subset_span ?_)
    refine ⟨hA ⟨a * b, hfA, rfl⟩, pullbackLin φ a, pullbackLin φ b,
      pullbackLin_mem_affineSubspace hφ ha, pullbackLin_mem_affineSubspace hφ hb, rfl⟩

/-- **1-Slack Closure Sealing Predicate (`OneSlackSealed`):**
A quadratic ambient subspace `A ≤ polySubspace d 2` containing `affineSubspace d` is 1-slack sealed
if `¬ A ≤ rk2Closure A` and EVERY 1-slack escape product `u * v ∉ A` (`u, v ∈ rk2Closure A`) admits
a proper multiplicatively closed trap `W` inside `A ⊔ span {u * v}`. -/
def OneSlackSealed {d : ℕ} (A : Submodule (ZMod 2) (F2Fun d)) : Prop :=
  affineSubspace d ≤ A ∧
  A ≤ polySubspace d 2 ∧
  ¬ A ≤ rk2Closure A ∧
  ∀ u ∈ rk2Closure A, ∀ v ∈ rk2Closure A, u * v ∉ A →
    ∃ W : Submodule (ZMod 2) (F2Fun d),
      rk2Closure A ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (A ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ A ≤ W

/-- `OneSlackSealed` is invariant under any `𝔽₂`-affine bijection `e : (Fin d' → Bool) ≃ (Fin d → Bool)`. -/
theorem oneSlackSealed_of_affineEquiv {d' d : ℕ}
    (e : (Fin d' → Bool) ≃ (Fin d → Bool))
    (he : IsAffineMap e) (he_inv : IsAffineMap e.symm)
    {A : Submodule (ZMod 2) (F2Fun d)} {A' : Submodule (ZMod 2) (F2Fun d')}
    (hA_eq : A' = Submodule.map (pullbackLin e) A)
    (hSeal : OneSlackSealed A) :
    OneSlackSealed A' := by
  obtain ⟨hAff, hP2, hProp, hOne⟩ := hSeal
  have hcomp_l : ∀ f : F2Fun d, pullbackLin e.symm (pullbackLin e f) = f := fun f => by
    funext x; simp
  have hcomp_r : ∀ g : F2Fun d', pullbackLin e (pullbackLin e.symm g) = g := fun g => by
    funext y; simp
  have hmap_inv : Submodule.map (pullbackLin e.symm) A' = A := by
    rw [hA_eq]
    ext f
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; rwa [hcomp_l]
    · intro hf; exact ⟨pullbackLin e f, ⟨f, hf, rfl⟩, hcomp_l f⟩
  have hAff' : affineSubspace d' ≤ A' := by
    intro f hf
    rw [hA_eq]
    exact ⟨pullbackLin e.symm f, hAff (pullbackLin_mem_affineSubspace he_inv hf), hcomp_r f⟩
  have hP2' : A' ≤ polySubspace d' 2 := by
    rw [hA_eq]
    rintro _ ⟨f, hf, rfl⟩
    exact pullbackLin_mem_polySubspace he (hP2 hf)
  have hrk2_eq : rk2Closure A' = Submodule.map (pullbackLin e) (rk2Closure A) := by
    apply le_antisymm
    · intro f hf
      have h1 : pullbackLin e.symm f ∈ rk2Closure A :=
        pullbackLin_rk2Closure_le he_inv (le_of_eq hmap_inv) ⟨f, hf, rfl⟩
      exact ⟨pullbackLin e.symm f, h1, hcomp_r f⟩
    · exact pullbackLin_rk2Closure_le he (le_of_eq hA_eq.symm)
  have hProp' : ¬ A' ≤ rk2Closure A' := by
    intro hle
    apply hProp
    intro f hf
    have h1 : pullbackLin e f ∈ rk2Closure A' := hle (by rw [hA_eq]; exact ⟨f, hf, rfl⟩)
    rw [hrk2_eq] at h1
    rcases h1 with ⟨g, hg, hge⟩
    have : g = f := by
      have := congrArg (pullbackLin e.symm) hge
      rwa [hcomp_l, hcomp_l] at this
    exact this ▸ hg
  refine ⟨hAff', hP2', hProp', ?_⟩
  intro u hu v hv huv_not
  rw [hrk2_eq] at hu hv
  rcases hu with ⟨u₀, hu₀, rfl⟩
  rcases hv with ⟨v₀, hv₀, rfl⟩
  have huv₀_not : u₀ * v₀ ∉ A := by
    intro hmem
    apply huv_not
    rw [hA_eq]
    exact ⟨u₀ * v₀, hmem, rfl⟩
  obtain ⟨W₀, hVW₀, hW₀Cl, hW₀Prop⟩ := hOne u₀ hu₀ v₀ hv₀ huv₀_not
  refine ⟨Submodule.map (pullbackLin e) W₀, ?_, ?_, ?_⟩
  · apply sup_le
    · rw [hrk2_eq]
      exact Submodule.map_mono (le_sup_left.trans hVW₀)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨u₀ * v₀, hVW₀ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), rfl⟩
  · intro x hx y hy hxy
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases hy with ⟨y₀, hy₀, rfl⟩
    have hxy₀ : x₀ * y₀ ∈ A ⊔ Submodule.span (ZMod 2) {u₀ * v₀} := by
      rcases Submodule.mem_sup.mp hxy with ⟨a', ha', s', hs', heq⟩
      rw [hA_eq] at ha'
      rcases ha' with ⟨a₀, ha₀, rfl⟩
      rcases Submodule.mem_span_singleton.mp hs' with ⟨c, rfl⟩
      have hback : x₀ * y₀ = a₀ + c • (u₀ * v₀) := by
        have := congrArg (pullbackLin e.symm) heq
        simpa [map_add, map_smul, hcomp_l] using this.symm
      rw [hback]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ha₀)
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))
    exact ⟨x₀ * y₀, hW₀Cl x₀ hx₀ y₀ hy₀ hxy₀, rfl⟩
  · intro hle
    apply hW₀Prop
    intro f hf
    have h1 : pullbackLin e f ∈ Submodule.map (pullbackLin e) W₀ :=
      hle (by rw [hA_eq]; exact ⟨f, hf, rfl⟩)
    rcases h1 with ⟨g, hg, hge⟩
    have : g = f := by
      have := congrArg (pullbackLin e.symm) hge
      rwa [hcomp_l, hcomp_l] at this
    exact this ▸ hg

private theorem finrank_span_range_le_core {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (v : Fin m → V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ m := by
  let ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun c => ∑ i : Fin m, c i • v i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hrange : LinearMap.range ψ = Submodule.span (ZMod 2) (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      show ∑ i : Fin m, c i • v i ∈ Submodule.span (ZMod 2) (Set.range v)
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp [ψ]⟩
  rw [← hrange]
  calc Module.finrank (ZMod 2) (LinearMap.range ψ)
      ≤ Module.finrank (ZMod 2) (Fin m → ZMod 2) := LinearMap.finrank_range_le ψ
    _ = m := by simp

private theorem finrank_mcProgramWireSpace_le_core {d g : ℕ} (P : MCProgram d g) :
    Module.finrank (ZMod 2) (mcProgramWireSpace P) ≤ d + 1 + g := by
  unfold mcProgramWireSpace
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace d)
    (Submodule.span (ZMod 2) (Set.range (mcProgramGateFuns P)))
  have h2 := affineSubspace_finrank_le d
  have h3 := finrank_span_range_le_core (mcProgramGateFuns P)
  omega

private theorem ambientSubspace_le_wireSpace_core {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    ambientSubspace F ≤ mcProgramWireSpace C.program := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have heq : boolFunToZ2 (fun x => F x j) = boolFunToZ2 (fun x => C.eval x j) := by
    funext x; simp [boolFunToZ2, congrFun (hC x) j]
  dsimp only
  rw [heq]
  exact mcCircuit_outputs_mem_wireSpace C j

private theorem finrank_sup_span_singleton_core {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V]
    (A : Submodule (ZMod 2) V) {g : V} (hg : g ∉ A) :
    Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g}) =
      Module.finrank (ZMod 2) A + 1 := by
  have hg0 : g ≠ 0 := fun h => hg (h ▸ A.zero_mem)
  have hinf : A ⊓ Submodule.span (ZMod 2) {g} = ⊥ := by
    apply le_antisymm _ bot_le
    intro x ⟨hxA, hxg⟩
    rcases Submodule.mem_span_singleton.mp hxg with ⟨c, rfl⟩
    rcases z2_eq_zero_or_one c with rfl | rfl
    · simp
    · rw [one_smul] at hxA
      exact absurd hxA hg
  have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g}) = 1 :=
    finrank_span_singleton hg0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span (ZMod 2) {g})
  rw [hinf, finrank_bot, add_zero, hspan] at hsum
  exact hsum

private theorem exists_extra_generator_of_codim_le_one {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    {A B : Submodule (ZMod 2) V} (hAB : A ≤ B)
    (hdim : Module.finrank (ZMod 2) B ≤ Module.finrank (ZMod 2) A + 1) :
    ∃ h : V, B ≤ A ⊔ Submodule.span (ZMod 2) {h} := by
  by_cases hEq : B ≤ A
  · exact ⟨0, hEq.trans le_sup_left⟩
  · obtain ⟨h, hhB, hhA⟩ := IsConcreteLE.not_le_iff_exists.mp hEq
    refine ⟨h, ?_⟩
    have hle : A ⊔ Submodule.span (ZMod 2) {h} ≤ B := by
      apply sup_le hAB
      rw [Submodule.span_singleton_le_iff_mem]
      exact hhB
    have hrk := finrank_sup_span_singleton_core A hhA
    have hEq2 : A ⊔ Submodule.span (ZMod 2) {h} = B :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    exact le_of_eq hEq2.symm

private theorem sup_span_singleton_eq_of_mem_not_mem {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V]
    {A : Submodule (ZMod 2) V} {h z : V}
    (hz : z ∈ A ⊔ Submodule.span (ZMod 2) {h}) (hzA : z ∉ A) :
    A ⊔ Submodule.span (ZMod 2) {h} = A ⊔ Submodule.span (ZMod 2) {z} := by
  rcases Submodule.mem_sup.mp hz with ⟨a, ha, s, hs, rfl⟩
  rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
  rcases z2_eq_zero_or_one c with rfl | rfl
  · exfalso; apply hzA; simpa using ha
  · rw [one_smul]
    have h_eq : h = a + (a + h) := by
      have haa : a + a = 0 := by
        have h2 : (2 : ZMod 2) = 0 := by decide
        have := two_smul (ZMod 2) a
        rw [h2, zero_smul] at this
        exact this.symm
      rw [← add_assoc, haa, zero_add]
    apply le_antisymm
    · apply sup_le le_sup_left
      rw [Submodule.span_singleton_le_iff_mem]
      have hmem : a + (a + h) ∈ A ⊔ Submodule.span (ZMod 2) {a + h} :=
        Submodule.add_mem _ (Submodule.mem_sup_left ha)
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (a + h)))
      rwa [← h_eq] at hmem
    · apply sup_le le_sup_left
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ha)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self h))

/-- **Theorem 33.1 (Homomorphism Drop-by-1 Theorem — Arbitrary Depth & Arbitrary Feedback):**
Let `F : (Fin d → Bool) → Fin r₁ → Bool` be a quadratic map (`ambientSubspace F ≤ polySubspace d 2`)
with `finrank (ambientSubspace F) = d + 1 + r₁` and `¬ ambientSubspace F ≤ rk2Closure (ambientSubspace F)`.
If for EVERY candidate first escape gate `g₁ = u₁ * v₁ ∉ ambientSubspace F` (`u₁, v₁ ∈ rk2Closure (ambientSubspace F)`)
there exists an `𝔽₂`-affine map `φ : (Fin d' → Bool) → (Fin d → Bool)` such that:
1. **Absorption:** `pullbackLin φ (u₁ * v₁) ∈ rk2Closure (ambientSubspace (fun y => F (φ y)))`, and
2. **1-Slack Sealing:** `OneSlackSealed (ambientSubspace (fun y => F (φ y)))`,
then EVERY unrestricted `MCCircuit d r₁` computing `F` satisfies **`r₁ + 3 ≤ C.mcSize`**! -/
theorem mc_ge_of_homomorphism_drop_by_one {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hP2 : ambientSubspace F ≤ polySubspace d 2)
    (hProper : ¬ ambientSubspace F ≤ rk2Closure (ambientSubspace F))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hDrop : ∀ u₁ ∈ rk2Closure (ambientSubspace F), ∀ v₁ ∈ rk2Closure (ambientSubspace F),
      u₁ * v₁ ∉ ambientSubspace F →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin d → Bool)),
        IsAffineMap φ ∧
        pullbackLin φ (u₁ * v₁) ∈ rk2Closure (ambientSubspace (fun y => F (φ y))) ∧
        OneSlackSealed (ambientSubspace (fun y => F (φ y))))
    (C : MCCircuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 3 ≤ C.mcSize := by
  by_contra hlt
  have hsz : C.mcSize ≤ r₁ + 2 := by omega
  let A : Submodule (ZMod 2) (F2Fun d) := ambientSubspace F
  let Vstar : Submodule (ZMod 2) (F2Fun d) := rk2Closure A
  have hAff : affineSubspace d ≤ Vstar := le_sup_left
  have hClosed : IsMulClosedIn A Vstar := rk2Closure_isMulClosedIn le_sup_left hP2
  have hA_le : A ≤ mcProgramWireSpace C.program := ambientSubspace_le_wireSpace_core F C hC
  have hW_rk : Module.finrank (ZMod 2) (mcProgramWireSpace C.program) ≤ d + 1 + C.mcSize :=
    finrank_mcProgramWireSpace_le_core C.program
  -- At least one gate must lie outside `Vstar`.
  have hex : ∃ k : ℕ, ∃ hk : k < C.mcSize, mcProgramGateFuns C.program ⟨k, hk⟩ ∉ Vstar := by
    by_contra hall
    push Not at hall
    have hW_le : mcProgramWireSpace C.program ≤ Vstar := by
      apply sup_le hAff
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      exact hall t.val t.isLt
    exact hProper (hA_le.trans hW_le)
  classical
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk₀, hnotV⟩ := Nat.find_spec hex
  have hmin : ∀ s : Fin C.mcSize, s.val < k₀ → mcProgramGateFuns C.program s ∈ Vstar := by
    intro s hs
    by_contra hns
    exact Nat.find_min hex hs ⟨s.isLt, hns⟩
  let t₀ : Fin C.mcSize := ⟨k₀, hk₀⟩
  let g₁ : F2Fun d := mcProgramGateFuns C.program t₀
  obtain ⟨u₁, v₁, hu₁, hv₁, hprod₁⟩ := mcProgram_gate_is_prod_earlier C.program t₀
  have hpre₁ : affineSubspace d ⊔
      Submodule.span (ZMod 2)
        (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₀.val}) ≤ Vstar := by
    apply sup_le hAff
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    exact hmin s hs
  have hu₁V : u₁ ∈ Vstar := hpre₁ hu₁
  have hv₁V : v₁ ∈ Vstar := hpre₁ hv₁
  have hg₁_not_A : g₁ ∉ A := by
    intro hgA
    have : g₁ ∈ Vstar := by
      rw [show g₁ = u₁ * v₁ from hprod₁]
      exact hClosed u₁ hu₁V v₁ hv₁V (by rwa [← hprod₁])
    exact hnotV this
  -- Codimension of `A ⊔ span {g₁}` in `mcProgramWireSpace C.program` is at most 1.
  have hAg₁_le : A ⊔ Submodule.span (ZMod 2) {g₁} ≤ mcProgramWireSpace C.program := by
    apply sup_le hA_le
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨t₀, rfl⟩)
  have hAg₁_rk : Module.finrank (ZMod 2) ↥(A ⊔ Submodule.span (ZMod 2) {g₁}) = d + 1 + r₁ + 1 := by
    rw [finrank_sup_span_singleton_core A hg₁_not_A, hIndep]
  obtain ⟨h, hWire_le⟩ := exists_extra_generator_of_codim_le_one hAg₁_le (by omega)
  -- Apply the drop-by-1 hypothesis to `g₁ = u₁ * v₁`.
  have hu₁v₁_not_A : u₁ * v₁ ∉ A := by rwa [← hprod₁]
  obtain ⟨d', φ, hφ, hAbsorb, hSeal⟩ := hDrop u₁ hu₁V v₁ hv₁V hu₁v₁_not_A
  obtain ⟨hAffK, hP2K, hPropK, hOneK⟩ := hSeal
  let AK : Submodule (ZMod 2) (F2Fun d') := ambientSubspace (fun y => F (φ y))
  let VK : Submodule (ZMod 2) (F2Fun d') := rk2Closure AK
  have hClosedK : IsMulClosedIn AK VK := rk2Closure_isMulClosedIn hAffK hP2K
  have hVK_le_AK : VK ≤ AK := by
    apply sup_le hAffK
    apply Submodule.span_le.mpr
    rintro f ⟨hfA, _⟩
    exact hfA
  -- Define restricted wire subspace `U := affineSubspace d' ⊔ map (pullbackLin φ) (mcProgramWireSpace C.program)`.
  let U : Submodule (ZMod 2) (F2Fun d') :=
    affineSubspace d' ⊔ Submodule.map (pullbackLin φ) (mcProgramWireSpace C.program)
  have hAK_le_U : AK ≤ U := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hjA : boolFunToZ2 (fun x => F x j) ∈ A :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
    exact Submodule.mem_sup_right ⟨boolFunToZ2 (fun x => F x j), hA_le hjA, rfl⟩
  have hU_le : U ≤ AK ⊔ Submodule.span (ZMod 2) {pullbackLin φ h} := by
    apply sup_le (hAffK.trans le_sup_left)
    rw [Submodule.map_le_iff_le_comap]
    refine hWire_le.trans (sup_le (sup_le ?_ ?_) ?_)
    · intro f hfA
      exact Submodule.mem_sup_left (pullbackLin_ambientSubspace_le hφ F ⟨f, hfA, rfl⟩)
    · rw [Submodule.span_singleton_le_iff_mem]
      change pullbackLin φ g₁ ∈ AK ⊔ Submodule.span (ZMod 2) {pullbackLin φ h}
      rw [show g₁ = u₁ * v₁ from hprod₁]
      exact Submodule.mem_sup_left (hVK_le_AK hAbsorb)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  -- At least one restricted gate `pullbackLin φ (mcProgramGateFuns C.program t)` must exit `VK`.
  have hexK : ∃ k : ℕ, ∃ hk : k < C.mcSize,
      pullbackLin φ (mcProgramGateFuns C.program ⟨k, hk⟩) ∉ VK := by
    by_contra hall
    push Not at hall
    have hU_le_VK : U ≤ VK := by
      apply sup_le le_sup_left
      rw [Submodule.map_le_iff_le_comap]
      apply sup_le
      · intro f hf; exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hφ hf)
      · apply Submodule.span_le.mpr
        rintro _ ⟨t, rfl⟩
        exact hall t.val t.isLt
    exact hPropK (hAK_le_U.trans hU_le_VK)
  let k₁ : ℕ := Nat.find hexK
  obtain ⟨hk₁, hnotVK⟩ := Nat.find_spec hexK
  have hminK : ∀ s : Fin C.mcSize, s.val < k₁ →
      pullbackLin φ (mcProgramGateFuns C.program s) ∈ VK := by
    intro s hs
    by_contra hns
    exact Nat.find_min hexK hs ⟨s.isLt, hns⟩
  let t₁ : Fin C.mcSize := ⟨k₁, hk₁⟩
  let z₁ : F2Fun d' := pullbackLin φ (mcProgramGateFuns C.program t₁)
  obtain ⟨L₁, R₁, hL₁, hR₁, hprod₂⟩ := mcProgram_gate_is_prod_earlier C.program t₁
  have hpre₂ : ∀ f ∈ affineSubspace d ⊔
      Submodule.span (ZMod 2)
        (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₁.val}),
      pullbackLin φ f ∈ VK := by
    intro f hf
    have hle : Submodule.map (pullbackLin φ) (affineSubspace d ⊔
        Submodule.span (ZMod 2)
          (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t₁.val})) ≤ VK := by
      rw [Submodule.map_le_iff_le_comap]
      apply sup_le
      · intro a ha; exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hφ ha)
      · apply Submodule.span_le.mpr
        rintro _ ⟨s, hs, rfl⟩
        exact hminK s hs
    exact hle ⟨f, hf, rfl⟩
  have hL₁K : pullbackLin φ L₁ ∈ VK := hpre₂ L₁ hL₁
  have hR₁K : pullbackLin φ R₁ ∈ VK := hpre₂ R₁ hR₁
  have hz₁_eq : z₁ = pullbackLin φ L₁ * pullbackLin φ R₁ := by
    change pullbackLin φ (mcProgramGateFuns C.program t₁) = _
    rw [hprod₂]; rfl
  have hz₁_not_AK : z₁ ∉ AK := by
    intro hzA
    apply hnotVK
    change z₁ ∈ VK
    rw [hz₁_eq] at hzA ⊢
    exact hClosedK _ hL₁K _ hR₁K hzA
  have hz₁_mem_U : z₁ ∈ U :=
    Submodule.mem_sup_right ⟨mcProgramGateFuns C.program t₁,
      Submodule.mem_sup_right (Submodule.subset_span ⟨t₁, rfl⟩), rfl⟩
  have hAmb_eq : AK ⊔ Submodule.span (ZMod 2) {pullbackLin φ h} =
      AK ⊔ Submodule.span (ZMod 2) {z₁} :=
    sup_span_singleton_eq_of_mem_not_mem (hU_le hz₁_mem_U) hz₁_not_AK
  have hU_le_z₁ : U ≤ AK ⊔ Submodule.span (ZMod 2) {z₁} := hAmb_eq ▸ hU_le
  -- Apply `OneSlackSealed` to `pullbackLin φ L₁ * pullbackLin φ R₁`.
  have hLR_not_AK : pullbackLin φ L₁ * pullbackLin φ R₁ ∉ AK := by rwa [← hz₁_eq]
  obtain ⟨WK, hVW_K, hWK_cl, hWK_prop⟩ := hOneK _ hL₁K _ hR₁K hLR_not_AK
  rw [← hz₁_eq] at hVW_K hWK_cl
  have hAff_WK : affineSubspace d' ≤ WK :=
    (le_sup_left : affineSubspace d' ≤ VK).trans (le_sup_left.trans hVW_K)
  -- Strong induction: every restricted gate lies in `WK`.
  have hall_WK : ∀ t : Fin C.mcSize, pullbackLin φ (mcProgramGateFuns C.program t) ∈ WK := by
    intro t
    induction ht : t.val using Nat.strong_induction_on generalizing t with
    | ind k ih =>
        obtain ⟨u, v, hu, hv, hp⟩ := mcProgram_gate_is_prod_earlier C.program t
        have hpre : ∀ f ∈ affineSubspace d ⊔
            Submodule.span (ZMod 2)
              (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t.val}),
            pullbackLin φ f ∈ WK := by
          intro f hf
          have hle : Submodule.map (pullbackLin φ) (affineSubspace d ⊔
              Submodule.span (ZMod 2)
                (Set.image (mcProgramGateFuns C.program) {s : Fin C.mcSize | s.val < t.val})) ≤ WK := by
            rw [Submodule.map_le_iff_le_comap]
            apply sup_le
            · intro a ha; exact hAff_WK (pullbackLin_mem_affineSubspace hφ ha)
            · apply Submodule.span_le.mpr
              rintro _ ⟨s, hs, rfl⟩
              exact ih s.val (by rw [← ht]; exact hs) s rfl
          exact hle ⟨f, hf, rfl⟩
        have hmem_amb : pullbackLin φ (mcProgramGateFuns C.program t) ∈
            AK ⊔ Submodule.span (ZMod 2) {z₁} :=
          hU_le_z₁ (Submodule.mem_sup_right ⟨mcProgramGateFuns C.program t,
            Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩), rfl⟩)
        rw [hp, pullbackLin_mul] at hmem_amb ⊢
        exact hWK_cl _ (hpre u hu) _ (hpre v hv) hmem_amb
  have hU_le_WK : U ≤ WK := by
    apply sup_le hAff_WK
    rw [Submodule.map_le_iff_le_comap]
    apply sup_le
    · intro a ha; exact hAff_WK (pullbackLin_mem_affineSubspace hφ ha)
    · apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      exact hall_WK t
  exact hWK_prop (hAK_le_U.trans hU_le_WK)

/-- Full-`B₂` nonlinear-gate transfer of Theorem 33.1 (`mc_ge_of_homomorphism_drop_by_one`). -/
theorem b2_nonlinear_ge_of_homomorphism_drop_by_one {d r₁ : ℕ}
    (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hP2 : ambientSubspace F ≤ polySubspace d 2)
    (hProper : ¬ ambientSubspace F ≤ rk2Closure (ambientSubspace F))
    (hIndep : Module.finrank (ZMod 2) (ambientSubspace F) = d + 1 + r₁)
    (hDrop : ∀ u₁ ∈ rk2Closure (ambientSubspace F), ∀ v₁ ∈ rk2Closure (ambientSubspace F),
      u₁ * v₁ ∉ ambientSubspace F →
      ∃ (d' : ℕ) (φ : (Fin d' → Bool) → (Fin d → Bool)),
        IsAffineMap φ ∧
        pullbackLin φ (u₁ * v₁) ∈ rk2Closure (ambientSubspace (fun y => F (φ y))) ∧
        OneSlackSealed (ambientSubspace (fun y => F (φ y))))
    (C : B2Circuit d r₁) (hC : ∀ x, C.eval x = F x) :
    r₁ + 3 ≤ C.nonlinearGateCount := by
  let M : MCCircuit d r₁ := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = F x := fun x => (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mc_ge_of_homomorphism_drop_by_one F hP2 hProper hIndep hDrop M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h

/-! ## Section 2: General Alternating Quadratic Forms, Universal ANF Formulas, Pfaffians, & RREF Duality -/

/-- An alternating `d × d` matrix over `ZMod 2` (`S i i = 0` and `S i j = S j i`). -/
def IsAltMat {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) : Prop :=
  (∀ i : Fin d, S i i = 0) ∧ (∀ i j : Fin d, S i j = S j i)

/-- Pure-quadratic Boolean function `∑_{i < j} S_{i,j} x_i x_j` attached to a `d × d` matrix `S`. -/
def quadFunOfAlt {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) : F2Fun d :=
  ∑ i : Fin d, ∑ j : Fin d,
    if i.val < j.val then S i j • monomialEvalZ2 ({i, j} : Finset (Fin d)) else 0

theorem quadFunOfAlt_zero {d : ℕ} : quadFunOfAlt (0 : Matrix (Fin d) (Fin d) (ZMod 2)) = 0 := by
  unfold quadFunOfAlt
  simp

theorem quadFunOfAlt_add {d : ℕ} (S₁ S₂ : Matrix (Fin d) (Fin d) (ZMod 2)) :
    quadFunOfAlt (S₁ + S₂) = quadFunOfAlt S₁ + quadFunOfAlt S₂ := by
  unfold quadFunOfAlt
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [add_smul]

theorem quadFunOfAlt_smul {d : ℕ} (c : ZMod 2) (S : Matrix (Fin d) (Fin d) (ZMod 2)) :
    quadFunOfAlt (c • S) = c • quadFunOfAlt S := by
  unfold quadFunOfAlt
  simp_rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [smul_smul]

theorem quadFunOfAlt_mem_polySubspace {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) :
    quadFunOfAlt S ∈ polySubspace d 2 := by
  unfold quadFunOfAlt
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · exact Submodule.smul_mem _ _ (monomialEvalZ2_mem_polySubspace Finset.card_le_two)
  · exact Submodule.zero_mem _

theorem altMat_add {d : ℕ} (f g : F2Fun d) : altMat (f + g) = altMat f + altMat g := by
  ext i j; simp [altMat]

theorem altMat_smul {d : ℕ} (c : ZMod 2) (f : F2Fun d) : altMat (c • f) = c • altMat f := by
  ext i j; simp [altMat]

theorem altMat_eq_zero_of_affine {d : ℕ} {a : F2Fun d} (ha : a ∈ affineSubspace d) :
    altMat a = 0 := by
  ext i j; exact parallelogramFunctional_eq_zero_of_affine i j ha

theorem altMat_isAltMat {d : ℕ} (f : F2Fun d) : IsAltMat (altMat f) := by
  constructor
  · intro i
    simp only [altMat, Matrix.of_apply, SecpBeyond256MCFloor.parallelogramFunctional,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hbv : basisVec2 i i = fun _ => false := by
      funext k; simp [basisVec2]
    rw [hbv]
    have h1 := z2_add_self (f (fun _ => false))
    have h2 := z2_add_self (f (basisVec i))
    calc f (fun _ => false) + f (basisVec i) + f (basisVec i) + f (fun _ => false)
        = (f (fun _ => false) + f (fun _ => false)) + (f (basisVec i) + f (basisVec i)) := by ring
      _ = 0 := by rw [h1, h2, add_zero]
  · intro i j
    simp only [altMat, Matrix.of_apply, SecpBeyond256MCFloor.parallelogramFunctional,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hbv : basisVec2 i j = basisVec2 j i := by
      funext k; simp [basisVec2, Bool.xor_comm]
    rw [hbv]; ring

theorem parallelogramFunctional_eq_anfCoeffAt {d : ℕ} {i j : Fin d} (hij : i ≠ j) (f : F2Fun d) :
    SecpBeyond256MCFloor.parallelogramFunctional i j f = anfCoeffAt ({i, j} : Finset (Fin d)) f := by
  change f (fun _ => false) + f (basisVec i) + f (basisVec j) + f (basisVec2 i j) =
    ∑ x ∈ f2Cube ({i, j} : Finset (Fin d)), f x
  have hcube : f2Cube ({i, j} : Finset (Fin d)) =
      {fun _ => false, basisVec i, basisVec j, basisVec2 i j} := by
    ext x
    simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx
      cases hxi : x i <;> cases hxj : x j
      · left; funext k
        by_cases hki : k = i
        · subst hki; exact hxi
        · by_cases hkj : k = j
          · subst hkj; exact hxj
          · exact hx k (by simp [hki, hkj])
      · right; right; left; funext k
        by_cases hki : k = i
        · subst hki; simp [basisVec, hij, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [basisVec, hxj]
          · simp [basisVec, hkj, hx k (by simp [hki, hkj])]
      · right; left; funext k
        by_cases hki : k = i
        · subst hki; simp [basisVec, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [basisVec, hij.symm, hxj]
          · simp [basisVec, hki, hx k (by simp [hki, hkj])]
      · right; right; right; funext k
        by_cases hki : k = i
        · subst hki; simp [basisVec2, hij, hxi]
        · by_cases hkj : k = j
          · subst hkj; simp [basisVec2, hij.symm, hxj]
          · simp [basisVec2, hki, hkj, hx k (by simp [hki, hkj])]
    · rintro (rfl | rfl | rfl | rfl) k hk
      · rfl
      · simp [basisVec, show k ≠ i from fun h => hk (by simp [h])]
      · simp [basisVec, show k ≠ j from fun h => hk (by simp [h])]
      · simp [basisVec2, show k ≠ i from fun h => hk (by simp [h]),
          show k ≠ j from fun h => hk (by simp [h])]
  rw [hcube]
  have h0i : (fun _ : Fin d => false) ≠ basisVec i := fun h => by
    have := congrFun h i; simp [basisVec] at this
  have h0j : (fun _ : Fin d => false) ≠ basisVec j := fun h => by
    have := congrFun h j; simp [basisVec] at this
  have h0ij : (fun _ : Fin d => false) ≠ basisVec2 i j := fun h => by
    have := congrFun h i; simp [basisVec2, hij] at this
  have hij_v : basisVec i ≠ basisVec j := fun h => by
    have := congrFun h i; simp [basisVec, hij] at this
  have hi_ij : basisVec i ≠ basisVec2 i j := fun h => by
    have := congrFun h j; simp [basisVec, basisVec2, hij.symm] at this
  have hj_ij : basisVec j ≠ basisVec2 i j := fun h => by
    have := congrFun h i; simp [basisVec, basisVec2, hij] at this
  rw [Finset.sum_insert (by simp [h0i, h0j, h0ij]),
      Finset.sum_insert (by simp [hij_v, hi_ij]),
      Finset.sum_insert (by simp [hj_ij]),
      Finset.sum_singleton]
  ring

theorem altMat_quadFunOfAlt {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S) :
    altMat (quadFunOfAlt S) = S := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [(altMat_isAltMat _).1 a, hS.1 a]
  · simp only [altMat, Matrix.of_apply, parallelogramFunctional_eq_anfCoeffAt hab,
      quadFunOfAlt, map_sum]
    have hlt_or_gt : a.val < b.val ∨ b.val < a.val :=
      lt_or_gt_of_ne (fun h => hab (Fin.ext h))
    rcases hlt_or_gt with hlt | hgt
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [hlt, anfCoeffAt_monomialEvalZ2]
        · intro j _ hjb
          split_ifs with hij
          · rw [map_smul, anfCoeffAt_monomialEvalZ2]
            have hne : ({a, j} : Finset (Fin d)) ≠ {a, b} := by
              intro heq
              have hmem : j ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · omega
              · exact hjb rfl
            simp [hne]
          · simp
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · rw [map_smul, anfCoeffAt_monomialEvalZ2]
          have hne : ({i, j} : Finset (Fin d)) ≠ {a, b} := by
            intro heq
            have hi_mem : i ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
            have hj_mem : j ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
            rcases hi_mem with rfl | rfl
            · exact hia rfl
            · rcases hj_mem with rfl | rfl <;> omega
          simp [hne]
        · simp
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [hS.2 a b]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp [hgt, anfCoeffAt_monomialEvalZ2, Finset.pair_comm]
        · intro j _ hja
          split_ifs with hij
          · rw [map_smul, anfCoeffAt_monomialEvalZ2]
            have hne : ({b, j} : Finset (Fin d)) ≠ {a, b} := by
              intro heq
              have hmem : j ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · exact hja rfl
              · omega
            simp [hne]
          · simp
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro i _ hib
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · rw [map_smul, anfCoeffAt_monomialEvalZ2]
          have hne : ({i, j} : Finset (Fin d)) ≠ {a, b} := by
            intro heq
            have hi_mem : i ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
            have hj_mem : j ∈ ({a, b} : Finset (Fin d)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem
            rcases hi_mem with rfl | rfl
            · rcases hj_mem with rfl | rfl <;> omega
            · exact hib rfl
          simp [hne]
        · simp
      · intro h; exact absurd (Finset.mem_univ b) h

theorem eq_quadFunOfAlt_add_affine {d : ℕ} {f : F2Fun d} (hf : f ∈ polySubspace d 2) :
    ∃ a : F2Fun d, a ∈ affineSubspace d ∧ f = quadFunOfAlt (altMat f) + a := by
  let a : F2Fun d := f + quadFunOfAlt (altMat f)
  have ha2 : a ∈ polySubspace d 2 := Submodule.add_mem _ hf (quadFunOfAlt_mem_polySubspace _)
  have ha1 : a ∈ polySubspace d 1 := by
    refine mem_polySubspace_of_anfCoeffAt_eq_zero fun S hS => ?_
    by_cases hcard : S.card = 2
    · rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, rfl⟩
      rw [← parallelogramFunctional_eq_anfCoeffAt hij]
      change altMat a i j = 0
      simp only [a, altMat_add, altMat_quadFunOfAlt (altMat_isAltMat f), Matrix.add_apply]
      exact z2_add_self _
    · exact anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) ha2
  rw [polySubspace_one_eq_affineSubspace] at ha1
  refine ⟨a, ha1, ?_⟩
  simp only [a]
  rw [add_comm f, ← add_assoc, f2fun_add_self, zero_add]

theorem mem_affineSubspace_of_poly4_anf_zero {d : ℕ} {f : F2Fun d}
    (hf : f ∈ polySubspace d 4)
    (h4 : ∀ a b c e : Fin d, a.val < b.val → b.val < c.val → c.val < e.val →
      anfCoeffAt ({a, b, c, e} : Finset (Fin d)) f = 0)
    (h3 : ∀ a b c : Fin d, a.val < b.val → b.val < c.val →
      anfCoeffAt ({a, b, c} : Finset (Fin d)) f = 0)
    (h2 : ∀ a b : Fin d, a.val < b.val → altMat f a b = 0) :
    f ∈ affineSubspace d := by
  rw [← polySubspace_one_eq_affineSubspace]
  refine mem_polySubspace_of_anfCoeffAt_eq_zero fun S hS => ?_
  by_cases hgt4 : 4 < S.card
  · exact anfCoeffAt_eq_zero_of_mem_polySubspace hgt4 hf
  · have hcases : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hcases with hc2 | hc3 | hc4
    · have hl_len : (S.sort (· ≤ ·)).length = 2 := by rw [Finset.length_sort]; exact hc2
      have hl_sorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hl_nd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
      match hm : S.sort (· ≤ ·) with
      | [a, b] =>
          rw [hm] at hl_sorted hl_nd
          have hle : a ≤ b := (List.pairwise_cons.mp hl_sorted).1 b (by simp)
          have hne : a ≠ b := by
            have := (List.nodup_cons.mp hl_nd).1; exact fun h => this (by simp [h])
          have hab : a.val < b.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
          have hS_eq : S = {a, b} := by
            ext x
            rw [← Finset.mem_sort (r := (· ≤ ·)), hm]; simp
          rw [hS_eq, ← parallelogramFunctional_eq_anfCoeffAt hne]
          exact h2 a b hab
      | [] | [_] | _ :: _ :: _ :: _ => rw [hm] at hl_len; simp at hl_len
    · have hl_len : (S.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort]; exact hc3
      have hl_sorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hl_nd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
      match hm : S.sort (· ≤ ·) with
      | [a, b, c] =>
          rw [hm] at hl_sorted hl_nd
          have hle1 : a ≤ b := (List.pairwise_cons.mp hl_sorted).1 b (by simp)
          have hne1 : a ≠ b := fun h => (List.nodup_cons.mp hl_nd).1 (by simp [h])
          have hab : a.val < b.val := lt_of_le_of_ne hle1 (fun h => hne1 (Fin.ext h))
          have hle2 : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hl_sorted).2).1 c (by simp)
          have hne2 : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hl_nd).2).1 (by simp [h])
          have hbc : b.val < c.val := lt_of_le_of_ne hle2 (fun h => hne2 (Fin.ext h))
          have hS_eq : S = {a, b, c} := by
            ext x
            rw [← Finset.mem_sort (r := (· ≤ ·)), hm]; simp
          rw [hS_eq]; exact h3 a b c hab hbc
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rw [hm] at hl_len; simp at hl_len
    · have hl_len : (S.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort]; exact hc4
      have hl_sorted : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
      have hl_nd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
      match hm : S.sort (· ≤ ·) with
      | [a, b, c, e] =>
          rw [hm] at hl_sorted hl_nd
          have hle1 : a ≤ b := (List.pairwise_cons.mp hl_sorted).1 b (by simp)
          have hne1 : a ≠ b := fun h => (List.nodup_cons.mp hl_nd).1 (by simp [h])
          have hab : a.val < b.val := lt_of_le_of_ne hle1 (fun h => hne1 (Fin.ext h))
          have hp2 := (List.pairwise_cons.mp hl_sorted).2
          have hnd2 := (List.nodup_cons.mp hl_nd).2
          have hle2 : b ≤ c := (List.pairwise_cons.mp hp2).1 c (by simp)
          have hne2 : b ≠ c := fun h => (List.nodup_cons.mp hnd2).1 (by simp [h])
          have hbc : b.val < c.val := lt_of_le_of_ne hle2 (fun h => hne2 (Fin.ext h))
          have hp3 := (List.pairwise_cons.mp hp2).2
          have hnd3 := (List.nodup_cons.mp hnd2).2
          have hle3 : c ≤ e := (List.pairwise_cons.mp hp3).1 e (by simp)
          have hne3 : c ≠ e := fun h => (List.nodup_cons.mp hnd3).1 (by simp [h])
          have hce : c.val < e.val := lt_of_le_of_ne hle3 (fun h => hne3 (Fin.ext h))
          have hS_eq : S = {a, b, c, e} := by
            ext x
            rw [← Finset.mem_sort (r := (· ≤ ·)), hm]; simp
          rw [hS_eq]; exact h4 a b c e hab hbc hce
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rw [hm] at hl_len; simp at hl_len

/-! ### 2.1 Universal Exact ANF Formulas for `quad * quad`, `quad * lin`, and `lin * lin` -/

/-- Exact alternating wedge matrix `(u ∧ v)_{i,j} = u_i v_j + u_j v_i`. -/
def wedgeMat {d : ℕ} (u v : Fin d → ZMod 2) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => u i * v j + u j * v i

theorem wedgeMat_isAltMat {d : ℕ} (u v : Fin d → ZMod 2) : IsAltMat (wedgeMat u v) := by
  constructor
  · intro i; simp [wedgeMat, z2_add_self]
  · intro i j; simp [wedgeMat]; ring

/-- Pointwise Hadamard product `i ↦ u i * v i` (exact linear diagonal residue of `linForm u * linForm v`). -/
def hadamardVec {d : ℕ} (u v : Fin d → ZMod 2) : Fin d → ZMod 2 := fun i => u i * v i

/-- **Exact Linear × Linear Decomposition:**
`linForm u * linForm v = quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v)`. -/
theorem linForm_mul_linForm_eq {d : ℕ} (u v : Fin d → ZMod 2) :
    linForm u * linForm v = quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v) := by
  funext x
  simp only [Pi.mul_apply, Pi.add_apply, linForm, quadFunOfAlt, wedgeMat, hadamardVec,
    Matrix.of_apply, Finset.sum_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit : ∀ i : Fin d,
      (∑ j : Fin d, (u i * boolToZ2 (x i)) * (v j * boolToZ2 (x j))) =
      u i * v i * boolToZ2 (x i) +
      (∑ j : Fin d, if i.val < j.val then (u i * v j) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
      (∑ j : Fin d, if j.val < i.val then (u i * v j) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) := by
    intro i
    have hdiag : (u i * boolToZ2 (x i)) * (v i * boolToZ2 (x i)) = u i * v i * boolToZ2 (x i) := by
      calc (u i * boolToZ2 (x i)) * (v i * boolToZ2 (x i))
          = u i * v i * (boolToZ2 (x i) * boolToZ2 (x i)) := by ring
        _ = u i * v i * boolToZ2 (x i) := by rw [z2_mul_self]
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hlt_gt : (∑ j : Fin d,
        ((if i.val < j.val then u i * v j * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
         (if j.val < i.val then u i * v j * (boolToZ2 (x i) * boolToZ2 (x j)) else 0))) =
        ∑ j : Fin d, if j ≠ i then (u i * boolToZ2 (x i)) * (v j * boolToZ2 (x j)) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : j = i
      · subst hij; simp
      · rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h.symm)) with h1 | h2
        · have hnot : ¬ j.val < i.val := by omega
          simp [h1, hnot, hij]; ring
        · have hnot : ¬ i.val < j.val := by omega
          simp [h2, hnot, hij]; ring
    rw [hlt_gt, ← hdiag]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun j _ => rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin d, ∑ j : Fin d,
        if j.val < i.val then (u i * v j) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) =
      ∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val then (u j * v i) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hswap]
  have hquad : (∑ i : Fin d, ∑ j : Fin d,
        (if i.val < j.val then (u i * v j + u j * v i) • monomialEvalZ2 ({i, j} : Finset (Fin d)) else 0) x) =
      (∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val then (u i * v j) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) +
      (∑ i : Fin d, ∑ j : Fin d,
        if i.val < j.val then (u j * v i) * (boolToZ2 (x i) * boolToZ2 (x j)) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [Pi.smul_apply, smul_eq_mul, monomialEvalZ2_pair hij]
      ring
    · simp
  rw [hquad]; ring

theorem altMat_linForm_mul_linForm {d : ℕ} (u v : Fin d → ZMod 2) :
    altMat (linForm u * linForm v) = wedgeMat u v := by
  rw [linForm_mul_linForm_eq, altMat_add, altMat_quadFunOfAlt (wedgeMat_isAltMat u v),
    altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero]

private theorem anfCoeffAt_mul_monomial_of_not_subset {d : ℕ} {Q A : Finset (Fin d)}
    (hnot : ¬ A ⊆ Q) (g : F2Fun d) :
    anfCoeffAt Q (monomialEvalZ2 A * g) = 0 := by
  obtain ⟨k, hkA, hkQ⟩ := Finset.not_subset.mp hnot
  change ∑ x ∈ f2Cube Q, monomialEvalZ2 A x * g x = 0
  refine Finset.sum_eq_zero fun x hx => ?_
  have hxk : x k = false := (Finset.mem_filter.mp hx).2 k hkQ
  have hmon : monomialEvalZ2 A x = 0 := Finset.prod_eq_zero hkA (by simp [hxk, boolToZ2])
  rw [hmon, zero_mul]

private theorem anfCoeffAt_quad_mul_restrict {d : ℕ} (Q : Finset (Fin d))
    (S : Matrix (Fin d) (Fin d) (ZMod 2)) (g : F2Fun d) :
    anfCoeffAt Q (quadFunOfAlt S * g) =
      anfCoeffAt Q ((∑ i ∈ Q, ∑ j ∈ Q,
        if i.val < j.val then S i j • monomialEvalZ2 ({i, j} : Finset (Fin d)) else 0) * g) := by
  unfold quadFunOfAlt
  have hdiff : ∀ (u : Fin d → Fin d → F2Fun d),
      (∀ i j, (i ∉ Q ∨ j ∉ Q) → anfCoeffAt Q (u i j * g) = 0) →
      anfCoeffAt Q ((∑ i : Fin d, ∑ j : Fin d, u i j) * g) =
      anfCoeffAt Q ((∑ i ∈ Q, ∑ j ∈ Q, u i j) * g) := by
    intro u hu
    rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
    rw [← Finset.sum_subset (Finset.subset_univ Q)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
      rw [← Finset.sum_subset (Finset.subset_univ Q)]
      intro j _ hj; exact hu i j (Or.inr hj)
    · intro i _ hi
      rw [Finset.sum_mul, map_sum]
      exact Finset.sum_eq_zero fun j _ => hu i j (Or.inl hi)
  refine hdiff _ fun i j hij => ?_
  split_ifs with hlt
  · rw [smul_mul_assoc, map_smul, anfCoeffAt_mul_monomial_of_not_subset _ g, smul_zero]
    intro hsub
    rcases hij with hi | hj
    · exact hi (hsub (by simp))
    · exact hj (hsub (by simp))
  · simp

private theorem sum_ordered_pairs_4 {d : ℕ} {a b c e : Fin d}
    (hab : a.val < b.val) (hbc : b.val < c.val) (hce : c.val < e.val)
    {M : Type*} [AddCommMonoid M] (F : Fin d → Fin d → M) :
    (∑ i ∈ ({a, b, c, e} : Finset (Fin d)), ∑ j ∈ ({a, b, c, e} : Finset (Fin d)),
      if i.val < j.val then F i j else 0) =
    F a b + F a c + F a e + F b c + F b e + F c e := by
  have hab' : a ≠ b := fun h => by subst h; omega
  have hac' : a ≠ c := fun h => by subst h; omega
  have hae' : a ≠ e := fun h => by subst h; omega
  have hbc' : b ≠ c := fun h => by subst h; omega
  have hbe' : b ≠ e := fun h => by subst h; omega
  have hce' : c ≠ e := fun h => by subst h; omega
  have hac : a.val < c.val := lt_trans hab hbc
  have hae : a.val < e.val := lt_trans hac hce
  have hbe : b.val < e.val := lt_trans hbc hce
  have hba : ¬ b.val < a.val := by omega
  have hca : ¬ c.val < a.val := by omega
  have hcb : ¬ c.val < b.val := by omega
  have hea : ¬ e.val < a.val := by omega
  have heb : ¬ e.val < b.val := by omega
  have hec : ¬ e.val < c.val := by omega
  have h_eval : ∀ g : Fin d → M, (∑ x ∈ ({a, b, c, e} : Finset (Fin d)), g x) =
      g a + (g b + (g c + g e)) := fun g => by
    rw [Finset.sum_insert (by simp [hab', hac', hae']),
        Finset.sum_insert (by simp [hbc', hbe']),
        Finset.sum_insert (by simp [hce']), Finset.sum_singleton]
  simp_rw [h_eval]
  simp only [hab, hbc, hce, hac, hae, hbe, hba, hca, hcb, hea, heb, hec, lt_irrefl,
    ↓reduceIte, zero_add, add_zero, add_assoc]

private theorem sum_ordered_pairs_3 {d : ℕ} {a b c : Fin d}
    (hab : a.val < b.val) (hbc : b.val < c.val)
    {M : Type*} [AddCommMonoid M] (F : Fin d → Fin d → M) :
    (∑ i ∈ ({a, b, c} : Finset (Fin d)), ∑ j ∈ ({a, b, c} : Finset (Fin d)),
      if i.val < j.val then F i j else 0) =
    F a b + F a c + F b c := by
  have hab' : a ≠ b := fun h => by subst h; omega
  have hac' : a ≠ c := fun h => by subst h; omega
  have hbc' : b ≠ c := fun h => by subst h; omega
  have hac : a.val < c.val := lt_trans hab hbc
  have hba : ¬ b.val < a.val := by omega
  have hca : ¬ c.val < a.val := by omega
  have hcb : ¬ c.val < b.val := by omega
  have h_eval : ∀ g : Fin d → M, (∑ x ∈ ({a, b, c} : Finset (Fin d)), g x) =
      g a + (g b + g c) := fun g => by
    rw [Finset.sum_insert (by simp [hab', hac']),
        Finset.sum_insert (by simp [hbc']), Finset.sum_singleton]
  simp_rw [h_eval]
  simp only [hab, hbc, hac, hba, hca, hcb, lt_irrefl, ↓reduceIte, zero_add, add_zero, add_assoc]

/-- Exact `deg_4` ANF coefficient of `quadFunOfAlt S₁ * quadFunOfAlt S₂` at `{a, b, c, e}` (`a < b < c < e`). -/
theorem anfCoeffAt_quad_mul_quad_deg4 {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) (ZMod 2)}
    {a b c e : Fin d} (hab : a.val < b.val) (hbc : b.val < c.val) (hce : c.val < e.val) :
    anfCoeffAt ({a, b, c, e} : Finset (Fin d)) (quadFunOfAlt S₁ * quadFunOfAlt S₂) =
      S₁ a b * S₂ c e + S₁ c e * S₂ a b +
      S₁ a c * S₂ b e + S₁ b e * S₂ a c +
      S₁ a e * S₂ b c + S₁ b c * S₂ a e := by
  let Q : Finset (Fin d) := {a, b, c, e}
  have hQcard : Q.card = 4 := by
    have hab' : a ≠ b := fun h => by subst h; omega
    have hac' : a ≠ c := fun h => by subst h; omega
    have hae' : a ≠ e := fun h => by subst h; omega
    have hbc' : b ≠ c := fun h => by subst h; omega
    have hbe' : b ≠ e := fun h => by subst h; omega
    have hce' : c ≠ e := fun h => by subst h; omega
    simp [Q, hab', hac', hae', hbc', hbe', hce']
  rw [anfCoeffAt_quad_mul_restrict Q S₁, mul_comm, anfCoeffAt_quad_mul_restrict Q S₂, mul_comm]
  rw [sum_ordered_pairs_4 hab hbc hce, sum_ordered_pairs_4 hab hbc hce]
  have hmon : ∀ (x₁ y₁ x₂ y₂ : Fin d) (c₁ c₂ : ZMod 2),
      anfCoeffAt Q ((c₁ • monomialEvalZ2 ({x₁, y₁} : Finset (Fin d))) *
        (c₂ • monomialEvalZ2 ({x₂, y₂} : Finset (Fin d)))) =
      if ({x₁, y₁} ∪ {x₂, y₂} : Finset (Fin d)) = Q then c₁ * c₂ else 0 := fun x₁ y₁ x₂ y₂ c₁ c₂ => by
    rw [smul_mul_smul_comm, monomialEvalZ2_mul, map_smul, anfCoeffAt_monomialEvalZ2, smul_eq_mul]
    split_ifs <;> simp
  have hhit1 : ({a, b} ∪ {c, e} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit2 : ({c, e} ∪ {a, b} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit3 : ({a, c} ∪ {b, e} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit4 : ({b, e} ∪ {a, c} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit5 : ({a, e} ∪ {b, c} : Finset (Fin d)) = Q := by ext z; simp [Q]; tauto
  have hhit6 : ({b, c} ∪ {a, e} : Finset (Fin d)) = Q := by ext z; simp [Q]
  have hmiss1 : ∀ u v w : Fin d, ({u, v} ∪ {u, w} : Finset (Fin d)) ≠ Q := fun u v w h => by
    have hc := congrArg Finset.card h; rw [hQcard] at hc
    have hs : ({u, v} ∪ {u, w} : Finset (Fin d)) = {u, v, w} := by ext z; simp
    rw [hs] at hc; have := Finset.card_le_three (a := u) (b := v) (c := w); omega
  have hmiss2 : ∀ u v w : Fin d, ({u, v} ∪ {w, u} : Finset (Fin d)) ≠ Q := fun u v w h => by
    have hc := congrArg Finset.card h; rw [hQcard] at hc
    have hs : ({u, v} ∪ {w, u} : Finset (Fin d)) = {u, v, w} := by ext z; simp; tauto
    rw [hs] at hc; have := Finset.card_le_three (a := u) (b := v) (c := w); omega
  have hmiss3 : ∀ u v w : Fin d, ({v, u} ∪ {u, w} : Finset (Fin d)) ≠ Q := fun u v w h => by
    have hc := congrArg Finset.card h; rw [hQcard] at hc
    have hs : ({v, u} ∪ {u, w} : Finset (Fin d)) = {u, v, w} := by ext z; simp; tauto
    rw [hs] at hc; have := Finset.card_le_three (a := u) (b := v) (c := w); omega
  have hmiss4 : ∀ u v w : Fin d, ({v, u} ∪ {w, u} : Finset (Fin d)) ≠ Q := fun u v w h => by
    have hc := congrArg Finset.card h; rw [hQcard] at hc
    have hs : ({v, u} ∪ {w, u} : Finset (Fin d)) = {u, v, w} := by ext z; simp; tauto
    rw [hs] at hc; have := Finset.card_le_three (a := u) (b := v) (c := w); omega
  simp only [add_mul, mul_add, map_add, hmon, hhit1, hhit2, hhit3, hhit4, hhit5, hhit6,
    hmiss1, hmiss2, hmiss3, hmiss4, ↓reduceIte, zero_add, add_zero]
  ring

/-- Exact `deg_3` ANF coefficient of `quadFunOfAlt S * linForm w` at `{a, b, c}` (`a < b < c`). -/
theorem anfCoeffAt_quad_mul_lin_deg3 {d : ℕ}
    (S : Matrix (Fin d) (Fin d) (ZMod 2)) (w : Fin d → ZMod 2)
    {a b c : Fin d} (hab : a.val < b.val) (hbc : b.val < c.val) :
    anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfAlt S * linForm w) =
      S a b * w c + S a c * w b + S b c * w a := by
  let T : Finset (Fin d) := {a, b, c}
  have hab' : a ≠ b := fun h => by subst h; omega
  have hac' : a ≠ c := fun h => by subst h; omega
  have hbc' : b ≠ c := fun h => by subst h; omega
  have hTcard : T.card = 3 := by simp [T, hab', hac', hbc']
  rw [anfCoeffAt_quad_mul_restrict T S, sum_ordered_pairs_3 hab hbc]
  have hlin_rest : ∀ g : F2Fun d,
      anfCoeffAt T (g * linForm w) =
      anfCoeffAt T (g * (w a • monomialEvalZ2 ({a} : Finset (Fin d)) +
        w b • monomialEvalZ2 ({b} : Finset (Fin d)) +
        w c • monomialEvalZ2 ({c} : Finset (Fin d)))) := fun g => by
    rw [linForm_eq_sum, Finset.mul_sum, map_sum]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · rw [Finset.sum_insert (by simp [hab', hac']),
          Finset.sum_insert (by simp [hbc']), Finset.sum_singleton]
      simp only [mul_add, map_add, add_assoc]
    · intro k _ hk
      rw [mul_comm, smul_mul_assoc, map_smul, anfCoeffAt_mul_monomial_of_not_subset _ g, smul_zero]
      intro hsub; exact hk (hsub (by simp))
  rw [hlin_rest]
  have hmon : ∀ (x y k : Fin d) (c₁ c₂ : ZMod 2),
      anfCoeffAt T ((c₁ • monomialEvalZ2 ({x, y} : Finset (Fin d))) *
        (c₂ • monomialEvalZ2 ({k} : Finset (Fin d)))) =
      if ({x, y} ∪ {k} : Finset (Fin d)) = T then c₁ * c₂ else 0 := fun x y k c₁ c₂ => by
    rw [smul_mul_smul_comm, monomialEvalZ2_mul, map_smul, anfCoeffAt_monomialEvalZ2, smul_eq_mul]
    split_ifs <;> simp
  have hhit1 : ({a, b} ∪ {c} : Finset (Fin d)) = T := by ext z; simp [T]
  have hhit2 : ({a, c} ∪ {b} : Finset (Fin d)) = T := by ext z; simp [T]; tauto
  have hhit3 : ({b, c} ∪ {a} : Finset (Fin d)) = T := by ext z; simp [T]; tauto
  have hmiss1 : ∀ u v : Fin d, ({u, v} ∪ {u} : Finset (Fin d)) ≠ T := fun u v h => by
    have hc := congrArg Finset.card h; rw [hTcard] at hc
    have hs : ({u, v} ∪ {u} : Finset (Fin d)) = {u, v} := by ext z; simp
    rw [hs] at hc; have := Finset.card_le_two (a := u) (b := v); omega
  have hmiss2 : ∀ u v : Fin d, ({u, v} ∪ {v} : Finset (Fin d)) ≠ T := fun u v h => by
    have hc := congrArg Finset.card h; rw [hTcard] at hc
    have hs : ({u, v} ∪ {v} : Finset (Fin d)) = {u, v} := by ext z; simp
    rw [hs] at hc; have := Finset.card_le_two (a := u) (b := v); omega
  simp only [add_mul, mul_add, map_add, hmon, hhit1, hhit2, hhit3, hmiss1, hmiss2,
    ↓reduceIte, zero_add, add_zero]
  ring

/-- Exact `deg_3` ANF coefficient of `quadFunOfAlt S₁ * quadFunOfAlt S₂` at `{a, b, c}` (`a < b < c`). -/
theorem anfCoeffAt_quad_mul_quad_deg3 {d : ℕ}
    (S₁ S₂ : Matrix (Fin d) (Fin d) (ZMod 2))
    {a b c : Fin d} (hab : a.val < b.val) (hbc : b.val < c.val) :
    anfCoeffAt ({a, b, c} : Finset (Fin d)) (quadFunOfAlt S₁ * quadFunOfAlt S₂) =
      S₁ a b * S₂ a c + S₁ a c * S₂ a b +
      S₁ a b * S₂ b c + S₁ b c * S₂ a b +
      S₁ a c * S₂ b c + S₁ b c * S₂ a c := by
  let T : Finset (Fin d) := {a, b, c}
  have hab' : a ≠ b := fun h => by subst h; omega
  have hac' : a ≠ c := fun h => by subst h; omega
  have hbc' : b ≠ c := fun h => by subst h; omega
  have hTcard : T.card = 3 := by simp [T, hab', hac', hbc']
  rw [anfCoeffAt_quad_mul_restrict T S₁, mul_comm, anfCoeffAt_quad_mul_restrict T S₂, mul_comm]
  rw [sum_ordered_pairs_3 hab hbc, sum_ordered_pairs_3 hab hbc]
  have hmon : ∀ (x₁ y₁ x₂ y₂ : Fin d) (c₁ c₂ : ZMod 2),
      anfCoeffAt T ((c₁ • monomialEvalZ2 ({x₁, y₁} : Finset (Fin d))) *
        (c₂ • monomialEvalZ2 ({x₂, y₂} : Finset (Fin d)))) =
      if ({x₁, y₁} ∪ {x₂, y₂} : Finset (Fin d)) = T then c₁ * c₂ else 0 := fun x₁ y₁ x₂ y₂ c₁ c₂ => by
    rw [smul_mul_smul_comm, monomialEvalZ2_mul, map_smul, anfCoeffAt_monomialEvalZ2, smul_eq_mul]
    split_ifs <;> simp
  have hhit1 : ({a, b} ∪ {a, c} : Finset (Fin d)) = T := by ext z; simp [T]
  have hhit2 : ({a, c} ∪ {a, b} : Finset (Fin d)) = T := by ext z; simp [T]; tauto
  have hhit3 : ({a, b} ∪ {b, c} : Finset (Fin d)) = T := by ext z; simp [T]
  have hhit4 : ({b, c} ∪ {a, b} : Finset (Fin d)) = T := by ext z; simp [T]
  have hhit5 : ({a, c} ∪ {b, c} : Finset (Fin d)) = T := by ext z; simp [T]; tauto
  have hhit6 : ({b, c} ∪ {a, c} : Finset (Fin d)) = T := by ext z; simp [T]
  have hmiss : ∀ u v : Fin d, ({u, v} ∪ {u, v} : Finset (Fin d)) ≠ T := fun u v h => by
    have hc := congrArg Finset.card h; rw [hTcard] at hc
    rw [Finset.union_idempotent] at hc; have := Finset.card_le_two (a := u) (b := v); omega
  simp only [add_mul, mul_add, map_add, hmon, hhit1, hhit2, hhit3, hhit4, hhit5, hhit6, hmiss,
    ↓reduceIte, zero_add, add_zero]
  ring

/-- Exact `deg_2` (`altMat`) of `quadFunOfAlt S₁ * quadFunOfAlt S₂` at `(a, b)` (`a < b`). -/
theorem altMat_quad_mul_quad {d : ℕ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) (ZMod 2)} (hS₁ : IsAltMat S₁) (hS₂ : IsAltMat S₂)
    {a b : Fin d} (_hab : a.val < b.val) :
    altMat (quadFunOfAlt S₁ * quadFunOfAlt S₂) a b = S₁ a b * S₂ a b := by
  have hq0 : ∀ S : Matrix (Fin d) (Fin d) (ZMod 2), quadFunOfAlt S (fun _ => false) = 0 := fun S => by
    unfold quadFunOfAlt
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp [monomialEvalZ2_pair hij, boolToZ2]
    · rfl
  have hq1 : ∀ (S : Matrix (Fin d) (Fin d) (ZMod 2)) (k : Fin d),
      quadFunOfAlt S (basisVec k) = 0 := fun S k => by
    unfold quadFunOfAlt
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [Pi.smul_apply, smul_eq_mul, monomialEvalZ2_pair hij, basisVec]
      by_cases hi : i = k <;> by_cases hj : j = k
      · subst hi; subst hj; omega
      · simp [hi, hj, boolToZ2]
      · simp [hi, hj, boolToZ2]
      · simp [hi, hj, boolToZ2]
    · rfl
  have hq2 : ∀ (S : Matrix (Fin d) (Fin d) (ZMod 2)), IsAltMat S →
      quadFunOfAlt S (basisVec2 a b) = S a b := fun S hS => by
    have hpar := congrFun (congrFun (altMat_quadFunOfAlt hS) a) b
    simp only [altMat, Matrix.of_apply, SecpBeyond256MCFloor.parallelogramFunctional,
      LinearMap.coe_mk, AddHom.coe_mk, hq0, hq1, zero_add] at hpar
    exact hpar
  simp only [altMat, Matrix.of_apply, SecpBeyond256MCFloor.parallelogramFunctional,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, hq0, hq1, hq2 S₁ hS₁, hq2 S₂ hS₂, mul_zero, zero_add]

/-- Exact `deg_2` (`altMat`) of `quadFunOfAlt S * linForm w` at `(a, b)` (`a < b`). -/
theorem altMat_quad_mul_lin {d : ℕ}
    {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S) (w : Fin d → ZMod 2)
    {a b : Fin d} (hab : a.val < b.val) :
    altMat (quadFunOfAlt S * linForm w) a b = S a b * (w a + w b) := by
  have hab' : a ≠ b := fun h => by subst h; omega
  have hq0 : quadFunOfAlt S (fun _ => false) = 0 := by
    unfold quadFunOfAlt
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp [monomialEvalZ2_pair hij, boolToZ2]
    · rfl
  have hq1 : ∀ k : Fin d, quadFunOfAlt S (basisVec k) = 0 := fun k => by
    unfold quadFunOfAlt
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hlt
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [Pi.smul_apply, smul_eq_mul, monomialEvalZ2_pair hij, basisVec]
      by_cases hi : i = k <;> by_cases hj : j = k
      · subst hi; subst hj; omega
      · simp [hi, hj, boolToZ2]
      · simp [hi, hj, boolToZ2]
      · simp [hi, hj, boolToZ2]
    · rfl
  have hq2 : quadFunOfAlt S (basisVec2 a b) = S a b := by
    have hpar := congrFun (congrFun (altMat_quadFunOfAlt hS) a) b
    simp only [altMat, Matrix.of_apply, SecpBeyond256MCFloor.parallelogramFunctional,
      LinearMap.coe_mk, AddHom.coe_mk, hq0, hq1, zero_add] at hpar
    exact hpar
  have hl2 : linForm w (basisVec2 a b) = w a + w b := by
    unfold linForm
    have h1 : (∑ k : Fin d, w k * boolToZ2 (basisVec2 a b k)) =
        ∑ k ∈ ({a, b} : Finset (Fin d)), w k * boolToZ2 (basisVec2 a b k) := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [basisVec2, hk.1, hk.2, boolToZ2]
    rw [h1, Finset.sum_pair hab']
    simp [basisVec2, hab', hab'.symm, boolToZ2]
  simp only [altMat, Matrix.of_apply, SecpBeyond256MCFloor.parallelogramFunctional,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, hq0, hq1, hq2, hl2, zero_mul, zero_add]

/-! ### 2.2 Zero-`det` 4×4 and 6×6 Pfaffian Rank Lower Bounds, ColSpace, & Discrete-Derivative Divisibility -/

/-- Exact `4×4` Pfaffian of an alternating matrix `S` on indices `(a, b, c, e)`. -/
def pfaff4 {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) (a b c e : Fin d) : ZMod 2 :=
  S a b * S c e + S a c * S b e + S a e * S b c

/-- Exact `6×6` Pfaffian of an alternating matrix `S` on indices `(i₀, i₁, i₂, i₃, i₄, i₅)`. -/
def pfaff6 {d : ℕ} (S : Matrix (Fin d) (Fin d) (ZMod 2)) (i₀ i₁ i₂ i₃ i₄ i₅ : Fin d) : ZMod 2 :=
  S i₀ i₁ * pfaff4 S i₂ i₃ i₄ i₅ +
  S i₀ i₂ * pfaff4 S i₁ i₃ i₄ i₅ +
  S i₀ i₃ * pfaff4 S i₁ i₂ i₄ i₅ +
  S i₀ i₄ * pfaff4 S i₁ i₂ i₃ i₅ +
  S i₀ i₅ * pfaff4 S i₁ i₂ i₃ i₄

private theorem pfaff4_eq_zero_of_alt_dep {M : Matrix (Fin 4) (Fin 4) (ZMod 2)}
    (hM : IsAltMat M) {v : Fin 4 → ZMod 2} (hv0 : v ≠ 0) (hMv : M *ᵥ v = 0) :
    pfaff4 M 0 1 2 3 = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hsym := hM.2
  have hdiag := hM.1
  have hrow : ∀ r : Fin 4, M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3 = 0 := fun r => by
    have hr := congrFun hMv r
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using hr
  have hex : ∃ i : Fin 4, v i = 1 := by
    by_contra hall
    push Not at hall
    apply hv0; funext i
    rcases z2_eq_zero_or_one (v i) with h0 | h1
    · exact h0
    · exact absurd h1 (hall i)
  have hadd_zero : ∀ x y : ZMod 2, x + y = 0 → x = y := fun x y hxy => by
    have := congrArg (· + y) hxy
    simpa [add_assoc, z2_add_self] using this
  rcases hex with ⟨i₀, hi₀⟩
  fin_cases i₀
  · have hv0' : v 0 = 1 := hi₀
    have h01' : M 0 1 = M 1 2 * v 2 + M 1 3 * v 3 := by
      apply hadd_zero
      have := hrow 1; rw [hv0', mul_one, hdiag 1, zero_mul, hsym 1 0] at this
      rw [← this]; ring
    have h02' : M 0 2 = M 1 2 * v 1 + M 2 3 * v 3 := by
      apply hadd_zero
      have := hrow 2; rw [hv0', mul_one, hdiag 2, zero_mul, hsym 2 0, hsym 2 1] at this
      rw [← this]; ring
    have h03' : M 0 3 = M 1 3 * v 1 + M 2 3 * v 2 := by
      apply hadd_zero
      have := hrow 3; rw [hv0', mul_one, hdiag 3, zero_mul, hsym 3 0, hsym 3 1, hsym 3 2] at this
      rw [← this]; ring
    unfold pfaff4
    rw [h01', h02', h03']
    calc (M 1 2 * v 2 + M 1 3 * v 3) * M 2 3 + (M 1 2 * v 1 + M 2 3 * v 3) * M 1 3 +
          (M 1 3 * v 1 + M 2 3 * v 2) * M 1 2
        = (2 : ZMod 2) * (M 1 2 * M 1 3 * v 1 + M 1 2 * M 2 3 * v 2 + M 1 3 * M 2 3 * v 3) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · have hv1' : v 1 = 1 := hi₀
    have h10' : M 0 1 = M 0 2 * v 2 + M 0 3 * v 3 := by
      apply hadd_zero
      have := hrow 0; rw [hv1', mul_one, hdiag 0, zero_mul] at this
      rw [← this]; ring
    have h12' : M 1 2 = M 0 2 * v 0 + M 2 3 * v 3 := by
      apply hadd_zero
      have := hrow 2; rw [hv1', mul_one, hdiag 2, zero_mul, hsym 2 0, hsym 2 1] at this
      rw [← this]; ring
    have h13' : M 1 3 = M 0 3 * v 0 + M 2 3 * v 2 := by
      apply hadd_zero
      have := hrow 3; rw [hv1', mul_one, hdiag 3, zero_mul, hsym 3 0, hsym 3 1, hsym 3 2] at this
      rw [← this]; ring
    unfold pfaff4
    rw [h10', h12', h13']
    calc (M 0 2 * v 2 + M 0 3 * v 3) * M 2 3 + M 0 2 * (M 0 3 * v 0 + M 2 3 * v 2) +
          M 0 3 * (M 0 2 * v 0 + M 2 3 * v 3)
        = (2 : ZMod 2) * (M 0 2 * M 0 3 * v 0 + M 0 2 * M 2 3 * v 2 + M 0 3 * M 2 3 * v 3) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · have hv2' : v 2 = 1 := hi₀
    have h20' : M 0 2 = M 0 1 * v 1 + M 0 3 * v 3 := by
      apply hadd_zero
      have := hrow 0; rw [hv2', mul_one, hdiag 0, zero_mul] at this
      rw [← this]; ring
    have h21' : M 1 2 = M 0 1 * v 0 + M 1 3 * v 3 := by
      apply hadd_zero
      have := hrow 1; rw [hv2', mul_one, hdiag 1, zero_mul, hsym 1 0] at this
      rw [← this]; ring
    have h23' : M 2 3 = M 0 3 * v 0 + M 1 3 * v 1 := by
      apply hadd_zero
      have := hrow 3; rw [hv2', mul_one, hdiag 3, zero_mul, hsym 3 0, hsym 3 1, hsym 3 2] at this
      rw [← this]; ring
    unfold pfaff4
    rw [h20', h21', h23']
    calc M 0 1 * (M 0 3 * v 0 + M 1 3 * v 1) + (M 0 1 * v 1 + M 0 3 * v 3) * M 1 3 +
          M 0 3 * (M 0 1 * v 0 + M 1 3 * v 3)
        = (2 : ZMod 2) * (M 0 1 * M 0 3 * v 0 + M 0 1 * M 1 3 * v 1 + M 0 3 * M 1 3 * v 3) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · have hv3' : v 3 = 1 := hi₀
    have h30' : M 0 3 = M 0 1 * v 1 + M 0 2 * v 2 := by
      apply hadd_zero
      have := hrow 0; rw [hv3', mul_one, hdiag 0, zero_mul] at this
      rw [← this]; ring
    have h31' : M 1 3 = M 0 1 * v 0 + M 1 2 * v 2 := by
      apply hadd_zero
      have := hrow 1; rw [hv3', mul_one, hdiag 1, zero_mul, hsym 1 0] at this
      rw [← this]; ring
    have h32' : M 2 3 = M 0 2 * v 0 + M 1 2 * v 1 := by
      apply hadd_zero
      have := hrow 2; rw [hv3', mul_one, hdiag 2, zero_mul, hsym 2 0, hsym 2 1] at this
      rw [← this]; ring
    unfold pfaff4
    rw [h30', h31', h32']
    calc M 0 1 * (M 0 2 * v 0 + M 1 2 * v 1) + M 0 2 * (M 0 1 * v 0 + M 1 2 * v 2) +
          (M 0 1 * v 1 + M 0 2 * v 2) * M 1 2
        = (2 : ZMod 2) * (M 0 1 * M 0 2 * v 0 + M 0 1 * M 1 2 * v 1 + M 0 2 * M 1 2 * v 2) := by ring
      _ = 0 := by rw [h2, zero_mul]

/-- Universal 5-index alternating identity: expanding `pfaff6` along a repeated row vanishes identically! -/
private theorem pfaff6_repeat_row_eq_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)}
    (hS : IsAltMat S) (k a b c e f : Fin d) :
    S k a * pfaff4 S b c e f + S k b * pfaff4 S a c e f + S k c * pfaff4 S a b e f +
    S k e * pfaff4 S a b c f + S k f * pfaff4 S a b c e =
      if k = a ∨ k = b ∨ k = c ∨ k = e ∨ k = f then 0 else pfaff6 S k a b c e f := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hsym := hS.2
  have hdiag := hS.1
  split_ifs with hk
  · rcases hk with rfl | rfl | rfl | rfl | rfl
    · unfold pfaff4; rw [hdiag k, zero_mul, zero_add]
      calc S k b * (S k c * S e f + S k e * S c f + S k f * S c e) +
           S k c * (S k b * S e f + S k e * S b f + S k f * S b e) +
           S k e * (S k b * S c f + S k c * S b f + S k f * S b c) +
           S k f * (S k b * S c e + S k c * S b e + S k e * S b c)
          = (2 : ZMod 2) * (S k b * S k c * S e f + S k b * S k e * S c f + S k b * S k f * S c e +
              S k c * S k e * S b f + S k c * S k f * S b e + S k e * S k f * S b c) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · unfold pfaff4; rw [hdiag k, zero_mul, add_zero, hsym k a]
      calc S a k * (S k c * S e f + S k e * S c f + S k f * S c e) +
           S k c * (S a k * S e f + S a e * S k f + S a f * S k e) +
           S k e * (S a k * S c f + S a c * S k f + S a f * S k c) +
           S k f * (S a k * S c e + S a c * S k e + S a e * S k c)
          = (2 : ZMod 2) * (S a k * S k c * S e f + S a k * S k e * S c f + S a k * S k f * S c e +
              S a c * S k e * S k f + S a e * S k c * S k f + S a f * S k c * S k e) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · unfold pfaff4; rw [hdiag k, zero_mul, add_zero, hsym k a, hsym k b]
      calc S a k * (S b k * S e f + S b e * S k f + S b f * S k e) +
           S b k * (S a k * S e f + S a e * S k f + S a f * S k e) +
           S k e * (S a b * S k f + S a k * S b f + S a f * S b k) +
           S k f * (S a b * S k e + S a k * S b e + S a e * S b k)
          = (2 : ZMod 2) * (S a k * S b k * S e f + S a k * S b e * S k f + S a k * S b f * S k e +
              S b k * S a e * S k f + S b k * S a f * S k e + S a b * S k e * S k f) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · unfold pfaff4; rw [hdiag k, zero_mul, add_zero, hsym k a, hsym k b, hsym k c]
      calc S a k * (S b c * S k f + S b k * S c f + S b f * S c k) +
           S b k * (S a c * S k f + S a k * S c f + S a f * S c k) +
           S c k * (S a b * S k f + S a k * S b f + S a f * S b k) +
           S k f * (S a b * S c k + S a c * S b k + S a k * S b c)
          = (2 : ZMod 2) * (S a k * S b c * S k f + S a k * S b k * S c f + S a k * S b f * S c k +
              S b k * S a c * S k f + S b k * S a f * S c k + S c k * S a b * S k f) := by ring
        _ = 0 := by rw [h2, zero_mul]
    · unfold pfaff4; rw [hdiag k, zero_mul, add_zero, hsym k a, hsym k b, hsym k c, hsym k e]
      calc S a k * (S b c * S e k + S b e * S c k + S b k * S c e) +
           S b k * (S a c * S e k + S a e * S c k + S a k * S c e) +
           S c k * (S a b * S e k + S a e * S b k + S a k * S b e) +
           S e k * (S a b * S c k + S a c * S b k + S a k * S b c)
          = (2 : ZMod 2) * (S a k * S b c * S e k + S a k * S b e * S c k + S a k * S b k * S c e +
              S b k * S a c * S e k + S b k * S a e * S c k + S c k * S a b * S e k) := by ring
        _ = 0 := by rw [h2, zero_mul]
  · rfl

private theorem pfaff6_swap_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S)
    (a b c e f g : Fin d) :
    pfaff6 S a b c e f g = pfaff6 S b a c e f g ∧
    pfaff6 S a b c e f g = pfaff6 S c b a e f g ∧
    pfaff6 S a b c e f g = pfaff6 S e b c a f g ∧
    pfaff6 S a b c e f g = pfaff6 S f b c e a g ∧
    pfaff6 S a b c e f g = pfaff6 S g b c e f a := by
  have hsym := hS.2
  have h1 : ∀ x y : Fin d, S y x = S x y := fun x y => hsym y x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pfaff6 pfaff4; rw [h1 a b]; ring
  · unfold pfaff6 pfaff4; rw [h1 a c, h1 b c, h1 a b]; ring
  · unfold pfaff6 pfaff4; rw [h1 a e, h1 b e, h1 c e, h1 a b, h1 a c]; ring
  · unfold pfaff6 pfaff4; rw [h1 a f, h1 b f, h1 c f, h1 e f, h1 a b, h1 a c, h1 a e]; ring
  · unfold pfaff6 pfaff4; rw [h1 a g, h1 b g, h1 c g, h1 e g, h1 f g, h1 a b, h1 a c, h1 a e, h1 a f]; ring

private theorem pfaff6_eq_zero_of_alt_dep {M : Matrix (Fin 6) (Fin 6) (ZMod 2)}
    (hM : IsAltMat M) {v : Fin 6 → ZMod 2} (hv0 : v ≠ 0) (hMv : M *ᵥ v = 0) :
    pfaff6 M 0 1 2 3 4 5 = 0 := by
  -- Helper when `v 0 = 1`: substitute row 0 into `pfaff6` and kill every `k ∈ {1..5}` via `pfaff6_repeat_row_eq_zero`!
  have hmain : ∀ (N : Matrix (Fin 6) (Fin 6) (ZMod 2)) (w : Fin 6 → ZMod 2),
      IsAltMat N → w 0 = 1 → N *ᵥ w = 0 → pfaff6 N 0 1 2 3 4 5 = 0 := by
    intro N w hN hw0 hNw
    have hcol0 : ∀ r : Fin 6, N 0 r =
        N 1 r * w 1 + N 2 r * w 2 + N 3 r * w 3 + N 4 r * w 4 + N 5 r * w 5 := by
      intro r
      have hr := congrFun hNw r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, hw0, mul_one, Pi.zero_apply] at hr
      rw [hN.2 r 0, hN.2 r 1, hN.2 r 2, hN.2 r 3, hN.2 r 4, hN.2 r 5] at hr
      set rhs : ZMod 2 := N 1 r * w 1 + N 2 r * w 2 + N 3 r * w 3 + N 4 r * w 4 + N 5 r * w 5
      have hsum0 : N 0 r + rhs = 0 := by rw [← hr]; simp only [rhs]; ring
      have hadd := congrArg (· + rhs) hsum0
      rwa [zero_add, add_assoc, z2_add_self, add_zero] at hadd
    have hkill : ∀ k : Fin 6, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 →
        N k 1 * pfaff4 N 2 3 4 5 + N k 2 * pfaff4 N 1 3 4 5 + N k 3 * pfaff4 N 1 2 4 5 +
        N k 4 * pfaff4 N 1 2 3 5 + N k 5 * pfaff4 N 1 2 3 4 = 0 := fun k hk => by
      have hrep := pfaff6_repeat_row_eq_zero hN k 1 2 3 4 5
      simpa [hk] using hrep
    unfold pfaff6
    rw [hcol0 1, hcol0 2, hcol0 3, hcol0 4, hcol0 5]
    have hrearr :
        (N 1 1 * w 1 + N 2 1 * w 2 + N 3 1 * w 3 + N 4 1 * w 4 + N 5 1 * w 5) * pfaff4 N 2 3 4 5 +
        (N 1 2 * w 1 + N 2 2 * w 2 + N 3 2 * w 3 + N 4 2 * w 4 + N 5 2 * w 5) * pfaff4 N 1 3 4 5 +
        (N 1 3 * w 1 + N 2 3 * w 2 + N 3 3 * w 3 + N 4 3 * w 4 + N 5 3 * w 5) * pfaff4 N 1 2 4 5 +
        (N 1 4 * w 1 + N 2 4 * w 2 + N 3 4 * w 3 + N 4 4 * w 4 + N 5 4 * w 5) * pfaff4 N 1 2 3 5 +
        (N 1 5 * w 1 + N 2 5 * w 2 + N 3 5 * w 3 + N 4 5 * w 4 + N 5 5 * w 5) * pfaff4 N 1 2 3 4 =
        w 1 * (N 1 1 * pfaff4 N 2 3 4 5 + N 1 2 * pfaff4 N 1 3 4 5 + N 1 3 * pfaff4 N 1 2 4 5 +
               N 1 4 * pfaff4 N 1 2 3 5 + N 1 5 * pfaff4 N 1 2 3 4) +
        w 2 * (N 2 1 * pfaff4 N 2 3 4 5 + N 2 2 * pfaff4 N 1 3 4 5 + N 2 3 * pfaff4 N 1 2 4 5 +
               N 2 4 * pfaff4 N 1 2 3 5 + N 2 5 * pfaff4 N 1 2 3 4) +
        w 3 * (N 3 1 * pfaff4 N 2 3 4 5 + N 3 2 * pfaff4 N 1 3 4 5 + N 3 3 * pfaff4 N 1 2 4 5 +
               N 3 4 * pfaff4 N 1 2 3 5 + N 3 5 * pfaff4 N 1 2 3 4) +
        w 4 * (N 4 1 * pfaff4 N 2 3 4 5 + N 4 2 * pfaff4 N 1 3 4 5 + N 4 3 * pfaff4 N 1 2 4 5 +
               N 4 4 * pfaff4 N 1 2 3 5 + N 4 5 * pfaff4 N 1 2 3 4) +
        w 5 * (N 5 1 * pfaff4 N 2 3 4 5 + N 5 2 * pfaff4 N 1 3 4 5 + N 5 3 * pfaff4 N 1 2 4 5 +
               N 5 4 * pfaff4 N 1 2 3 5 + N 5 5 * pfaff4 N 1 2 3 4) := by ring
    rw [hrearr, hkill 1 (by simp), hkill 2 (by simp), hkill 3 (by simp), hkill 4 (by simp),
      hkill 5 (by simp)]
    simp
  have hex : ∃ i : Fin 6, v i = 1 := by
    by_contra hall; push Not at hall; apply hv0; funext i
    rcases z2_eq_zero_or_one (v i) with h0 | h1
    · exact h0
    · exact absurd h1 (hall i)
  rcases hex with ⟨i₀, hi₀⟩
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 0 i₀
  let N : Matrix (Fin 6) (Fin 6) (ZMod 2) := M.submatrix σ σ
  have hN : IsAltMat N := ⟨fun i => hM.1 (σ i), fun i j => hM.2 (σ i) (σ j)⟩
  have hNw : N *ᵥ (v ∘ σ) = 0 := by
    funext r
    have hr := congrFun hMv (σ r)
    simp only [Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply, Function.comp_apply] at hr ⊢
    rw [Equiv.sum_comp σ (fun j => M (σ r) j * v j)]
    exact hr
  have h0 : pfaff6 N 0 1 2 3 4 5 = 0 := hmain N (v ∘ σ) hN (by simp [σ, hi₀]) hNw
  have hsw := pfaff6_swap_zero hM 0 1 2 3 4 5
  fin_cases i₀
  · simpa [N, σ, pfaff6, pfaff4] using h0
  · rw [hsw.1]
    have hs : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0
  · rw [hsw.2.1]
    have hs : σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0 ∧ σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0
  · rw [hsw.2.2.1]
    have hs : σ 0 = 3 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 0 ∧ σ 4 = 4 ∧ σ 5 = 5 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0
  · rw [hsw.2.2.2.1]
    have hs : σ 0 = 4 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 0 ∧ σ 5 = 5 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0
  · rw [hsw.2.2.2.2]
    have hs : σ 0 = 5 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 0 := by decide
    simpa [N, pfaff6, pfaff4, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2] using h0

/-- **Zero-`det` 4×4 Pfaffian Rank Lower Bound:**
If `pfaff4 S a b c e ≠ 0` for an alternating matrix `S`, then `4 ≤ finrank (colSpace S)`! -/
theorem four_le_finrank_colSpace_of_pfaff4_ne_zero {d : ℕ}
    {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S)
    {a b c e : Fin d} (hpf : pfaff4 S a b c e ≠ 0) :
    4 ≤ Module.finrank (ZMod 2) (colSpace S) := by
  let idx : Fin 4 → Fin d := ![a, b, c, e]
  let cols : Fin 4 → Fin d → ZMod 2 := fun j i => S i (idx j)
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    by_contra hne
    have hv0 : v ≠ 0 := fun h => hne (fun i => congrFun h i)
    have hMv : (S.submatrix idx idx) *ᵥ v = 0 := by
      funext r
      have hr := congrFun hv (idx r)
      simpa [Matrix.mulVec, dotProduct, cols, Matrix.submatrix_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hr
    have hMalt : IsAltMat (S.submatrix idx idx) :=
      ⟨fun i => hS.1 (idx i), fun i j => hS.2 (idx i) (idx j)⟩
    have h0 := pfaff4_eq_zero_of_alt_dep hMalt hv0 hMv
    exact hpf (by simpa [pfaff4, idx] using h0)
  have hspan_le : Submodule.span (ZMod 2) (Set.range cols) ≤ colSpace S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨idx j, rfl⟩
  have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cols)) = 4 := by
    simpa using finrank_span_eq_card hli
  rw [← hcard]
  exact Submodule.finrank_mono hspan_le

/-- **Zero-`det` 6×6 Pfaffian Rank Lower Bound:**
If `pfaff6 S i₀ i₁ i₂ i₃ i₄ i₅ ≠ 0` for an alternating matrix `S`, then `6 ≤ finrank (colSpace S)`! -/
theorem six_le_finrank_colSpace_of_pfaff6_ne_zero {d : ℕ}
    {S : Matrix (Fin d) (Fin d) (ZMod 2)} (hS : IsAltMat S)
    {i₀ i₁ i₂ i₃ i₄ i₅ : Fin d} (hpf : pfaff6 S i₀ i₁ i₂ i₃ i₄ i₅ ≠ 0) :
    6 ≤ Module.finrank (ZMod 2) (colSpace S) := by
  let idx : Fin 6 → Fin d := ![i₀, i₁, i₂, i₃, i₄, i₅]
  let cols : Fin 6 → Fin d → ZMod 2 := fun j i => S i (idx j)
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    by_contra hne
    have hv0 : v ≠ 0 := fun h => hne (fun i => congrFun h i)
    have hMv : (S.submatrix idx idx) *ᵥ v = 0 := by
      funext r
      have hr := congrFun hv (idx r)
      simpa [Matrix.mulVec, dotProduct, cols, Matrix.submatrix_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hr
    have hMalt : IsAltMat (S.submatrix idx idx) :=
      ⟨fun i => hS.1 (idx i), fun i j => hS.2 (idx i) (idx j)⟩
    have h0 := pfaff6_eq_zero_of_alt_dep hMalt hv0 hMv
    exact hpf (by simpa [pfaff6, pfaff4, idx] using h0)
  have hspan_le : Submodule.span (ZMod 2) (Set.range cols) ≤ colSpace S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨idx j, rfl⟩
  have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cols)) = 6 := by
    simpa using finrank_span_eq_card hli
  rw [← hcard]
  exact Submodule.finrank_mono hspan_le

theorem colSpace_add_le {d : ℕ} (M N : Matrix (Fin d) (Fin d) (ZMod 2)) :
    colSpace (M + N) ≤ colSpace M ⊔ colSpace N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => (M + N) i j) = (fun i => M i j) + (fun i => N i j) := rfl
  dsimp only
  rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self j)))
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j)))

theorem hasAltRankLe_add {d k₁ k₂ : ℕ} {M N : Matrix (Fin d) (Fin d) (ZMod 2)}
    (h1 : HasAltRankLe k₁ M) (h2 : HasAltRankLe k₂ N) :
    HasAltRankLe (k₁ + k₂) (M + N) := by
  unfold HasAltRankLe at h1 h2 ⊢
  have hle := Submodule.finrank_mono (colSpace_add_le M N)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (colSpace M) (colSpace N)
  omega

theorem colSpace_wedgeMat_le {d : ℕ} (u v : Fin d → ZMod 2) :
    colSpace (wedgeMat u v) ≤ Submodule.span (ZMod 2) ({u, v} : Set (Fin d → ZMod 2)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => wedgeMat u v i j) = v j • u + u j • v := by
    funext i; simp [wedgeMat]; ring
  dsimp only; rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem hasAltRankLe_wedgeMat {d : ℕ} (u v : Fin d → ZMod 2) :
    HasAltRankLe 2 (wedgeMat u v) := by
  unfold HasAltRankLe
  have hle := Submodule.finrank_mono (colSpace_wedgeMat_le u v)
  have hrange : ({u, v} : Set (Fin d → ZMod 2)) = Set.range ![u, v] := by ext x; simp; tauto
  rw [hrange] at hle
  exact hle.trans (finrank_span_range_le_core ![u, v])

theorem hasAltRankLe_aff_mul_aff {d : ℕ} {a b : F2Fun d}
    (ha : a ∈ affineSubspace d) (hb : b ∈ affineSubspace d) :
    HasAltRankLe 2 (altMat (a * b)) := by
  obtain ⟨ca, wa, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  obtain ⟨cb, wb, rfl⟩ := affineSubspace_eq_const_add_linForm hb
  have hexp : (constFun ca + linForm wa) * (constFun cb + linForm wb) =
      linForm wa * linForm wb + (constFun (ca * cb) + ca • linForm wb + cb • linForm wa) := by
    funext x; simp [constFun]; ring
  rw [hexp, altMat_add, altMat_linForm_mul_linForm]
  have haff : constFun (d := d) (ca * cb) + ca • linForm wb + cb • linForm wa ∈ affineSubspace d :=
    Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
      (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
      (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
  rw [altMat_eq_zero_of_affine haff, add_zero]
  exact hasAltRankLe_wedgeMat wa wb

theorem dotProduct_eq_zero_of_mem_colSpace {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)}
    (hS : IsAltMat S) {v w : Fin d → ZMod 2}
    (hv : v ∈ colSpace S) (hw : S *ᵥ w = 0) :
    dotProduct v w = 0 := by
  refine Submodule.span_induction (p := fun u _ => dotProduct u w = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    have hj := congrFun hw j
    simpa [dotProduct, Matrix.mulVec, hS.2] using hj
  · simp [dotProduct]
  · intro u₁ u₂ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
  · intro r u _ hu; rw [smul_dotProduct, hu, smul_zero]

theorem mem_colSpace_of_eq_sum_two_wedges {d : ℕ} {S : Matrix (Fin d) (Fin d) (ZMod 2)}
    {m a b c : Fin d → ZMod 2}
    (heq : S = wedgeMat m a + wedgeMat b c)
    (h4 : 4 ≤ Module.finrank (ZMod 2) (colSpace S)) :
    m ≠ 0 ∧ m ∈ colSpace S ∧ a ∈ colSpace S := by
  have hle : colSpace S ≤ Submodule.span (ZMod 2) ({m, a, b, c} : Set (Fin d → ZMod 2)) := by
    rw [heq]
    refine (colSpace_add_le _ _).trans (sup_le ?_ ?_)
    · exact (colSpace_wedgeMat_le m a).trans (Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto))
    · exact (colSpace_wedgeMat_le b c).trans (Submodule.span_mono (by intro x hx; simp at hx ⊢; tauto))
  have h4le : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({m, a, b, c} : Set _)) ≤ 4 := by
    have hrange : ({m, a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![m, a, b, c] := by
      ext v; simp; tauto
    rw [hrange]; exact finrank_span_range_le_core ![m, a, b, c]
  have hEq : colSpace S = Submodule.span (ZMod 2) ({m, a, b, c} : Set _) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hm0
    have hsub : Submodule.span (ZMod 2) ({m, a, b, c} : Set _) ≤
        Submodule.span (ZMod 2) ({a, b, c} : Set _) := by
      apply Submodule.span_le.mpr
      rintro x (rfl | rfl | rfl | rfl)
      · rw [hm0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    have hrange3 : ({a, b, c} : Set (Fin d → ZMod 2)) = Set.range ![a, b, c] := by ext v; simp; tauto
    have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({m, a, b, c} : Set _)) ≤ 3 :=
      (Submodule.finrank_mono hsub).trans (by rw [hrange3]; exact finrank_span_range_le_core ![a, b, c])
    rw [hEq] at h4; omega
  · rw [hEq]; exact Submodule.subset_span (by simp)
  · rw [hEq]; exact Submodule.subset_span (by simp)

/-- **12-Line Discrete-Derivative Divisibility Lemma (Type F Subcase F1):**
If `h ∈ polySubspace d 2` and `z ∈ affineSubspace d` is non-constant with `h * z = 0`, then
`h = (z + 1) * a` for some `a ∈ affineSubspace d`! -/
theorem eq_mul_of_mul_eq_zero_quad {d : ℕ} {h z : F2Fun d}
    (hh : h ∈ polySubspace d 2) (hz : z ∈ affineSubspace d)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hprod : h * z = 0) :
    ∃ a : F2Fun d, a ∈ affineSubspace d ∧ h = (z + 1) * a := by
  obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm hz
  have hw0 : w ≠ 0 := by
    intro h0
    rcases z2_eq_zero_or_one c with rfl | rfl
    · apply hz0; funext x; simp [h0, constFun, linForm]
    · apply hz1; funext x; simp [h0, constFun, linForm]
  have hexp : ∃ p : Fin d, w p = 1 := by
    by_contra hall; push Not at hall; apply hw0; funext p
    rcases z2_eq_zero_or_one (w p) with h0 | h1
    · exact h0
    · exact absurd h1 (hall p)
  rcases hexp with ⟨p, hp⟩
  let deriv : F2Fun d := fun x => h (Function.update x p false) + h (Function.update x p true)
  have hderiv_aff : deriv ∈ affineSubspace d := by
    rw [← polySubspace_one_eq_affineSubspace]
    refine Submodule.span_induction
      (p := fun u _ => (fun x => u (Function.update x p false) + u (Function.update x p true)) ∈
        polySubspace d 1) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨S, hS, rfl⟩
      by_cases hpS : p ∈ S
      · have heq : (fun x => monomialEvalZ2 S (Function.update x p false) +
            monomialEvalZ2 S (Function.update x p true)) = monomialEvalZ2 (S.erase p) := by
          funext x
          have h0 : monomialEvalZ2 S (Function.update x p false) = 0 := by
            unfold monomialEvalZ2
            exact Finset.prod_eq_zero hpS (by simp [boolToZ2])
          have h1 : monomialEvalZ2 S (Function.update x p true) = monomialEvalZ2 (S.erase p) x := by
            unfold monomialEvalZ2
            rw [← Finset.mul_prod_erase S _ hpS]
            simp only [Function.update_self, boolToZ2, ↓reduceIte, one_mul]
            refine Finset.prod_congr rfl fun k hk => ?_
            simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          rw [h0, zero_add, h1]
        rw [heq]
        exact monomialEvalZ2_mem_polySubspace (by have := Finset.card_erase_lt_of_mem hpS; omega)
      · have heq : (fun x => monomialEvalZ2 S (Function.update x p false) +
            monomialEvalZ2 S (Function.update x p true)) = 0 := by
          funext x
          have h0 : monomialEvalZ2 S (Function.update x p false) = monomialEvalZ2 S x := by
            unfold monomialEvalZ2
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkp : k ≠ p := fun h => hpS (h ▸ hk)
            simp [Function.update_of_ne hkp]
          have h1 : monomialEvalZ2 S (Function.update x p true) = monomialEvalZ2 S x := by
            unfold monomialEvalZ2
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkp : k ≠ p := fun h => hpS (h ▸ hk)
            simp [Function.update_of_ne hkp]
          rw [h0, h1, z2_add_self]; rfl
        rw [heq]; exact Submodule.zero_mem _
    · change (0 : F2Fun d) ∈ polySubspace d 1; exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      have heq : (fun x => (u + v) (Function.update x p false) + (u + v) (Function.update x p true)) =
          (fun x => u (Function.update x p false) + u (Function.update x p true)) +
          (fun x => v (Function.update x p false) + v (Function.update x p true)) := by
        funext x; simp; ring
      rw [heq]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu
      have heq : (fun x => (r • u) (Function.update x p false) + (r • u) (Function.update x p true)) =
          r • (fun x => u (Function.update x p false) + u (Function.update x p true)) := by
        funext x; simp [mul_add]
      rw [heq]; exact Submodule.smul_mem _ r hu
  refine ⟨deriv, hderiv_aff, ?_⟩
  let zf : F2Fun d := constFun (d := d) c + linForm w
  funext x
  have hflip : zf (Function.update x p false) + zf (Function.update x p true) = 1 := by
    simp only [zf, Pi.add_apply, constFun, linForm]
    have hsum : (∑ k : Fin d, w k * boolToZ2 (Function.update x p false k)) +
        (∑ k : Fin d, w k * boolToZ2 (Function.update x p true k)) = 1 := by
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single p]
      · simp [hp, boolToZ2]
      · intro k _ hkp; simp [Function.update_of_ne hkp, z2_add_self]
      · intro h; exact absurd (Finset.mem_univ p) h
    calc c + (∑ k : Fin d, w k * boolToZ2 (Function.update x p false k)) +
          (c + (∑ k : Fin d, w k * boolToZ2 (Function.update x p true k)))
        = (c + c) + ((∑ k : Fin d, w k * boolToZ2 (Function.update x p false k)) +
            (∑ k : Fin d, w k * boolToZ2 (Function.update x p true k))) := by ring
      _ = 1 := by rw [z2_add_self, zero_add, hsum]
  have hprod_x : ∀ y, h y * zf y = 0 := fun y => congrFun hprod y
  rcases z2_eq_zero_or_one (zf x) with hz_x0 | hz_x1
  · have hpx : Function.update x p (x p) = x := Function.update_eq_self p x
    cases hx : x p
    · have h0 : Function.update x p false = x := by rw [← hx, hpx]
      have h1z : zf (Function.update x p true) = 1 := by
        rw [h0, hz_x0, zero_add] at hflip; exact hflip
      have hh1 : h (Function.update x p true) = 0 := by
        have := hprod_x (Function.update x p true); rwa [h1z, mul_one] at this
      change h x = (zf x + 1) * deriv x
      simp only [hz_x0, zero_add, one_mul, deriv, h0, hh1, add_zero]
    · have h1 : Function.update x p true = x := by rw [← hx, hpx]
      have h0z : zf (Function.update x p false) = 1 := by
        rw [h1, hz_x0, add_zero] at hflip; exact hflip
      have hh0 : h (Function.update x p false) = 0 := by
        have := hprod_x (Function.update x p false); rwa [h0z, mul_one] at this
      change h x = (zf x + 1) * deriv x
      simp only [hz_x0, zero_add, one_mul, deriv, h1, hh0]
  · have hhx : h x = 0 := by
      have := hprod_x x; rwa [hz_x1, mul_one] at this
    change h x = (zf x + 1) * deriv x
    simp only [hz_x1, z2_add_self, zero_mul, hhx]

/-! ### 2.3 Universal 15-Line RREF Dual-Annihilator Spanning Lemma -/

/-- **RREF Dual-Annihilator Spanning Lemma:**
Given pivot indices `pivs`, free indices `frees` partitioning `Fin N`, dual RREF vectors `dual`
(one per pivot `p`, with `dual p p = 1` and `dual p p' = 0` for other pivots `p'`), and a submodule
`S ≤ (Fin N → ZMod 2)` containing every reconstructed free generator `gen f`:
EVERY vector `v : Fin N → ZMod 2` annihilated by all `dual` vectors belongs to `S`! -/
theorem mem_submodule_of_rref_dual {N : ℕ}
    (S : Submodule (ZMod 2) (Fin N → ZMod 2))
    (isPiv : Fin N → Bool)
    (dualOfPiv : Fin N → Fin N → ZMod 2)
    (hPivSelf : ∀ p : Fin N, isPiv p = true → dualOfPiv p p = 1)
    (hPivOther : ∀ p q : Fin N, isPiv p = true → isPiv q = true → q ≠ p → dualOfPiv p q = 0)
    (hGenMem : ∀ f : Fin N, isPiv f = false →
      (fun i : Fin N => if isPiv i then dualOfPiv i f else if i = f then 1 else 0) ∈ S)
    {v : Fin N → ZMod 2}
    (hAnn : ∀ p : Fin N, isPiv p = true → dotProduct (dualOfPiv p) v = 0) :
    v ∈ S := by
  let gen : Fin N → Fin N → ZMod 2 := fun f i =>
    if isPiv i then dualOfPiv i f else if i = f then 1 else 0
  have hv_eq : v = ∑ f : Fin N, if isPiv f = false then v f • gen f else 0 := by
    funext i
    simp only [Finset.sum_apply]
    by_cases hi : isPiv i = true
    · have hsum : (∑ f : Fin N, (if isPiv f = false then v f • gen f else 0) i) =
          ∑ f : Fin N, if isPiv f = false then dualOfPiv i f * v f else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp [gen, hi, mul_comm]
      rw [hsum]
      have hann := hAnn i hi
      simp only [dotProduct] at hann
      have hsplit : (∑ f : Fin N, dualOfPiv i f * v f) =
          v i + ∑ f : Fin N, if isPiv f = false then dualOfPiv i f * v f else 0 := by
        have h1 : (∑ f : Fin N, dualOfPiv i f * v f) =
            (∑ f : Fin N, if isPiv f = true then dualOfPiv i f * v f else 0) +
            (∑ f : Fin N, if isPiv f = false then dualOfPiv i f * v f else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_
          cases isPiv f <;> simp
        rw [h1]
        congr 1
        rw [Finset.sum_eq_single i]
        · simp [hi, hPivSelf i hi]
        · intro q _ hqi
          split_ifs with hq
          · rw [hPivOther i q hi hq hqi, zero_mul]
          · rfl
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsplit] at hann
      have hadd := congrArg (· + v i) hann
      rw [zero_add, add_comm (v i), add_assoc, z2_add_self, add_zero] at hadd
      exact hadd.symm
    · have hif : isPiv i = false := Bool.eq_false_iff.mpr hi
      rw [Finset.sum_eq_single i]
      · simp [hif, gen]
      · intro f _ hfi
        split_ifs with hff
        · simp [gen, hif, hfi.symm]
        · rfl
      · intro h; exact absurd (Finset.mem_univ i) h
  rw [hv_eq]
  refine Submodule.sum_mem _ fun f _ => ?_
  split_ifs with hf
  · exact Submodule.smul_mem _ _ (hGenMem f hf)
  · exact Submodule.zero_mem _

/-! ## Section 3: Pure-Kernel Bit-Parallel Tier-1 Certificate Checker & Soundness (`oneSlackSealed_of_tier1Cert`) -/

/-! ### 3.1 Certificate Data Structures & Bit-Parallel Pure-Kernel Primitives -/

/-- Case-1 certificate witness: either a single universal linear functional `lam` vanishing on all
rank-`≤ 4` elements of `A`, or `ch1` (`≤ 16` rank-4 elements outside `Q*` + per-plane `lam_p`). -/
inductive Case1Cert where
  | univ (lam : Nat)
  | ch1 (lam0 : Nat)
        (rk4Out : List (Nat × List Nat × List Nat))
        (ch1Planes : List (Nat × Nat × Nat × List (Nat × Nat)))

/-- Self-contained Tier-1 `universal_qtrap` (`deg4_pure_F = True`) certificate with packed
192-bit alternating basis matrices (`16` bits per row). -/
structure Tier1Cert where
  d : Nat
  r1 : Nat
  basisS : List Nat
  rk2Basis : List (Nat × Nat × Nat)
  hasCommon : Bool
  qprimeBasis : List Nat
  qtrapDual : List Nat
  m4 : List Nat
  m6 : List Nat
  case1 : Case1Cert
  quadsF : List Nat
  typeFWits : List (List Nat)
  quadsL : List Nat
  triples3 : List Nat
  ker0Pivs : List Nat
  ker0Dual : List Nat
  ker0Frees : List Nat
  ker0FCombs : List Nat
  ker0Wits : List Nat
  qpEntries : List (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List (Nat × Nat × Nat × List Nat))
  pairWits : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat)
  allLps : List Nat
  rk4OutTrap : List (Nat × List Nat)

/-- Parity of the low `k` bits of `x`, XOR'd with `acc`. -/
def parityNat : Nat → Nat → Bool → Bool
  | 0, _, acc => acc
  | k + 1, x, acc =>
      if x == 0 then acc
      else parityNat k (x >>> 1) (if x &&& 1 == 1 then !acc else acc)

/-- Periodic block bitmask: `2^k` copies of `B` ones at stride `S`. -/
def blockMask (B S : Nat) : Nat → Nat
  | 0 => (1 <<< B) - 1
  | k + 1 =>
      let m := blockMask B S k
      m ||| (m <<< ((1 <<< k) * S))

/-- `2^r1`-bit truth table whose `x`-th bit (`x < 2^r1`) equals `x.testBit r`. -/
def bitTT (r1 r : Nat) : Nat :=
  (blockMask (1 <<< r) (1 <<< (r + 1)) (r1 - 1 - r)) <<< (1 <<< r)

/-- XOR-fold over `xs` selected by the set bits of `m`, starting from `acc`. -/
def xorList : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | x :: xs, m, acc =>
      if m == 0 then acc
      else xorList xs (m >>> 1) (if m &&& 1 == 1 then acc ^^^ x else acc)

/-- Entry `(a, b)` of a 16-bit-per-row packed alternating matrix `S`. -/
def matBit (S a b : Nat) : Bool := S.testBit ((a <<< 4) + b)

/-- Verify `S` encodes a `d × d` alternating matrix (zero diagonal, symmetric). -/
def isPackedAltMat (d S : Nat) : Bool :=
  (List.range d).all fun i =>
    !matBit S i i &&
    (List.range d).all fun j => matBit S i j == matBit S j i

/-- Helper for `wedgePacked`. -/
def wedgePackedGo (u v : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
      let row := (if u.testBit i then v else 0) ^^^ (if v.testBit i then u else 0)
      wedgePackedGo u v i (acc ||| (row <<< (i <<< 4)))

/-- Packed `d × d` alternating wedge matrix `u ∧ v` (`16` bits per row). -/
def wedgePacked (d u v : Nat) : Nat := wedgePackedGo u v d 0

/-- Packed `4×4` Pfaffian on unpacked 4-bit coordinates `q`. -/
def pf4Packed (S q : Nat) : Bool :=
  let a := q &&& 15; let b := (q >>> 4) &&& 15
  let c := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
  xor (xor (matBit S a b && matBit S c e) (matBit S a c && matBit S b e)) (matBit S a e && matBit S b c)

/-- Packed `deg_4` coefficient of `quadFunOfAlt S1 * quadFunOfAlt S2` at `(a, b, c, e)`. -/
def deg4Packed (S1 S2 a b c e : Nat) : Bool :=
  let ab1 := matBit S1 a b; let ce2 := matBit S2 c e
  let ce1 := matBit S1 c e; let ab2 := matBit S2 a b
  let ac1 := matBit S1 a c; let be2 := matBit S2 b e
  let be1 := matBit S1 b e; let ac2 := matBit S2 a c
  let ae1 := matBit S1 a e; let bc2 := matBit S2 b c
  let bc1 := matBit S1 b c; let ae2 := matBit S2 a e
  xor (xor (xor (ab1 && ce2) (ce1 && ab2)) (xor (ac1 && be2) (be1 && ac2)))
      (xor (ae1 && bc2) (bc1 && ae2))

/-- Helper for `deg2QLMat`. -/
def deg2QLMatGo (maskD S w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | a + 1, acc =>
      let ra := (S >>> (a <<< 4)) &&& maskD
      let row := ra &&& (if w.testBit a then maskD ^^^ w else w)
      deg2QLMatGo maskD S w a (acc ||| (row <<< (a <<< 4)))

/-- Packed `d × d` `deg_2` alternating matrix of `quadFunOfAlt S * linForm w`. -/
def deg2QLMat (d maskD S w : Nat) : Nat := deg2QLMatGo maskD S w d 0

/-- Bit-parallel `c`-vector (`c < d`) of `deg_3(quadFunOfAlt S * linForm w)` at `(a, b, c)`. -/
def row3QL (maskD S w a b : Nat) : Nat :=
  (if matBit S a b then w else 0) ^^^
  (if w.testBit b then (S >>> (a <<< 4)) &&& maskD else 0) ^^^
  (if w.testBit a then (S >>> (b <<< 4)) &&& maskD else 0)

/-- Bit-parallel `c`-vector (`c < d`) of `deg_3(quadFunOfAlt S1 * quadFunOfAlt S2)` at `(a, b, c)`. -/
def row3QQ (maskD S1 S2 a b : Nat) : Nat :=
  let r1a := (S1 >>> (a <<< 4)) &&& maskD; let r1b := (S1 >>> (b <<< 4)) &&& maskD
  let r2a := (S2 >>> (a <<< 4)) &&& maskD; let r2b := (S2 >>> (b <<< 4)) &&& maskD
  (if r1a.testBit b then r2a ^^^ r2b else 0) ^^^
  (if r2a.testBit b then r1a ^^^ r1b else 0) ^^^
  (r1a &&& r2b) ^^^ (r1b &&& r2a)

/-- Bit-parallel `e`-vector (`e < d`) of `deg_4(quadFunOfAlt S1 * quadFunOfAlt S2)` at `(a, b, c, e)`. -/
def row4QQ (maskD S1 S2 a b c : Nat) : Nat :=
  let r1a := (S1 >>> (a <<< 4)) &&& maskD; let r1b := (S1 >>> (b <<< 4)) &&& maskD; let r1c := (S1 >>> (c <<< 4)) &&& maskD
  let r2a := (S2 >>> (a <<< 4)) &&& maskD; let r2b := (S2 >>> (b <<< 4)) &&& maskD; let r2c := (S2 >>> (c <<< 4)) &&& maskD
  (if r1a.testBit b then r2c else 0) ^^^ (if r2a.testBit b then r1c else 0) ^^^
  (if r1a.testBit c then r2b else 0) ^^^ (if r2a.testBit c then r1b else 0) ^^^
  (if r1b.testBit c then r2a else 0) ^^^ (if r2b.testBit c then r1a else 0)

/-- Packed `deg_3` linear functional row on triple `tri = (a, b, c)` for `quadFunOfAlt S * linForm w`. -/
def d3RowPacked (S tri : Nat) : Nat :=
  let a := tri &&& 15; let b := (tri >>> 4) &&& 15; let c := (tri >>> 8) &&& 15
  (if matBit S a b then 1 <<< c else 0) ^^^
  (if matBit S a c then 1 <<< b else 0) ^^^
  (if matBit S b c then 1 <<< a else 0)

def quadValid (d q : Nat) : Bool :=
  (q &&& 15) < d && ((q >>> 4) &&& 15) < d && ((q >>> 8) &&& 15) < d && ((q >>> 12) &&& 15) < d

def quadOrdered (d q : Nat) : Bool :=
  let a := q &&& 15; let b := (q >>> 4) &&& 15; let c := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
  a < b && b < c && c < e && e < d

def hexValid (d q : Nat) : Bool :=
  (q &&& 15) < d && ((q >>> 4) &&& 15) < d && ((q >>> 8) &&& 15) < d &&
  ((q >>> 12) &&& 15) < d && ((q >>> 16) &&& 15) < d && ((q >>> 20) &&& 15) < d

def tripleOrdered (d tri : Nat) : Bool :=
  let a := tri &&& 15; let b := (tri >>> 4) &&& 15; let c := (tri >>> 8) &&& 15
  a < b && b < c && c < d

/-- Exact bitmask-ordered span enumeration (`(spanList bs [0])[idx] = xorList bs idx 0`). -/
def spanList : List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc => spanList bs (acc ++ acc.map (· ^^^ b))

def spanTT (basis : List Nat) : Nat :=
  (spanList basis [0]).foldl (fun acc x => acc ||| (1 <<< x)) 0

def zipXor : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x ^^^ y) :: zipXor xs ys

def spanVecs : List (List Nat) → List (List Nat) → List (List Nat)
  | [], acc => acc
  | v :: vs, acc => spanVecs vs (acc ++ acc.map (zipXor v))

def mkEdgeTT (d : Nat) (bP bitTTs : List Nat) : List (List Nat) :=
  let pairs := bP.zip bitTTs
  (List.range d).map fun i =>
    (List.range d).map fun j =>
      let idx := (i <<< 4) + j
      pairs.foldl (fun acc p => if p.1.testBit idx then acc ^^^ p.2 else acc) 0

def pf4TT (eTT : List (List Nat)) (q : Nat) : Nat :=
  let a := q &&& 15; let b := (q >>> 4) &&& 15
  let c := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
  let rA := eTT.getD a []; let rB := eTT.getD b []; let rC := eTT.getD c []
  ((rA.getD b 0 &&& rC.getD e 0) ^^^ (rA.getD c 0 &&& rB.getD e 0)) ^^^ (rA.getD e 0 &&& rB.getD c 0)

def pf6TT (eTT : List (List Nat)) (q : Nat) : Nat :=
  let i0 := q &&& 15; let i1 := (q >>> 4) &&& 15; let i2 := (q >>> 8) &&& 15
  let i3 := (q >>> 12) &&& 15; let i4 := (q >>> 16) &&& 15; let i5 := (q >>> 20) &&& 15
  let r0 := eTT.getD i0 []; let r1 := eTT.getD i1 []; let r2 := eTT.getD i2 []
  let r3 := eTT.getD i3 []; let r4 := eTT.getD i4 []
  let e01 := r0.getD i1 0; let e02 := r0.getD i2 0; let e03 := r0.getD i3 0; let e04 := r0.getD i4 0; let e05 := r0.getD i5 0
  let e12 := r1.getD i2 0; let e13 := r1.getD i3 0; let e14 := r1.getD i4 0; let e15 := r1.getD i5 0
  let e23 := r2.getD i3 0; let e24 := r2.getD i4 0; let e25 := r2.getD i5 0
  let e34 := r3.getD i4 0; let e35 := r3.getD i5 0
  let e45 := r4.getD i5 0
  let p2345 := ((e23 &&& e45) ^^^ (e24 &&& e35)) ^^^ (e25 &&& e34)
  let p1345 := ((e13 &&& e45) ^^^ (e14 &&& e35)) ^^^ (e15 &&& e34)
  let p1245 := ((e12 &&& e45) ^^^ (e14 &&& e25)) ^^^ (e15 &&& e24)
  let p1235 := ((e12 &&& e35) ^^^ (e13 &&& e25)) ^^^ (e15 &&& e23)
  let p1234 := ((e12 &&& e34) ^^^ (e13 &&& e24)) ^^^ (e14 &&& e23)
  ((((e01 &&& p2345) ^^^ (e02 &&& p1345)) ^^^ (e03 &&& p1245)) ^^^ (e04 &&& p1235)) ^^^ (e05 &&& p1234)

/-- Lightweight binary search tree for fast `Nat` set membership in the kernel. -/
inductive NatBST where
  | empty
  | node (v : Nat) (l r : NatBST)

def NatBST.insert (x : Nat) : NatBST → NatBST
  | .empty => .node x .empty .empty
  | .node v l r =>
      if x == v then .node v l r
      else if x < v then .node v (l.insert x) r
      else .node v l (r.insert x)

def NatBST.mem (x : Nat) : NatBST → Bool
  | .empty => false
  | .node v l r =>
      if x == v then true
      else if x < v then l.mem x
      else r.mem x

def NatBST.ofList (xs : List Nat) : NatBST :=
  xs.foldl (fun t x => t.insert x) .empty

/-- Helper for `checkRrefDual`: build disjoint bitmask of indices `< nbits`. -/
def buildDisjointMask (nbits : Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | p :: ps, acc =>
      if p >= nbits || acc.testBit p then none
      else buildDisjointMask nbits ps (acc ||| (1 <<< p))

/-- Verify RREF dual-annihilator decomposition of `span(basis) ≤ 𝔽₂^nbits`. -/
def checkRrefDual (nbits : Nat) (basis pivs dual frees fcombs : List Nat) : Bool :=
  if pivs.length != dual.length || frees.length != fcombs.length then false else
  match buildDisjointMask nbits pivs 0, buildDisjointMask nbits frees 0 with
  | some pivMask, some freeMask =>
      let full := (1 <<< nbits) - 1
      if (pivMask ||| freeMask) != full || (pivMask &&& freeMask) != 0 then false else
      let pd := pivs.zip dual
      let okDual := pd.all fun (p, E) => E < (1 <<< nbits) && (E &&& pivMask) == (1 <<< p)
      let okFree := (frees.zip fcombs).all fun (f, comb) =>
        let gen := pd.foldl (fun acc (p, E) => if E.testBit f then acc ||| (1 <<< p) else acc) (1 <<< f)
        gen == xorList basis comb 0
      okDual && okFree
  | _, _ => false

/-- Bit-parallel signature trie for `O(2^k)` Type-L `deg_4` collision verification. -/
inductive SigTrie where
  | empty
  | leaf (planes : List (Nat × Nat))
  | node (z o : SigTrie)

def SigTrie.insert : List Bool → Nat × Nat → SigTrie → SigTrie
  | [], p, .empty => .leaf [p]
  | [], p, .leaf ps => .leaf (p :: ps)
  | [], _, .node z o => .node z o
  | false :: bs, p, .empty => .node (SigTrie.insert bs p .empty) .empty
  | true :: bs, p, .empty => .node .empty (SigTrie.insert bs p .empty)
  | false :: bs, p, .node z o => .node (SigTrie.insert bs p z) o
  | true :: bs, p, .node z o => .node z (SigTrie.insert bs p o)
  | _ :: _, _, .leaf ps => .leaf ps

def SigTrie.lookup : List Bool → SigTrie → List (Nat × Nat)
  | _, .empty => []
  | [], .leaf ps => ps
  | _ :: _, .leaf _ => []
  | [], .node _ _ => []
  | false :: bs, .node z _ => z.lookup bs
  | true :: bs, .node _ o => o.lookup bs

def isValidQstarColl (hasCommon : Bool) (p1 p2 : Nat × Nat) : Bool :=
  if !hasCommon then false else
  let a1 := p1.1; let a2 := p1.2; let a3 := a1 ^^^ a2
  let b1 := p2.1; let b2 := p2.2; let b3 := b1 ^^^ b2
  let inB (x : Nat) : Bool := x == b1 || x == b2 || x == b3
  let checkR1 (r1 r2 : Nat) : Bool :=
    r1 >= 1 && r1 <= 3 && inB r1 &&
    let r3 := if b1 == r1 then b2 else b1
    let r4 := r2 ^^^ r3
    r4 >= 1 && r4 <= 3 && r4 != r1
  checkR1 a1 a2 || checkR1 a2 a1 || checkR1 a3 a1

def checkListPairs (hasCommon : Bool) : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => ps.all (isValidQstarColl hasCommon p) && checkListPairs hasCommon ps

def SigTrie.validQstar (hasCommon : Bool) : SigTrie → Bool
  | .empty => true
  | .leaf ps => checkListPairs hasCommon ps
  | .node z o => z.validQstar hasCommon && o.validQstar hasCommon

def checkMaskHits (kMax x : Nat) (aPlanes : List (Nat × Nat))
    (pairHit : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => true
  | n + 1, mask =>
      let y := kMax - (n + 1)
      let okY := if mask &&& 1 == 1 then aPlanes.all fun (a1, a2) => pairHit a1 a2 x y else true
      okY && checkMaskHits kMax x aPlanes pairHit n (mask >>> 1)

def SigTrie.checkHits (kMax allOnesK x : Nat) (qTTs : List Nat)
    (pairHit : Nat → Nat → Nat → Nat → Bool) : SigTrie → Nat → Bool
  | _, 0 => true
  | .empty, _ => true
  | .leaf aPlanes, mask => checkMaskHits kMax x aPlanes pairHit kMax mask
  | .node z o, mask =>
      match qTTs with
      | [] => false
      | qtt :: rest =>
          z.checkHits kMax allOnesK x rest pairHit (mask &&& (allOnesK ^^^ qtt)) &&
          o.checkHits kMax allOnesK x rest pairHit (mask &&& qtt)

def msbNat : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => if x.testBit k then k else msbNat k x

def allPairsGoB (a : Nat) (f : Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f a (a + 1 + k) && allPairsGoB a f k

def allPairsGoA (d : Nat) (f : Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | a + 1 => allPairsGoB a f (d - (a + 1)) && allPairsGoA d f a

def allPairsBound (d : Nat) (f : Nat → Nat → Bool) : Bool := allPairsGoA d f d

def allTriplesGoC (a b : Nat) (f : Nat → Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | kc + 1 => f a b (b + 1 + kc) && allTriplesGoC a b f kc

def allTriplesGoB (d a : Nat) (f : Nat → Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | kb + 1 =>
      let b := a + 1 + kb
      allTriplesGoC a b f (d - (b + 1)) && allTriplesGoB d a f kb

def allTriplesGoA (d : Nat) (f : Nat → Nat → Nat → Bool) : Nat → Bool
  | 0 => true
  | a + 1 => allTriplesGoB d a f (d - (a + 1)) && allTriplesGoA d f a

def allTriplesBound (d : Nat) (f : Nat → Nat → Nat → Bool) : Bool := allTriplesGoA d f d

/-- Top-level recursive helpers for `checkTier1Cert` (clean structural induction). -/
def deg4RowBitmask (Ss a b cc e : Nat) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | Sr :: rest, bit, acc =>
      deg4RowBitmask Ss a b cc e rest (bit <<< 1) (if deg4Packed Sr Ss a b cc e then acc ||| bit else acc)

def checkTFLoop (qtrapDual : List Nat) : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | rowY :: rs, wy :: ws =>
      wy.length == qtrapDual.length &&
      (qtrapDual.zip wy).all (fun (H, w) => xorList rowY w 0 == H) &&
      checkTFLoop qtrapDual rs ws
  | _, _ => false

def packKer0Row (d tri : Nat) : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | Sj :: rest, sh, acc => packKer0Row d tri rest (sh + d) (acc ||| (d3RowPacked Sj tri <<< sh))

def mkK0Basis (d : Nat) : List (Nat × Nat × Nat) → Nat → List Nat
  | [], _ => []
  | (_, aj, bj) :: rest, sh => (aj <<< sh) :: (bj <<< sh) :: mkK0Basis d rest (sh + d)

def checkQpLoop (d mDim limD limK maskD shQp : Nat) (ker0Rows triples3 qtP : List Nat)
    (qstarP_diags : List (Nat × Nat)) (allLpsBST : NatBST) :
    List Nat → List (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List (Nat × Nat × Nat × List Nat)) → Bool
  | [], [] => true
  | Sqp :: ss, (uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits) :: es =>
      let combRows := (ker0Rows.zip triples3).map fun (kr, tri) =>
        kr ||| (d3RowPacked Sqp tri <<< shQp)
      let okRref := uBasis.all (· < limD) &&
        checkRrefDual d uBasis uPivs uDual uFrees uFCombs &&
        uDual.length == uWits.length &&
        (uDual.zip uWits).all fun (u, w) => xorList combRows w 0 == (u <<< shQp)
      let okRed := (spanList uBasis [0]).tail!.all fun lp =>
        if lp == 0 then true else
        allLpsBST.mem lp &&
        match redWits.find? (fun rw => rw.1 == lp) with
        | none => false
        | some (_, qtRed, wRed, mRed) =>
            qtRed < limK && wRed < limD && mRed.length == mDim && mRed.all (· < limD) &&
            let Sqt := xorList qtP qtRed 0
            let mPairs := (qstarP_diags.zip mRed).filter (fun (_, mj) => mj != 0)
            let okDeg3 := allPairsBound d fun a b =>
              let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b)
                          (row3QL maskD Sqp lp a b)
              (w3 >>> (b + 1)) == 0
            let d2Init := deg2QLMat d maskD Sqp lp ^^^ Sqt ^^^ wedgePacked d lp wRed
            let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
              acc ^^^ deg2QLMat d maskD Sj mj ^^^ wedgePacked d mj dj) d2Init
            okDeg3 && d2Tot == 0
      okRref && okRed && checkQpLoop d mDim limD limK maskD shQp ker0Rows triples3 qtP qstarP_diags allLpsBST ss es
  | _, _ => false

def buildTrieAGoA2 (hasCommon : Bool) (limM a1 : Nat) (qTTs : List Nat) : Nat → Nat → SigTrie → Option SigTrie
  | 0, _, tCur => some tCur
  | fuel + 1, a2, tCur =>
      if a2 >= limM then some tCur
      else if a2 < (a1 ^^^ a2) then
        let bits := qTTs.map (fun qtt => qtt.testBit a2)
        if bits.all (· == false) then
          if hasCommon && a1 == 1 && a2 == 2 then
            buildTrieAGoA2 hasCommon limM a1 qTTs fuel (a2 + 1) tCur
          else none
        else buildTrieAGoA2 hasCommon limM a1 qTTs fuel (a2 + 1) (tCur.insert bits (a1, a2))
      else buildTrieAGoA2 hasCommon limM a1 qTTs fuel (a2 + 1) tCur

def buildTrieA (hasCommon : Bool) (limM : Nat) : Nat → List (List Nat) → SigTrie → Option SigTrie
  | _, [], t => some t
  | a1, qTTs :: rest, t =>
      if a1 == 0 then buildTrieA hasCommon limM 1 rest t
      else if a1 >= limM then some t
      else
        match buildTrieAGoA2 hasCommon limM a1 qTTs limM (a1 + 1) t with
        | none => none
        | some t' => buildTrieA hasCommon limM (a1 + 1) rest t'

def scanTrieX (kDim limK allOnesK maskOutQstar : Nat) (trieA : SigTrie)
    (pairHit : Nat → Nat → Nat → Nat → Bool) : Nat → List (List Nat) → Bool
  | _, [] => true
  | x, qTTs :: rest =>
      if x == 0 then scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit 1 rest
      else
        let maskX := (allOnesK ^^^ ((1 <<< (x + 1)) - 1)) &&&
                     (allOnesK ^^^ bitTT kDim (msbNat kDim x)) &&&
                     maskOutQstar
        trieA.checkHits limK allOnesK x qTTs pairHit maskX &&
        scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit (x + 1) rest

/-- **Master Pure-Kernel Tier-1 Certificate Checker (`checkTier1Cert`):**
Verifies all 10 algebraic conditions required to prove `OneSlackSealed (certAmbientSubspace c)`. -/
def checkTier1Cert (c : Tier1Cert) : Bool :=
  let d := c.d; let r1 := c.r1
  if !(0 < d && d <= 12 && 0 < r1 && r1 <= 12 && c.basisS.length == r1) then false else
  let bP := c.basisS
  if !(bP.all (isPackedAltMat d)) then false else
  let limR1 := 1 <<< r1
  let limD := 1 <<< d
  let maskD := limD - 1
  let allOnes := (1 <<< limR1) - 1
  let bitTTs := (List.range r1).map (bitTT r1)
  let eTT := mkEdgeTT d bP bitTTs
  -- 1. Injectivity
  let injTT := eTT.foldl (fun acc row => row.foldl (· ||| ·) acc) 0
  if injTT != allOnes - 1 then false else
  -- 2. rk2Basis & m4
  let rk2Masks := c.rk2Basis.map (·.1)
  let mDim := rk2Masks.length
  let limM := 1 <<< mDim
  let qstarP := rk2Masks.map (fun m => xorList bP m 0)
  let qstarDiags := c.rk2Basis.map fun (_, aj, bj) => aj &&& bj
  let okRk2 := (c.rk2Basis.zip qstarP).all fun ((cj, aj, bj), Sj) =>
    cj < limR1 && aj < limD && bj < limD && Sj == wedgePacked d aj bj
  let okCommon := !c.hasCommon || match c.rk2Basis with
    | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
    | _ => false
  let qstarTT := spanTT rk2Masks
  let covM4 := c.m4.foldl (fun acc q => acc ||| pf4TT eTT q) 0
  let okM4 := c.m4.all (quadValid d) && ((covM4 ||| qstarTT) == allOnes)
  if !(okRk2 && okCommon && okM4) then false else
  -- 3. qtrap
  let qtMasks := rk2Masks ++ c.qprimeBasis
  let kDim := qtMasks.length
  let limK := 1 <<< kDim
  let qprimeP := c.qprimeBasis.map (fun m => xorList bP m 0)
  let qtP := qstarP ++ qprimeP
  let qtrapTT := spanTT qtMasks
  let dualKerTT := c.qtrapDual.foldl (fun acc H => acc &&& (allOnes ^^^ xorList bitTTs H 0)) allOnes
  let okQtrap :=
    c.qprimeBasis.all (· < limR1) &&
    !c.qtrapDual.isEmpty &&
    c.qtrapDual.all (· < limR1) &&
    qtrapTT == dualKerTT &&
    qtrapTT < allOnes &&
    (spanList qtMasks [0]).tail!.all (· != 0)
  if !okQtrap then false else
  -- 4. m6 & Case 1
  let covM6 := c.m6.foldl (fun acc q => acc ||| pf6TT eTT q) 0
  if !(c.m6.all (hexValid d)) then false else
  let okCase1 := match c.case1 with
    | .univ lam =>
        0 < lam && lam < limR1 &&
        rk2Masks.all (fun b => !parityNat r1 (lam &&& b) false) &&
        ((covM6 ||| (allOnes ^^^ xorList bitTTs lam 0)) == allOnes)
    | .ch1 lam0 rk4Out ch1Planes =>
        let rk4TT := rk4Out.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
        let rk4Packed := rk4Out.map fun e => (e.1, xorList bP e.1 0)
        let lookupSm (m : Nat) : Nat :=
          match rk4Packed.find? (fun p => p.1 == m) with
          | some p => p.2
          | none => 0
        let wedgeBST := NatBST.ofList (ch1Planes.map fun (u, v, _, _) => wedgePacked d u v)
        let okRk4 := rk4Out.all fun (m, b4, colMasks) =>
          let Sm := lookupSm m
          m < limR1 && b4.length == 4 && b4.all (· < limD) && colMasks.length == d &&
          ((List.range d).zip colMasks).all (fun (j, cm) => ((Sm >>> (j <<< 4)) &&& maskD) == xorList b4 cm 0) &&
          let sp := (spanList b4 [0]).tail!
          sp.all fun x => sp.all fun y =>
            !(x < y && y < (x ^^^ y)) || wedgeBST.mem (wedgePacked d x y)
        let okPlanes := ch1Planes.all fun (u, v, lamp, kl) =>
          let Sg := wedgePacked d u v
          u < limD && v < limD && 0 < lamp && lamp < limR1 &&
          rk2Masks.all (fun b => !parityNat r1 (lamp &&& b) false) &&
          rk4Out.all fun (m, _, _) =>
            !parityNat r1 (lamp &&& m) false ||
            kl.any fun (m', q) => m' == m && quadValid d q && pf4Packed (lookupSm m ^^^ Sg) q
        0 < lam0 && lam0 < limR1 &&
        rk2Masks.all (fun b => !parityNat r1 (lam0 &&& b) false) &&
        ((covM6 ||| qstarTT ||| rk4TT) == allOnes) && okRk4 && okPlanes
  if !okCase1 then false else
  -- 5. Type F
  let okTFQuads := c.quadsF.all (quadOrdered d)
  let tFBasis : List (List Nat) := qtP.map fun Ss =>
    c.quadsF.map fun q =>
      let a := q &&& 15; let b := (q >>> 4) &&& 15
      let cc := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
      deg4RowBitmask Ss a b cc e bP 1 0
  let zeroRowF := c.quadsF.map (fun _ => 0)
  let allRowsF := (spanVecs tFBasis [zeroRowF]).tail!
  if !(okTFQuads && checkTFLoop c.qtrapDual allRowsF c.typeFWits) then false else
  -- 6. Type L ker0
  if !(c.triples3.all (tripleOrdered d)) then false else
  let ker0Rows : List Nat := c.triples3.map fun tri => packKer0Row d tri qstarP 0 0
  let k0BasisBase := mkK0Basis d c.rk2Basis 0
  let k0Basis := if c.hasCommon then
      match c.rk2Basis with
      | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< d)]
      | _ => k0BasisBase
    else k0BasisBase
  let okKer0 :=
    checkRrefDual (mDim * d) k0Basis c.ker0Pivs c.ker0Dual c.ker0Frees c.ker0FCombs &&
    c.ker0Dual.length == c.ker0Wits.length &&
    (c.ker0Dual.zip c.ker0Wits).all fun (E, w) => xorList ker0Rows w 0 == E
  if !okKer0 then false else
  -- 7. allLps & qpEntries
  let allLpsBST := NatBST.ofList c.allLps
  let okAllLps :=
    c.allLps.all (fun lp => 0 < lp && lp < limD) &&
    c.rk2Basis.all (fun (_, aj, bj) =>
      (aj == 0 || allLpsBST.mem aj) && (bj == 0 || allLpsBST.mem bj) &&
      ((aj ^^^ bj) == 0 || allLpsBST.mem (aj ^^^ bj))) &&
    (!c.hasCommon || match c.rk2Basis with
      | (_, a0, b0) :: (_, _, b1) :: _ =>
          (spanList [a0, b0, b1] [0]).tail!.all (fun v => v == 0 || allLpsBST.mem v)
      | _ => false)
  if !okAllLps then false else
  let allQp := (spanList qprimeP [0]).tail!
  let shQp := mDim * d
  let qstarP_diags := qstarP.zip qstarDiags
  if !checkQpLoop d mDim limD limK maskD shQp ker0Rows c.triples3 qtP qstarP_diags allLpsBST allQp c.qpEntries then false else
  -- 8. Type L sig4 SigTrie
  if !(c.quadsL.all (quadOrdered d)) then false else
  let bitTTsK := (List.range kDim).map (bitTT kDim)
  let allOnesK := (1 <<< limK) - 1
  let basisQTT : List (List Nat) := qtP.map fun Ss =>
    c.quadsL.map fun q =>
      let a := q &&& 15; let b := (q >>> 4) &&& 15
      let cc := (q >>> 8) &&& 15; let e := (q >>> 12) &&& 15
      xorList bitTTsK (deg4RowBitmask Ss a b cc e qtP 1 0) 0
  let zeroQTT := c.quadsL.map (fun _ => 0)
  let allQTT := spanVecs basisQTT [zeroQTT]
  let zeroBits := c.quadsL.map (fun _ => false)
  let okP7 := match buildTrieA c.hasCommon limM 0 allQTT (SigTrie.empty.insert zeroBits (0, 0)) with
    | none => false
    | some trieA =>
        if !trieA.validQstar c.hasCommon then false else
        let pairHit (a1 a2 x y : Nat) : Bool :=
          c.pairWits.any fun (pa1, pa2, pb1, pb2, _, _, _, _) =>
            pa1 == a1 && pa2 == a2 && pb1 == x && pb2 == y
        let maskOutQstar := allOnesK ^^^ ((1 <<< limM) - 1)
        scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit 0 allQTT
  if !okP7 then false else
  -- 9. pairWits bit-parallel deg4, deg3, deg2
  let maskM := limM - 1
  let okPairWits := c.pairWits.all fun (a1, a2, b1, b2, r1p, r2p, qtc, Ms) =>
    let inB (z : Nat) : Bool := z == b1 || z == b2 || z == (b1 ^^^ b2)
    a1 < limM && a2 < limM &&
    0 < r1p && r1p < limM && limM <= r2p && r2p < limK &&
    r1p != r2p && inB r1p && inB r2p &&
    qtc < limK && Ms.length == mDim && Ms.all (· < limD) &&
    let SA1 := xorList qtP a1 0; let dA1 := xorList qstarDiags (a1 &&& maskM) 0
    let SA2 := xorList qtP a2 0; let dA2 := xorList qstarDiags (a2 &&& maskM) 0
    let SR1 := xorList qtP r1p 0; let dR1 := xorList qstarDiags (r1p &&& maskM) 0
    let SR2 := xorList qtP r2p 0; let dR2 := xorList qstarDiags (r2p &&& maskM) 0
    let Sqt := xorList qtP qtc 0
    let mPairs := (qstarP_diags.zip Ms).filter (fun (_, mj) => mj != 0)
    let hasA := a1 != 0
    let okDeg4 := allTriplesBound d fun a b cc =>
      let wR := row4QQ maskD SR1 SR2 a b cc
      let wA := if hasA then row4QQ maskD SA1 SA2 a b cc else 0
      ((wR ^^^ wA) >>> (cc + 1)) == 0
    let okDeg3 := allPairsBound d fun a b =>
      let wR := row3QQ maskD SR1 SR2 a b ^^^ row3QL maskD SR1 dR2 a b ^^^ row3QL maskD SR2 dR1 a b
      let wA := if hasA then row3QQ maskD SA1 SA2 a b ^^^ row3QL maskD SA1 dA2 a b ^^^ row3QL maskD SA2 dA1 a b else 0
      let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b) (wR ^^^ wA)
      (w3 >>> (b + 1)) == 0
    let d2R := (SR1 &&& SR2) ^^^ deg2QLMat d maskD SR1 dR2 ^^^ deg2QLMat d maskD SR2 dR1 ^^^ wedgePacked d dR1 dR2
    let d2A := if hasA then (SA1 &&& SA2) ^^^ deg2QLMat d maskD SA1 dA2 ^^^ deg2QLMat d maskD SA2 dA1 ^^^ wedgePacked d dA1 dA2 else 0
    let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
      acc ^^^ deg2QLMat d maskD Sj mj ^^^ wedgePacked d mj dj) (d2R ^^^ d2A ^^^ Sqt)
    okDeg4 && okDeg3 && d2Tot == 0
  if !okPairWits then false else
  -- 10. L4 rk4OutTrap
  let rk4OutTrapTT := c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
  if (covM6 ||| qtrapTT ||| rk4OutTrapTT) != allOnes then false else
  c.rk4OutTrap.all fun (m, ws) =>
    let Sm := xorList bP m 0
    m < limR1 && ws.length == c.allLps.length &&
    (c.allLps.zip ws).all fun (lp, w) =>
      w < limD &&
      parityNat d (lp &&& w) false &&
      (List.range d).all fun i =>
        !parityNat d (((Sm >>> (i <<< 4)) &&& maskD) &&& w) false

/-! ### 3.2 Bit-Level Bridge Lemmas (`Nat` Bitmasks ↔ `ZMod 2` Vectors & Alternating Matrices) -/

/-- Interpret the low `d` bits of a `Nat` as a vector in `Fin d → ZMod 2`. -/
def natToVec (d : ℕ) (m : ℕ) : Fin d → ZMod 2 :=
  fun i => if m.testBit i.val then 1 else 0

/-- Interpret a 16-bit-per-row packed `Nat` as a `d × d` matrix over `ZMod 2`. -/
def natToAltMat (d : ℕ) (S : ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => if matBit S i.val j.val then 1 else 0

/-- Encode a `ZMod 2` vector `v : Fin d → ZMod 2` back into a `Nat < 2^d`. -/
def vecToNat {d : ℕ} (v : Fin d → ZMod 2) : ℕ :=
  (List.finRange d).foldl (fun acc i => if v i = 1 then acc ||| (1 <<< i.val) else acc) 0

/-- The quadratic ambient subspace spanned by `affineSubspace c.d` and `c.basisS`. -/
def certAmbientSubspace (c : Tier1Cert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔
    Submodule.span (ZMod 2) (Set.range fun r : Fin c.basisS.length =>
      quadFunOfAlt (natToAltMat c.d (c.basisS[r.val]'r.isLt)))

private theorem ite_z2_xor (p q : Bool) :
    (if xor p q then (1 : ZMod 2) else 0) =
    (if p then (1 : ZMod 2) else 0) + (if q then (1 : ZMod 2) else 0) := by
  cases p <;> cases q <;> decide

private theorem ite_z2_and (p q : Bool) :
    (if (p && q) then (1 : ZMod 2) else 0) =
    (if p then (1 : ZMod 2) else 0) * (if q then (1 : ZMod 2) else 0) := by
  cases p <;> cases q <;> decide

private theorem ite_z2_eq_zero_iff (p : Bool) :
    ((if p then (1 : ZMod 2) else 0) = 0) ↔ p = false := by
  cases p <;> decide

private theorem ite_z2_eq_one_iff (p : Bool) :
    ((if p then (1 : ZMod 2) else 0) = 1) ↔ p = true := by
  cases p <;> decide

theorem natToVec_zero (d : ℕ) : natToVec d 0 = 0 := by
  funext i; simp [natToVec]

theorem natToVec_xor (d u v : ℕ) :
    natToVec d (u ^^^ v) = natToVec d u + natToVec d v := by
  funext i
  simp only [natToVec, Pi.add_apply, Nat.testBit_xor]
  exact ite_z2_xor _ _

theorem natToVec_and (d u v : ℕ) :
    natToVec d (u &&& v) = hadamardVec (natToVec d u) (natToVec d v) := by
  funext i
  simp only [natToVec, hadamardVec, Nat.testBit_and]
  exact ite_z2_and _ _

theorem natToVec_vecToNat {d : ℕ} (v : Fin d → ZMod 2) :
    natToVec d (vecToNat v) = v := by
  have hfold : ∀ (l : List (Fin d)) (acc : ℕ) (k : ℕ),
      (l.foldl (fun a i => if v i = 1 then a ||| (1 <<< i.val) else a) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ i ∈ l, i.val = k ∧ v i = 1 := by
    intro l
    induction l with
    | nil => intro acc k; simp
    | cons a tl ih =>
        intro acc k
        simp only [List.foldl_cons, ih, List.mem_cons]
        split_ifs with hva
        · simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow, decide_eq_true_eq]
          constructor
          · rintro ((h | hka) | ⟨i, hi, hik, hvi⟩)
            · exact Or.inl h
            · exact Or.inr ⟨a, Or.inl rfl, hka, hva⟩
            · exact Or.inr ⟨i, Or.inr hi, hik, hvi⟩
          · rintro (h | ⟨i, rfl | hi, hik, hvi⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr hik)
            · exact Or.inr ⟨i, hi, hik, hvi⟩
        · constructor
          · rintro (h | ⟨i, hi, hik, hvi⟩)
            · exact Or.inl h
            · exact Or.inr ⟨i, Or.inr hi, hik, hvi⟩
          · rintro (h | ⟨i, rfl | hi, hik, hvi⟩)
            · exact Or.inl h
            · exact absurd hvi hva
            · exact Or.inr ⟨i, hi, hik, hvi⟩
  funext i
  have hiff := hfold (List.finRange d) 0 i.val
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and] at hiff
  simp only [natToVec, vecToNat]
  rcases z2_eq_zero_or_one (v i) with h0 | h1
  · have hf : (List.foldl (fun acc j => if v j = 1 then acc ||| 1 <<< j.val else acc) 0 (List.finRange d)).testBit i.val = false := by
      cases hb : (List.foldl (fun acc j => if v j = 1 then acc ||| 1 <<< j.val else acc) 0 (List.finRange d)).testBit i.val
      · rfl
      · obtain ⟨j, hji, hvj⟩ := hiff.mp hb
        have : j = i := Fin.ext hji
        rw [this, h0] at hvj; exact absurd hvj (by decide)
    simp [hf, h0]
  · have ht : (List.foldl (fun acc j => if v j = 1 then acc ||| 1 <<< j.val else acc) 0 (List.finRange d)).testBit i.val = true :=
      hiff.mpr ⟨i, rfl, h1⟩
    simp [ht, h1]

theorem vecToNat_lt {d : ℕ} (v : Fin d → ZMod 2) : vecToNat v < 2 ^ d := by
  have hfold : ∀ (l : List (Fin d)) (acc : ℕ), acc < 2 ^ d →
      l.foldl (fun a i => if v i = 1 then a ||| (1 <<< i.val) else a) acc < 2 ^ d := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a tl ih =>
        intro acc h
        simp only [List.foldl_cons]
        apply ih
        split_ifs
        · refine Nat.or_lt_two_pow h ?_
          simp only [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by omega) a.isLt
        · exact h
  exact hfold (List.finRange d) 0 (Nat.two_pow_pos d)

theorem natToVec_inj {d u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ d)
    (heq : natToVec d u = natToVec d v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < d
  · have h := congrFun heq ⟨k, hk⟩
    simp only [natToVec] at h
    cases hu' : u.testBit k <;> cases hv' : v.testBit k <;> simp [hu', hv'] at h ⊢
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem natToAltMat_zero (d : ℕ) : natToAltMat d 0 = 0 := by
  ext i j; simp [natToAltMat, matBit]

theorem natToAltMat_xor (d S₁ S₂ : ℕ) :
    natToAltMat d (S₁ ^^^ S₂) = natToAltMat d S₁ + natToAltMat d S₂ := by
  ext i j
  simp only [natToAltMat, matBit, Matrix.of_apply, Matrix.add_apply, Nat.testBit_xor]
  exact ite_z2_xor _ _

theorem isAltMat_of_isPackedAltMat {d S : ℕ} (h : isPackedAltMat d S = true) :
    IsAltMat (natToAltMat d S) := by
  simp only [isPackedAltMat, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  constructor
  · intro i
    have hi := (h i.val i.isLt).1
    simp [natToAltMat, hi]
  · intro i j
    have hij := (h i.val i.isLt).2 j.val j.isLt
    simp [natToAltMat, hij]

theorem xorList_acc (xs : List Nat) (m acc : Nat) :
    xorList xs m acc = acc ^^^ xorList xs m 0 := by
  induction xs generalizing m acc with
  | nil => simp [xorList]
  | cons x xs ih =>
      unfold xorList
      by_cases hm : m = 0
      · simp [hm]
      · simp only [beq_iff_eq, hm, ↓reduceIte]
        rw [ih (m >>> 1), ih (m >>> 1) (if m &&& 1 = 1 then 0 ^^^ x else 0)]
        split_ifs
        · simp [Nat.zero_xor, Nat.xor_assoc]
        · simp

theorem xorList_testBit_z2 (xs : List Nat) (m acc k : Nat) :
    (if (xorList xs m acc).testBit k then (1 : ZMod 2) else 0) =
    (if acc.testBit k then (1 : ZMod 2) else 0) +
    ∑ i : Fin xs.length, (if m.testBit i.val then (1 : ZMod 2) else 0) *
      (if (xs[i.val]'i.isLt).testBit k then (1 : ZMod 2) else 0) := by
  induction xs generalizing m acc with
  | nil => simp only [xorList, List.length_nil, Fin.sum_univ_zero, add_zero]
           rfl
  | cons x xs ih =>
      unfold xorList
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [beq_iff_eq, hm, ↓reduceIte]
        rw [ih]
        have hsum_cons : (∑ i : Fin (x :: xs).length,
            (if m.testBit i.val then (1 : ZMod 2) else 0) *
            (if ((x :: xs)[i.val]'i.isLt).testBit k then (1 : ZMod 2) else 0)) =
            (if m.testBit 0 then (1 : ZMod 2) else 0) * (if x.testBit k then (1 : ZMod 2) else 0) +
            ∑ i : Fin xs.length, (if m.testBit (i.val + 1) then (1 : ZMod 2) else 0) *
              (if (xs[i.val]'i.isLt).testBit k then (1 : ZMod 2) else 0) :=
          Fin.sum_univ_succ (n := xs.length) _
        rw [hsum_cons]
        have hm0 : (m &&& 1 = 1) ↔ m.testBit 0 = true := by
          rw [Nat.testBit_zero, Nat.and_one_is_mod]
          rcases Nat.mod_two_eq_zero_or_one m with hmod0 | hmod1
          · simp [hmod0]
          · simp [hmod1]
        have hsh : ∀ i : Fin xs.length, (m >>> 1).testBit i.val = m.testBit (i.val + 1) := by
          intro i; rw [Nat.testBit_shiftRight, add_comm]
        simp only [hsh]
        by_cases h0 : m.testBit 0 = true
        · have h0' : m &&& 1 = 1 := hm0.mpr h0
          simp only [h0, h0', ↓reduceIte, one_mul, Nat.testBit_xor]
          rw [ite_z2_xor, add_assoc]
        · have h0f : m.testBit 0 = false := Bool.eq_false_iff.mpr h0
          have h0' : ¬ m &&& 1 = 1 := fun h => h0 (hm0.mp h)
          simp only [h0f, h0', Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]

theorem xorList_xor (xs : List Nat) (m₁ m₂ : Nat) :
    xorList xs (m₁ ^^^ m₂) 0 = xorList xs m₁ 0 ^^^ xorList xs m₂ 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 := xorList_testBit_z2 xs (m₁ ^^^ m₂) 0 k
  have h2 := xorList_testBit_z2 xs m₁ 0 k
  have h3 := xorList_testBit_z2 xs m₂ 0 k
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at h1 h2 h3
  have hsum : (if (xorList xs (m₁ ^^^ m₂) 0).testBit k then (1 : ZMod 2) else 0) =
      (if (xorList xs m₁ 0 ^^^ xorList xs m₂ 0).testBit k then (1 : ZMod 2) else 0) := by
    rw [h1, Nat.testBit_xor, ite_z2_xor, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_xor, ite_z2_xor, add_mul]
  cases a : (xorList xs (m₁ ^^^ m₂) 0).testBit k <;>
    cases b : (xorList xs m₁ 0 ^^^ xorList xs m₂ 0).testBit k <;>
    simp [a, b] at hsum ⊢

theorem natToVec_xorList (d : ℕ) (xs : List Nat) (m : Nat) :
    natToVec d (xorList xs m 0) =
    ∑ i : Fin xs.length, (if m.testBit i.val then (1 : ZMod 2) else 0) • natToVec d (xs[i.val]'i.isLt) := by
  funext k
  simp only [natToVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h := xorList_testBit_z2 xs m 0 k.val
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at h
  exact h

theorem natToAltMat_xorList (d : ℕ) (xs : List Nat) (m : Nat) :
    natToAltMat d (xorList xs m 0) =
    ∑ i : Fin xs.length, (if m.testBit i.val then (1 : ZMod 2) else 0) • natToAltMat d (xs[i.val]'i.isLt) := by
  ext a b
  simp only [natToAltMat, matBit, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have h := xorList_testBit_z2 xs m 0 ((a.val <<< 4) + b.val)
  simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at h
  exact h

theorem isAltMat_xorList {d : ℕ} {xs : List Nat}
    (hxs : ∀ S ∈ xs, IsAltMat (natToAltMat d S)) (m : Nat) :
    IsAltMat (natToAltMat d (xorList xs m 0)) := by
  rw [natToAltMat_xorList]
  constructor
  · intro i
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [(hxs _ (List.getElem_mem r.isLt)).1 i, mul_zero]
  · intro i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(hxs _ (List.getElem_mem r.isLt)).2 i j]

theorem parityNat_z2 : ∀ (k x : ℕ) (acc : Bool),
    (if parityNat k x acc then (1 : ZMod 2) else 0) =
    (if acc then (1 : ZMod 2) else 0) +
    ∑ i : Fin k, (if x.testBit i.val then (1 : ZMod 2) else 0)
  | 0, _, acc => by simp only [parityNat, Fin.sum_univ_zero, add_zero]; rfl
  | k + 1, x, acc => by
      unfold parityNat
      by_cases hx : x = 0
      · subst hx; simp
      · simp only [beq_iff_eq, hx, ↓reduceIte]
        rw [parityNat_z2 k]
        conv_rhs => rw [Fin.sum_univ_succ]
        have hx0 : (x &&& 1 = 1) ↔ x.testBit 0 = true := by
          rw [Nat.testBit_zero, Nat.and_one_is_mod]
          rcases Nat.mod_two_eq_zero_or_one x with hmod0 | hmod1
          · simp [hmod0]
          · simp [hmod1]
        have hsh : ∀ i : Fin k, (x >>> 1).testBit i.val = x.testBit (i.val + 1) := by
          intro i; rw [Nat.testBit_shiftRight, add_comm]
        simp only [hsh, Fin.val_zero, Fin.val_succ]
        by_cases h0 : x.testBit 0 = true
        · have h0' : x &&& 1 = 1 := hx0.mpr h0
          simp only [h0, h0', ↓reduceIte]
          cases acc
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
            rw [← add_assoc, z2_add_self, zero_add]
        · have h0f : x.testBit 0 = false := Bool.eq_false_iff.mpr h0
          have h0' : ¬ x &&& 1 = 1 := fun h => h0 (hx0.mp h)
          simp only [h0f, h0', Bool.false_eq_true, ↓reduceIte, zero_add]

theorem parityNat_and_eq_dotProduct (d u v : ℕ) :
    (if parityNat d (u &&& v) false then (1 : ZMod 2) else 0) =
    dotProduct (natToVec d u) (natToVec d v) := by
  rw [parityNat_z2]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, dotProduct, natToVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_and, ite_z2_and]

theorem blockMask_testBit (B S : ℕ) (hB : B ≤ S) (hS : 0 < S) :
    ∀ k x, (blockMask B S k).testBit x = decide (x < (1 <<< k) * S ∧ x % S < B)
  | 0, x => by
      simp only [blockMask, Nat.shiftLeft_eq, Nat.pow_zero, one_mul]
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hx : x < S
      · rw [Nat.mod_eq_of_lt hx]
        cases hlt : decide (x < B) <;> simp at hlt ⊢ <;> omega
      · have hnot : ¬ x < B := by omega
        simp [hx, hnot]
  | k + 1, x => by
      simp only [blockMask, Nat.testBit_or, Nat.testBit_shiftLeft]
      rw [blockMask_testBit B S hB hS k x]
      set L := (1 <<< k) * S with hL_def
      have hL2 : (1 <<< (k + 1)) * S = L + L := by
        simp only [hL_def, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; ring
      by_cases hx1 : x < L
      · have hnot : ¬ L ≤ x := by omega
        have hx2 : x < (1 <<< (k + 1)) * S := by omega
        simp [hx1, hnot, hx2]
      · have hle : L ≤ x := by omega
        rw [blockMask_testBit B S hB hS k (x - L)]
        have hmod : (x - L) % S = x % S := by
          have hdvd : S ∣ L := ⟨1 <<< k, by rw [hL_def, mul_comm]⟩
          rcases hdvd with ⟨q, hq⟩
          have hsub : x = (x - L) + S * q := by omega
          conv_rhs => rw [hsub]
          rw [Nat.add_mul_mod_self_left]
        have hlt_iff : (x - L < L) ↔ (x < (1 <<< (k + 1)) * S) := by omega
        simp only [hx1, hle, hmod, ← hL_def, hlt_iff, false_and, decide_false, Bool.false_or, decide_true, Bool.true_and]

theorem bitTT_testBit {r1 r x : ℕ} (hr : r < r1) (hx : x < 2 ^ r1) :
    (bitTT r1 r).testBit x = x.testBit r := by
  unfold bitTT
  rw [Nat.testBit_shiftLeft]
  have hB : 1 <<< r ≤ 1 <<< (r + 1) := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hS : 0 < 1 <<< (r + 1) := by simp [Nat.shiftLeft_eq]
  rw [blockMask_testBit _ _ hB hS]
  have hL : (1 <<< (r1 - 1 - r)) * (1 <<< (r + 1)) = 2 ^ r1 := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_add]
    congr 1; omega
  rw [hL]
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have htb : x.testBit r = decide (2 ^ r ≤ x % 2 ^ (r + 1)) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := by ring
    have hdiv_mod : (x / 2 ^ r) % 2 = (x % (2 ^ r * 2)) / 2 ^ r := by
      have h1 := Nat.div_add_mod x (2 ^ r * 2)
      have h2 : x / 2 ^ r = (x / (2 ^ r * 2)) * 2 + (x % (2 ^ r * 2)) / 2 ^ r := by
        have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
        have h3 : x = 2 ^ r * (x / (2 ^ r * 2) * 2) + x % (2 ^ r * 2) := by
          have : (2 ^ r * 2) * (x / (2 ^ r * 2)) = 2 ^ r * (x / (2 ^ r * 2) * 2) := by ring
          omega
        conv_lhs => rw [h3]
        rw [Nat.mul_add_div hpos]
      rw [h2, mul_comm _ 2, Nat.mul_add_mod]
      have hlt2 : (x % (2 ^ r * 2)) / 2 ^ r < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)]
        rw [mul_comm]; exact Nat.mod_lt x (by positivity)
      exact Nat.mod_eq_of_lt hlt2
    rw [hpow, hdiv_mod]
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hlt2 : x % (2 ^ r * 2) < 2 ^ r * 2 := Nat.mod_lt x (by positivity)
    set m := x % (2 ^ r * 2)
    by_cases hge : 2 ^ r ≤ m
    · have hd1 : m / 2 ^ r = 1 := by
        have hlt_d : m / 2 ^ r < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm]; exact hlt2)
        have hge_d : 1 ≤ m / 2 ^ r := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hge)
        omega
      simp [hge, hd1]
    · have hd0 : m / 2 ^ r = 0 := Nat.div_eq_of_lt (by omega)
      simp [hge, hd0]
  rw [htb]
  by_cases hxr : 2 ^ r ≤ x
  · have hlt : x - 2 ^ r < 2 ^ r1 := by omega
    simp only [hxr, hlt, true_and, decide_true, Bool.true_and]
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    have hmod_lt : x % 2 ^ (r + 1) < 2 ^ (r + 1) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hsub_mod : (x - 2 ^ r) % 2 ^ (r + 1) =
        if 2 ^ r ≤ x % 2 ^ (r + 1) then x % 2 ^ (r + 1) - 2 ^ r else x % 2 ^ (r + 1) + 2 ^ r := by
      have h1 := Nat.div_add_mod x (2 ^ (r + 1))
      split_ifs with hge
      · have h2 : x - 2 ^ r = (x % 2 ^ (r + 1) - 2 ^ r) + 2 ^ (r + 1) * (x / 2 ^ (r + 1)) := by omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · have hq : 1 ≤ x / 2 ^ (r + 1) := by
          cases hqv : x / 2 ^ (r + 1) with
          | zero => rw [hqv, mul_zero, zero_add] at h1; omega
          | succ _ => omega
        have h2 : x - 2 ^ r = (x % 2 ^ (r + 1) + 2 ^ r) + 2 ^ (r + 1) * (x / 2 ^ (r + 1) - 1) := by
          have : 2 ^ (r + 1) * (x / 2 ^ (r + 1)) = 2 ^ (r + 1) * (x / 2 ^ (r + 1) - 1) + 2 ^ (r + 1) := by
            have := Nat.sub_add_cancel hq
            conv_lhs => rw [← this, Nat.mul_add, Nat.mul_one]
          omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub_mod]
    split_ifs with hge <;> simp <;> omega
  · have hlt : x < 2 ^ (r + 1) := by
      have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.mod_eq_of_lt hlt]
    simp [hxr]

theorem xorList_bitTTs_testBit {r1 H x : ℕ} (hx : x < 2 ^ r1) :
    (xorList ((List.range r1).map (bitTT r1)) H 0).testBit x =
    parityNat r1 (H &&& x) false := by
  have hz : (if (xorList ((List.range r1).map (bitTT r1)) H 0).testBit x then (1 : ZMod 2) else 0) =
      (if parityNat r1 (H &&& x) false then (1 : ZMod 2) else 0) := by
    rw [xorList_testBit_z2, parityNat_z2]
    simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hlen : ((List.range r1).map (bitTT r1)).length = r1 := by simp
    rw [← Equiv.sum_comp (finCongr hlen).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [finCongr_symm_apply, Fin.val_cast, List.getElem_map, List.getElem_range]
    rw [bitTT_testBit i.isLt hx, Nat.testBit_and, ite_z2_and]; rfl
  cases a : (xorList ((List.range r1).map (bitTT r1)) H 0).testBit x <;>
    cases b : parityNat r1 (H &&& x) false <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

theorem mkEdgeTT_testBit {d r1 : ℕ} {bP : List Nat} (hb : bP.length = r1)
    {i j x : ℕ} (hi : i < d) (hj : j < d) (hx : x < 2 ^ r1) :
    (((mkEdgeTT d bP ((List.range r1).map (bitTT r1))).getD i []).getD j 0).testBit x =
    matBit (xorList bP x 0) i j := by
  unfold mkEdgeTT
  let rowFn : ℕ → List Nat := fun i => (List.range d).map fun j =>
    (bP.zip ((List.range r1).map (bitTT r1))).foldl
      (fun acc (p : Nat × Nat) => if p.1.testBit ((i <<< 4) + j) then acc ^^^ p.2 else acc) 0
  change ((((List.range d).map rowFn).getD i []).getD j 0).testBit x = _
  have hrow_i : ((List.range d).map rowFn).getD i [] = rowFn i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]; simp
  rw [hrow_i]
  have hrow_len : (rowFn i).length = d := by simp [rowFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrow_len]; exact hj)]
  simp only [Option.getD_some, rowFn, List.getElem_map, List.getElem_range]
  have hfold : ∀ (pairs : List (Nat × Nat)) (idx acc : Nat),
      (if (pairs.foldl (fun a (p : Nat × Nat) => if p.1.testBit idx then a ^^^ p.2 else a) acc).testBit x
        then (1 : ZMod 2) else 0) =
      (if acc.testBit x then (1 : ZMod 2) else 0) +
      ∑ k : Fin pairs.length,
        (if (pairs[k.val]'k.isLt).1.testBit idx then (1 : ZMod 2) else 0) *
        (if (pairs[k.val]'k.isLt).2.testBit x then (1 : ZMod 2) else 0) := by
    intro pairs idx
    induction pairs with
    | nil => intro acc; simp only [List.foldl_nil, List.length_nil, Fin.sum_univ_zero, add_zero]; rfl
    | cons p ps ih =>
        intro acc
        change (if (ps.foldl (fun a (q : Nat × Nat) => if q.1.testBit idx then a ^^^ q.2 else a)
            (if p.1.testBit idx then acc ^^^ p.2 else acc)).testBit x
            then (1 : ZMod 2) else 0) = _
        rw [ih]
        have hsum_cons : (∑ k : Fin (p :: ps).length,
            (if ((p :: ps)[k.val]'k.isLt).1.testBit idx then (1 : ZMod 2) else 0) *
            (if ((p :: ps)[k.val]'k.isLt).2.testBit x then (1 : ZMod 2) else 0)) =
            (if p.1.testBit idx then (1 : ZMod 2) else 0) * (if p.2.testBit x then (1 : ZMod 2) else 0) +
            ∑ k : Fin ps.length,
              (if (ps[k.val]'k.isLt).1.testBit idx then (1 : ZMod 2) else 0) *
              (if (ps[k.val]'k.isLt).2.testBit x then (1 : ZMod 2) else 0) :=
          Fin.sum_univ_succ (n := ps.length) _
        rw [hsum_cons]
        cases hp : p.1.testBit idx
        · simp
        · simp only [↓reduceIte, one_mul, Nat.testBit_xor]
          rw [ite_z2_xor, add_assoc]
  have hz : (if ((bP.zip ((List.range r1).map (bitTT r1))).foldl
        (fun acc (p : Nat × Nat) => if p.1.testBit ((i <<< 4) + j) then acc ^^^ p.2 else acc) 0).testBit x
        then (1 : ZMod 2) else 0) =
      (if matBit (xorList bP x 0) i j then (1 : ZMod 2) else 0) := by
    rw [hfold, matBit, xorList_testBit_z2]
    simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hlen : (bP.zip ((List.range r1).map (bitTT r1))).length = bP.length := by simp [hb]
    rw [← Equiv.sum_comp (finCongr hlen).symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [finCongr_symm_apply, Fin.val_cast, List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [bitTT_testBit (hb ▸ k.isLt) hx, mul_comm]
  cases a : ((bP.zip ((List.range r1).map (bitTT r1))).foldl
      (fun acc (p : Nat × Nat) => if p.1.testBit ((i <<< 4) + j) then acc ^^^ p.2 else acc) 0).testBit x <;>
    cases b : matBit (xorList bP x 0) i j <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

theorem pf4TT_testBit {d r1 : ℕ} {bP : List Nat} (hb : bP.length = r1)
    {q x : ℕ} (hq : quadValid d q = true) (hx : x < 2 ^ r1) :
    (if (pf4TT (mkEdgeTT d bP ((List.range r1).map (bitTT r1))) q).testBit x then (1 : ZMod 2) else 0) =
    pfaff4 (natToAltMat d (xorList bP x 0))
      ⟨q &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1⟩
      ⟨(q >>> 4) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.2⟩
      ⟨(q >>> 8) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2⟩
      ⟨(q >>> 12) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.2⟩ := by
  simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with ⟨⟨⟨ha, hb'⟩, hc⟩, he⟩
  unfold pf4TT pfaff4
  simp only [Nat.testBit_xor, Nat.testBit_and, natToAltMat, Matrix.of_apply]
  rw [ite_z2_xor, ite_z2_xor, ite_z2_and, ite_z2_and, ite_z2_and]
  rw [mkEdgeTT_testBit hb ha hb' hx, mkEdgeTT_testBit hb hc he hx,
      mkEdgeTT_testBit hb ha hc hx, mkEdgeTT_testBit hb hb' he hx,
      mkEdgeTT_testBit hb ha he hx, mkEdgeTT_testBit hb hb' hc hx]

theorem pf6TT_testBit {d r1 : ℕ} {bP : List Nat} (hb : bP.length = r1)
    {q x : ℕ} (hq : hexValid d q = true) (hx : x < 2 ^ r1) :
    (if (pf6TT (mkEdgeTT d bP ((List.range r1).map (bitTT r1))) q).testBit x then (1 : ZMod 2) else 0) =
    pfaff6 (natToAltMat d (xorList bP x 0))
      ⟨q &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1.1.1⟩
      ⟨(q >>> 4) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1.1.2⟩
      ⟨(q >>> 8) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1.2⟩
      ⟨(q >>> 12) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.2⟩
      ⟨(q >>> 16) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2⟩
      ⟨(q >>> 20) &&& 15, by simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.2⟩ := by
  simp only [hexValid, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  unfold pf6TT pfaff6 pfaff4
  simp only [Nat.testBit_xor, Nat.testBit_and, natToAltMat, Matrix.of_apply]
  repeat rw [ite_z2_xor]
  repeat rw [ite_z2_and]
  repeat rw [ite_z2_xor]
  repeat rw [ite_z2_and]
  rw [mkEdgeTT_testBit hb h0 h1 hx, mkEdgeTT_testBit hb h0 h2 hx, mkEdgeTT_testBit hb h0 h3 hx,
      mkEdgeTT_testBit hb h0 h4 hx, mkEdgeTT_testBit hb h0 h5 hx,
      mkEdgeTT_testBit hb h1 h2 hx, mkEdgeTT_testBit hb h1 h3 hx, mkEdgeTT_testBit hb h1 h4 hx,
      mkEdgeTT_testBit hb h1 h5 hx, mkEdgeTT_testBit hb h2 h3 hx, mkEdgeTT_testBit hb h2 h4 hx,
      mkEdgeTT_testBit hb h2 h5 hx, mkEdgeTT_testBit hb h3 h4 hx, mkEdgeTT_testBit hb h3 h5 hx,
      mkEdgeTT_testBit hb h4 h5 hx]

theorem pf4Packed_z2 {d S q : ℕ} (hq : quadValid d q = true) :
    (if pf4Packed S q then (1 : ZMod 2) else 0) =
    pfaff4 (natToAltMat d S)
      ⟨q &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.1⟩
      ⟨(q >>> 4) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.1.2⟩
      ⟨(q >>> 8) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.1.2⟩
      ⟨(q >>> 12) &&& 15, by simp only [quadValid, Bool.and_eq_true, decide_eq_true_eq] at hq; exact hq.2⟩ := by
  unfold pf4Packed pfaff4
  simp only [natToAltMat, Matrix.of_apply]
  rw [ite_z2_xor, ite_z2_xor, ite_z2_and, ite_z2_and, ite_z2_and]

private theorem getD_eq_getElem_nat {xs : List Nat} {i : ℕ} (h : i < xs.length) :
    xs.getD i 0 = xs[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem spanList_spec (bs : List Nat) :
    ∀ (k : ℕ) (acc : List Nat), acc.length = 2 ^ k →
      (spanList bs acc).length = 2 ^ (k + bs.length) ∧
      ∀ (idx : ℕ), idx < 2 ^ (k + bs.length) →
        (spanList bs acc).getD idx 0 =
        acc.getD (idx % 2 ^ k) 0 ^^^ xorList bs (idx >>> k) 0 := by
  induction bs with
  | nil =>
      intro k acc hlen
      refine ⟨by simpa [spanList] using hlen, fun idx hidx => ?_⟩
      simp only [spanList, List.length_nil, add_zero] at hidx ⊢
      rw [Nat.mod_eq_of_lt hidx]; simp [xorList]
  | cons b bs ih =>
      intro k acc hlen
      let acc' := acc ++ acc.map (· ^^^ b)
      have hlen' : acc'.length = 2 ^ (k + 1) := by
        simp [acc', hlen, Nat.pow_succ]; omega
      have ⟨hL, hG⟩ := ih (k + 1) acc' hlen'
      have hexp : k + 1 + bs.length = k + (b :: bs).length := by simp; omega
      refine ⟨by simpa [spanList, hexp] using hL, fun idx hidx => ?_⟩
      have hidx' : idx < 2 ^ (k + 1 + bs.length) := by simpa [hexp] using hidx
      have hstep := hG idx hidx'
      simp only [spanList]
      rw [hstep]
      set r := idx % 2 ^ (k + 1)
      have hr : r < 2 ^ (k + 1) := Nat.mod_lt idx (Nat.two_pow_pos _)
      have hbit : (idx >>> k) &&& 1 = if r < 2 ^ k then 0 else 1 := by
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
        have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
        have h2 : idx / 2 ^ k = (idx / 2 ^ (k + 1)) * 2 + r / 2 ^ k := by
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have h3 : idx = 2 ^ k * (idx / 2 ^ (k + 1) * 2) + r := by
            have : 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) = 2 ^ k * (idx / 2 ^ (k + 1) * 2) := by
              rw [hpow]; ring
            omega
          conv_lhs => rw [h3]
          rw [Nat.mul_add_div hpos]
        rw [h2, mul_comm _ 2, Nat.mul_add_mod]
        split_ifs with hlt
        · rw [Nat.div_eq_of_lt hlt]
        · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have hlt2 : r / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hr)
          have hge1 : 1 ≤ r / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using (show 2 ^ k ≤ r by omega))
          have hdiv1 : r / 2 ^ k = 1 := by omega
          rw [hdiv1]
      have hsh1 : (idx >>> k) >>> 1 = idx >>> (k + 1) := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
      have hacc' : acc'.getD r 0 = acc.getD (idx % 2 ^ k) 0 ^^^ (if r < 2 ^ k then 0 else b) := by
        rw [getD_eq_getElem_nat (by rw [hlen']; exact hr)]
        by_cases hlt : r < 2 ^ k
        · have hmod : idx % 2 ^ k = r := by
            have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
            have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
            have h2 : idx = r + 2 ^ k * (2 * (idx / 2 ^ (k + 1))) := by
              have : 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) = 2 ^ k * (2 * (idx / 2 ^ (k + 1))) := by
                rw [hpow]; ring
              omega
            conv_lhs => rw [h2]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          simp only [acc', hlt, ↓reduceIte, Nat.xor_zero]
          rw [List.getElem_append_left (by rw [hlen]; exact hlt),
              getD_eq_getElem_nat (by rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos k))]
          congr 1; exact hmod.symm
        · have hge : 2 ^ k ≤ r := by omega
          have hmod : idx % 2 ^ k = r - 2 ^ k := by
            have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
            have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
            have h2 : idx = (r - 2 ^ k) + 2 ^ k * (2 * (idx / 2 ^ (k + 1)) + 1) := by
              have : 2 ^ k * (2 * (idx / 2 ^ (k + 1)) + 1) = 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) + 2 ^ k := by
                rw [hpow]; ring
              omega
            conv_lhs => rw [h2]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [hpow] at hr; omega)]
          simp only [acc', hlt, ↓reduceIte]
          rw [List.getElem_append_right (by rw [hlen]; exact hge), List.getElem_map,
              getD_eq_getElem_nat (by rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos k))]
          simp only [hlen]
          congr 2; exact hmod.symm
      rw [hacc']
      have hxor_cons : xorList (b :: bs) (idx >>> k) 0 =
          (if r < 2 ^ k then 0 else b) ^^^ xorList bs (idx >>> (k + 1)) 0 := by
        conv_lhs => unfold xorList
        by_cases hz : idx >>> k = 0
        · have hr0 : r < 2 ^ k := by
            by_contra hge
            have h1 : (idx >>> k) &&& 1 = 0 := by rw [hz]; rfl
            rw [hbit] at h1; simp [hge] at h1
          have hz1 : idx >>> (k + 1) = 0 := by rw [← hsh1, hz]; rfl
          have hx0 : xorList bs 0 0 = 0 := by cases bs <;> rfl
          simp only [hz, hr0, hz1, hx0, beq_self_eq_true, ↓reduceIte, Nat.zero_xor]
        · simp only [beq_iff_eq, hz, ↓reduceIte, hsh1, hbit]
          by_cases hlt : r < 2 ^ k
          · simp only [hlt, ↓reduceIte, Nat.zero_xor]
            have h01 : (0 : Nat) ≠ 1 := by omega
            simp [h01]
          · simp only [hlt, ↓reduceIte, Nat.zero_xor]
            exact xorList_acc bs (idx >>> (k + 1)) b
      rw [hxor_cons, Nat.xor_assoc]

theorem spanList_length (bs : List Nat) : (spanList bs [0]).length = 2 ^ bs.length := by
  have h := (spanList_spec bs 0 [0] rfl).1
  simpa using h

theorem spanList_getElem (bs : List Nat) (idx : ℕ) (hidx : idx < 2 ^ bs.length) :
    (spanList bs [0])[idx]'(by rw [spanList_length]; exact hidx) = xorList bs idx 0 := by
  have h := (spanList_spec bs 0 [0] rfl).2 idx (by simpa using hidx)
  rw [getD_eq_getElem_nat (by rw [spanList_length]; exact hidx)] at h
  simp only [Nat.pow_zero, Nat.mod_one, Nat.shiftRight_zero, List.getD_cons_zero, Nat.zero_xor] at h
  exact h

theorem spanTT_testBit (bs : List Nat) (x : ℕ) :
    (spanTT bs).testBit x = true ↔ ∃ idx < 2 ^ bs.length, x = xorList bs idx 0 := by
  unfold spanTT
  have hfold : ∀ (xs : List Nat) (acc : Nat),
      (xs.foldl (fun a v => a ||| (1 <<< v)) acc).testBit x = true ↔
      acc.testBit x = true ∨ x ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons v vs ih =>
        intro acc
        simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
        have h1 : (1 <<< v).testBit x = true ↔ x = v := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
        rw [h1]; tauto
  rw [hfold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_iff_getElem, spanList_length]
  constructor
  · rintro ⟨idx, hidx, rfl⟩
    exact ⟨idx, hidx, spanList_getElem bs idx hidx⟩
  · rintro ⟨idx, hidx, rfl⟩
    exact ⟨idx, hidx, spanList_getElem bs idx hidx⟩

theorem zipXor_length (u v : List Nat) (h : u.length = v.length) :
    (zipXor u v).length = u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp [zipXor] at h ⊢
  | cons x xs ih =>
      cases v with
      | nil => simp at h
      | cons y ys => simp [zipXor, ih ys (by simpa using h)]

theorem zipXor_getElem (u v : List Nat) (h : u.length = v.length) (q : ℕ) (hq : q < u.length) :
    (zipXor u v)[q]'(by rw [zipXor_length u v h]; exact hq) = u[q] ^^^ v[q]'(by omega) := by
  induction u generalizing v q with
  | nil => simp at hq
  | cons x xs ih =>
      cases v with
      | nil => simp at h
      | cons y ys =>
          cases q with
          | zero => simp [zipXor]
          | succ q' => simp [zipXor, ih ys (by simpa using h) q' (by simpa using hq)]

theorem spanVecs_spec (L : ℕ) (vs : List (List Nat)) (hvs : ∀ v ∈ vs, v.length = L) :
    ∀ (k : ℕ) (acc : List (List Nat)), acc.length = 2 ^ k → (∀ r ∈ acc, r.length = L) →
      (spanVecs vs acc).length = 2 ^ (k + vs.length) ∧
      (∀ r ∈ spanVecs vs acc, r.length = L) ∧
      ∀ (idx : ℕ), idx < 2 ^ (k + vs.length) → ∀ (q : ℕ), q < L →
        ((spanVecs vs acc).getD idx []).getD q 0 =
        ((acc.getD (idx % 2 ^ k) []).getD q 0) ^^^ xorList (vs.map (·.getD q 0)) (idx >>> k) 0 := by
  induction vs with
  | nil =>
      intro k acc hlen hrow
      refine ⟨by simpa [spanVecs] using hlen, by simpa [spanVecs] using hrow, fun idx hidx q hq => ?_⟩
      simp only [spanVecs, List.length_nil, add_zero] at hidx ⊢
      rw [Nat.mod_eq_of_lt hidx]; simp [xorList]
  | cons v vs ih =>
      intro k acc hlen hrow
      have hvL : v.length = L := hvs v (by simp)
      have hvs' : ∀ u ∈ vs, u.length = L := fun u hu => hvs u (by simp [hu])
      let acc' := acc ++ acc.map (zipXor v)
      have hlen' : acc'.length = 2 ^ (k + 1) := by simp [acc', hlen, Nat.pow_succ]; omega
      have hrow' : ∀ r ∈ acc', r.length = L := by
        intro r hr
        simp only [acc', List.mem_append, List.mem_map] at hr
        rcases hr with hr | ⟨u, hu, rfl⟩
        · exact hrow r hr
        · rw [zipXor_length v u (by rw [hvL, hrow u hu]), hvL]
      have ⟨hL, hR, hG⟩ := ih hvs' (k + 1) acc' hlen' hrow'
      have hexp : k + 1 + vs.length = k + (v :: vs).length := by simp; omega
      refine ⟨by simpa [spanVecs, hexp] using hL, by simpa [spanVecs] using hR, fun idx hidx q hq => ?_⟩
      have hidx' : idx < 2 ^ (k + 1 + vs.length) := by simpa [hexp] using hidx
      have hstep := hG idx hidx' q hq
      simp only [spanVecs]
      rw [hstep]
      set r := idx % 2 ^ (k + 1)
      have hr : r < 2 ^ (k + 1) := Nat.mod_lt idx (Nat.two_pow_pos _)
      have hbit : (idx >>> k) &&& 1 = if r < 2 ^ k then 0 else 1 := by
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
        have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
        have h2 : idx / 2 ^ k = (idx / 2 ^ (k + 1)) * 2 + r / 2 ^ k := by
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have h3 : idx = 2 ^ k * (idx / 2 ^ (k + 1) * 2) + r := by
            have : 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) = 2 ^ k * (idx / 2 ^ (k + 1) * 2) := by
              rw [hpow]; ring
            omega
          conv_lhs => rw [h3]
          rw [Nat.mul_add_div hpos]
        rw [h2, mul_comm _ 2, Nat.mul_add_mod]
        split_ifs with hlt
        · rw [Nat.div_eq_of_lt hlt]
        · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have hlt2 : r / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hr)
          have hge1 : 1 ≤ r / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using (show 2 ^ k ≤ r by omega))
          have hdiv1 : r / 2 ^ k = 1 := by omega
          rw [hdiv1]
      have hsh1 : (idx >>> k) >>> 1 = idx >>> (k + 1) := by
        simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
      have hacc' : (acc'.getD r []).getD q 0 =
          ((acc.getD (idx % 2 ^ k) []).getD q 0) ^^^ (if r < 2 ^ k then 0 else v.getD q 0) := by
        have hr_acc : r < acc'.length := by rw [hlen']; exact hr
        have hget : acc'.getD r [] = acc'[r]'hr_acc := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_acc]; rfl
        rw [hget]
        have hmod_lt : idx % 2 ^ k < acc.length := by rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos k)
        have hget_acc : acc.getD (idx % 2 ^ k) [] = acc[idx % 2 ^ k]'hmod_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod_lt]; rfl
        rw [hget_acc]
        by_cases hlt : r < 2 ^ k
        · have hmod : idx % 2 ^ k = r := by
            have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
            have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
            have h2 : idx = r + 2 ^ k * (2 * (idx / 2 ^ (k + 1))) := by
              have : 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) = 2 ^ k * (2 * (idx / 2 ^ (k + 1))) := by
                rw [hpow]; ring
              omega
            conv_lhs => rw [h2]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          simp only [acc', hlt, ↓reduceIte, Nat.xor_zero]
          rw [List.getElem_append_left (by rw [hlen]; exact hlt)]
          have heq_row : acc[r]'(by rw [hlen]; exact hlt) = acc[idx % 2 ^ k]'hmod_lt := by
            congr 1; exact hmod.symm
          rw [heq_row]
        · have hge : 2 ^ k ≤ r := by omega
          have hmod : idx % 2 ^ k = r - 2 ^ k := by
            have h1 := Nat.div_add_mod idx (2 ^ (k + 1))
            have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
            have h2 : idx = (r - 2 ^ k) + 2 ^ k * (2 * (idx / 2 ^ (k + 1)) + 1) := by
              have : 2 ^ k * (2 * (idx / 2 ^ (k + 1)) + 1) = 2 ^ (k + 1) * (idx / 2 ^ (k + 1)) + 2 ^ k := by
                rw [hpow]; ring
              omega
            conv_lhs => rw [h2]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [hpow] at hr; omega)]
          simp only [acc', hlt, ↓reduceIte]
          rw [List.getElem_append_right (by rw [hlen]; exact hge), List.getElem_map]
          simp only [hlen]
          set u := acc[r - 2 ^ k]'(by rw [hlen]; rw [Nat.pow_succ] at hr; omega)
          have hu_eq : acc[idx % 2 ^ k]'hmod_lt = u := by simp only [u]; congr 1
          rw [hu_eq]
          have huL : u.length = L := hrow u (List.getElem_mem _)
          have hzqL : (zipXor v u).length = L := by rw [zipXor_length v u (by omega), hvL]
          rw [getD_eq_getElem_nat (by omega),
              zipXor_getElem v u (by omega) q (by omega),
              getD_eq_getElem_nat (by omega),
              getD_eq_getElem_nat (by omega), Nat.xor_comm]
      rw [hacc']
      have hxor_cons : xorList ((v :: vs).map (·.getD q 0)) (idx >>> k) 0 =
          (if r < 2 ^ k then 0 else v.getD q 0) ^^^ xorList (vs.map (·.getD q 0)) (idx >>> (k + 1)) 0 := by
        simp only [List.map_cons]
        conv_lhs => unfold xorList
        by_cases hz : idx >>> k = 0
        · have hr0 : r < 2 ^ k := by
            by_contra hge
            have h1 : (idx >>> k) &&& 1 = 0 := by rw [hz]; rfl
            rw [hbit] at h1; simp [hge] at h1
          have hz1 : idx >>> (k + 1) = 0 := by rw [← hsh1, hz]; rfl
          have hx0 : xorList (vs.map (·.getD q 0)) 0 0 = 0 := by cases vs <;> rfl
          simp only [hz, hr0, hz1, hx0, beq_self_eq_true, ↓reduceIte, Nat.zero_xor]
        · simp only [beq_iff_eq, hz, ↓reduceIte, hsh1, hbit]
          by_cases hlt : r < 2 ^ k
          · simp only [hlt, ↓reduceIte, Nat.zero_xor]
            have h01 : (0 : Nat) ≠ 1 := by omega
            simp [h01]
          · simp only [hlt, ↓reduceIte, Nat.zero_xor]
            exact xorList_acc (vs.map (·.getD q 0)) (idx >>> (k + 1)) (v.getD q 0)
      rw [hxor_cons, Nat.xor_assoc]

theorem wedgePacked_testBit {d u v a b : ℕ} (hd : d ≤ 16)
    (hu : u < 2 ^ d) (hv : v < 2 ^ d) (ha : a < d) (hb : b < d) :
    matBit (wedgePacked d u v) a b =
    xor (u.testBit a && v.testBit b) (v.testBit a && u.testBit b) := by
  have hgo : ∀ (n acc : ℕ),
      (wedgePackedGo u v n acc).testBit ((a <<< 4) + b) =
      (acc.testBit ((a <<< 4) + b) ||
       (decide (a < n) && xor (u.testBit a && v.testBit b) (v.testBit a && u.testBit b))) := by
    intro n
    induction n with
    | zero => intro acc; simp [wedgePackedGo]
    | succ n ih =>
        intro acc
        unfold wedgePackedGo
        rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hrow_lt : ((if u.testBit n then v else 0) ^^^ (if v.testBit n then u else 0)) < 2 ^ 16 := by
          have h1 : (if u.testBit n then v else 0) < 2 ^ 16 := by
            split_ifs
            · exact lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hd)
            · positivity
          have h2 : (if v.testBit n then u else 0) < 2 ^ 16 := by
            split_ifs
            · exact lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) hd)
            · positivity
          exact Nat.xor_lt_two_pow h1 h2
        have hlane : ((n <<< 4) ≤ (a <<< 4) + b ∧
            ((if u.testBit n then v else 0) ^^^ (if v.testBit n then u else 0)).testBit
              ((a <<< 4) + b - (n <<< 4)) = true) ↔
            (a = n ∧ xor (u.testBit a && v.testBit b) (v.testBit a && u.testBit b) = true) := by
          simp only [Nat.shiftLeft_eq]
          constructor
          · rintro ⟨hle, htb⟩
            have hlt16 : a * 2 ^ 4 + b - n * 2 ^ 4 < 16 := by
              by_contra hge
              have hfalse := Nat.testBit_lt_two_pow
                (lt_of_lt_of_le hrow_lt (Nat.pow_le_pow_right (by omega) (show 16 ≤ a * 2 ^ 4 + b - n * 2 ^ 4 by omega)))
              rw [hfalse] at htb; contradiction
            have han : a = n := by omega
            subst han
            have hsub : a * 2 ^ 4 + b - a * 2 ^ 4 = b := by omega
            rw [hsub, Nat.testBit_xor] at htb
            refine ⟨rfl, ?_⟩
            cases hu' : u.testBit a <;> cases hv' : v.testBit a <;>
              cases hub : u.testBit b <;> cases hvb : v.testBit b <;>
              simp [hu', hv', hub, hvb] at htb ⊢
          · rintro ⟨rfl, hx⟩
            refine ⟨by omega, ?_⟩
            have hsub : a * 2 ^ 4 + b - a * 2 ^ 4 = b := by omega
            rw [hsub, Nat.testBit_xor]
            cases hu' : u.testBit a <;> cases hv' : v.testBit a <;>
              cases hub : u.testBit b <;> cases hvb : v.testBit b <;>
              simp [hu', hv', hub, hvb] at hx ⊢
        by_cases han : a = n
        · subst han
          have h1 : decide (a < a) = false := by simp
          have h2 : decide (a < a + 1) = true := by simp
          rw [h1, h2]
          cases hacc : acc.testBit ((a <<< 4) + b)
          · simp only [Bool.false_or, Bool.false_and, Bool.or_false, Bool.true_and]
            cases hx : xor (u.testBit a && v.testBit b) (v.testBit a && u.testBit b)
            · by_contra htrue
              have ht : (decide ((a <<< 4) ≤ (a <<< 4) + b) &&
                  ((if u.testBit a then v else 0) ^^^ (if v.testBit a then u else 0)).testBit
                    ((a <<< 4) + b - (a <<< 4))) = true := by simpa using htrue
              rw [Bool.and_eq_true, decide_eq_true_eq] at ht
              have := hlane.mp ht
              rw [hx] at this; exact Bool.false_ne_true this.2
            · have ht := hlane.mpr ⟨rfl, hx⟩
              rw [Bool.and_eq_true, decide_eq_true_eq]; exact ht
          · simp
        · have hterm : (decide ((n <<< 4) ≤ (a <<< 4) + b) &&
              ((if u.testBit n then v else 0) ^^^ (if v.testBit n then u else 0)).testBit
                ((a <<< 4) + b - (n <<< 4))) = false := by
            by_contra htrue
            have ht := Bool.eq_true_of_not_eq_false htrue
            rw [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact han (hlane.mp ht).1
          rw [hterm, Bool.or_false]
          have hlt_iff : decide (a < n) = decide (a < n + 1) := by
            cases h1 : decide (a < n) <;> cases h2 : decide (a < n + 1) <;>
              simp at h1 h2 <;> first | rfl | omega
          rw [hlt_iff]
  unfold matBit wedgePacked
  rw [hgo d 0]
  simp [ha]

theorem natToAltMat_wedgePacked {d u v : ℕ} (hd : d ≤ 16) (hu : u < 2 ^ d) (hv : v < 2 ^ d) :
    natToAltMat d (wedgePacked d u v) = wedgeMat (natToVec d u) (natToVec d v) := by
  ext a b
  simp only [natToAltMat, wedgeMat, natToVec, Matrix.of_apply]
  rw [wedgePacked_testBit hd hu hv a.isLt b.isLt, ite_z2_xor, ite_z2_and, ite_z2_and]
  ring

theorem deg2QLMat_testBit {d S w a b : ℕ} (hd : d ≤ 16) (ha : a < d) (hb : b < d) :
    matBit (deg2QLMat d ((1 <<< d) - 1) S w) a b =
    (matBit S a b && xor (w.testBit a) (w.testBit b)) := by
  set maskD := (1 <<< d) - 1
  have hmask_b : maskD.testBit b = true := by
    simp [maskD, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hb]
  have hgo : ∀ (n acc : ℕ),
      (deg2QLMatGo maskD S w n acc).testBit ((a <<< 4) + b) =
      (acc.testBit ((a <<< 4) + b) ||
       (decide (a < n) && (matBit S a b && xor (w.testBit a) (w.testBit b)))) := by
    intro n
    induction n with
    | zero => intro acc; simp [deg2QLMatGo]
    | succ n ih =>
        intro acc
        unfold deg2QLMatGo
        rw [ih, Nat.testBit_or, Nat.testBit_shiftLeft]
        set row := ((S >>> (n <<< 4)) &&& maskD) &&& (if w.testBit n then maskD ^^^ w else w)
        have hrow_lt : row < 2 ^ 16 := by
          have hm : maskD < 2 ^ 16 := by
            simp only [maskD, Nat.shiftLeft_eq, Nat.one_mul]
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hd
            have := Nat.two_pow_pos d; omega
          have h1 : (S >>> (n <<< 4)) &&& maskD < 2 ^ 16 :=
            lt_of_le_of_lt Nat.and_le_right hm
          exact lt_of_le_of_lt Nat.and_le_left h1
        have hlane : ((n <<< 4) ≤ (a <<< 4) + b ∧ row.testBit ((a <<< 4) + b - (n <<< 4)) = true) ↔
            (a = n ∧ (matBit S a b && xor (w.testBit a) (w.testBit b)) = true) := by
          simp only [Nat.shiftLeft_eq]
          constructor
          · rintro ⟨hle, htb⟩
            have hlt16 : a * 2 ^ 4 + b - n * 2 ^ 4 < 16 := by
              by_contra hge
              have hfalse := Nat.testBit_lt_two_pow
                (lt_of_lt_of_le hrow_lt (Nat.pow_le_pow_right (by omega) (show 16 ≤ a * 2 ^ 4 + b - n * 2 ^ 4 by omega)))
              rw [hfalse] at htb; contradiction
            have han : a = n := by omega
            subst han
            have hsub : a * 2 ^ 4 + b - a * 2 ^ 4 = b := by omega
            rw [hsub] at htb
            simp only [row, Nat.testBit_and, Nat.testBit_shiftRight, hmask_b, Bool.and_true] at htb
            refine ⟨rfl, ?_⟩
            unfold matBit
            cases hw : w.testBit a <;> cases hwb : w.testBit b <;>
              cases hs : S.testBit ((a <<< 4) + b) <;>
              simp [hw, hwb, hs, Nat.testBit_xor, hmask_b] at htb ⊢
          · rintro ⟨rfl, hx⟩
            refine ⟨by omega, ?_⟩
            have hsub : a * 2 ^ 4 + b - a * 2 ^ 4 = b := by omega
            rw [hsub]
            simp only [row, Nat.testBit_and, Nat.testBit_shiftRight, hmask_b, Bool.and_true]
            unfold matBit at hx
            cases hw : w.testBit a <;> cases hwb : w.testBit b <;>
              cases hs : S.testBit ((a <<< 4) + b) <;>
              simp [hw, hwb, hs, Nat.testBit_xor, hmask_b] at hx ⊢
        by_cases han : a = n
        · subst han
          have h1 : decide (a < a) = false := by simp
          have h2 : decide (a < a + 1) = true := by simp
          rw [h1, h2]
          cases hacc : acc.testBit ((a <<< 4) + b)
          · simp only [Bool.false_or, Bool.false_and, Bool.or_false, Bool.true_and]
            cases hx : (matBit S a b && xor (w.testBit a) (w.testBit b))
            · by_contra htrue
              have ht : (decide ((a <<< 4) ≤ (a <<< 4) + b) &&
                  row.testBit ((a <<< 4) + b - (a <<< 4))) = true := by simpa using htrue
              rw [Bool.and_eq_true, decide_eq_true_eq] at ht
              have := hlane.mp ht
              rw [hx] at this; exact Bool.false_ne_true this.2
            · have ht := hlane.mpr ⟨rfl, hx⟩
              rw [Bool.and_eq_true, decide_eq_true_eq]; exact ht
          · simp
        · have hterm : (decide ((n <<< 4) ≤ (a <<< 4) + b) &&
              row.testBit ((a <<< 4) + b - (n <<< 4))) = false := by
            by_contra htrue
            have ht := Bool.eq_true_of_not_eq_false htrue
            rw [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact han (hlane.mp ht).1
          rw [hterm, Bool.or_false]
          have hlt_iff : decide (a < n) = decide (a < n + 1) := by
            cases h1 : decide (a < n) <;> cases h2 : decide (a < n + 1) <;>
              simp at h1 h2 <;> first | rfl | omega
          rw [hlt_iff]
  unfold deg2QLMat
  change (deg2QLMatGo maskD S w d 0).testBit ((a <<< 4) + b) = _
  rw [hgo d 0]; simp [ha]

theorem row3QL_testBit {d S w a b c : ℕ} (hc : c < d) :
    (row3QL ((1 <<< d) - 1) S w a b).testBit c =
    xor (xor (matBit S a b && w.testBit c) (matBit S a c && w.testBit b))
        (matBit S b c && w.testBit a) := by
  have hm : ((1 <<< d) - 1).testBit c = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hc]
  unfold row3QL matBit
  simp only [Nat.testBit_xor]
  congr 1
  · congr 1
    · cases S.testBit ((a <<< 4) + b) <;> simp
    · cases w.testBit b <;> simp [Nat.testBit_and, Nat.testBit_shiftRight, hm]
  · cases w.testBit a <;> simp [Nat.testBit_and, Nat.testBit_shiftRight, hm]

theorem row3QQ_testBit {d S1 S2 a b c : ℕ} (hb : b < d) (hc : c < d) :
    (row3QQ ((1 <<< d) - 1) S1 S2 a b).testBit c =
    xor (xor (xor (matBit S1 a b && matBit S2 a c) (matBit S1 a c && matBit S2 a b))
             (xor (matBit S1 a b && matBit S2 b c) (matBit S1 b c && matBit S2 a b)))
        (xor (matBit S1 a c && matBit S2 b c) (matBit S1 b c && matBit S2 a c)) := by
  have hmb : ((1 <<< d) - 1).testBit b = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hb]
  have hmc : ((1 <<< d) - 1).testBit c = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hc]
  unfold row3QQ matBit
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, hmb, hmc, Bool.and_true]
  cases S1.testBit ((a <<< 4) + b) <;> cases S2.testBit ((a <<< 4) + b) <;>
    simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_testBit, Nat.testBit_xor, Nat.testBit_and,
      Nat.testBit_shiftRight, hmc, Bool.and_true] <;>
    cases S1.testBit ((a <<< 4) + c) <;> cases S2.testBit ((a <<< 4) + c) <;>
    cases S1.testBit ((b <<< 4) + c) <;> cases S2.testBit ((b <<< 4) + c) <;> rfl

theorem row4QQ_testBit {d S1 S2 a b c e : ℕ} (hb : b < d) (hc : c < d) (he : e < d) :
    (row4QQ ((1 <<< d) - 1) S1 S2 a b c).testBit e = deg4Packed S1 S2 a b c e := by
  have hmb : ((1 <<< d) - 1).testBit b = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hb]
  have hmc : ((1 <<< d) - 1).testBit c = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hc]
  have hme : ((1 <<< d) - 1).testBit e = true := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, he]
  unfold row4QQ deg4Packed matBit
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, hmb, hmc, Bool.and_true]
  cases S1.testBit ((a <<< 4) + b) <;> cases S2.testBit ((a <<< 4) + b) <;>
    cases S1.testBit ((a <<< 4) + c) <;> cases S2.testBit ((a <<< 4) + c) <;>
    cases S1.testBit ((b <<< 4) + c) <;> cases S2.testBit ((b <<< 4) + c) <;>
    simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_testBit, Nat.testBit_and,
      Nat.testBit_shiftRight, hme, Bool.and_true] <;>
    cases S1.testBit ((c <<< 4) + e) <;> cases S2.testBit ((c <<< 4) + e) <;>
    cases S1.testBit ((b <<< 4) + e) <;> cases S2.testBit ((b <<< 4) + e) <;>
    cases S1.testBit ((a <<< 4) + e) <;> cases S2.testBit ((a <<< 4) + e) <;> rfl

theorem deg4Packed_z2 {d S1 S2 : ℕ} {a b c e : Fin d}
    (hab : a.val < b.val) (hbc : b.val < c.val) (hce : c.val < e.val) :
    (if deg4Packed S1 S2 a.val b.val c.val e.val then (1 : ZMod 2) else 0) =
    anfCoeffAt ({a, b, c, e} : Finset (Fin d))
      (quadFunOfAlt (natToAltMat d S1) * quadFunOfAlt (natToAltMat d S2)) := by
  rw [anfCoeffAt_quad_mul_quad_deg4 hab hbc hce]
  unfold deg4Packed natToAltMat
  simp only [Matrix.of_apply]
  repeat rw [ite_z2_xor]
  repeat rw [ite_z2_and]
  ring

theorem d3RowPacked_dotProduct {d S tri : ℕ} (htri : tripleOrdered d tri = true) (w : Fin d → ZMod 2) :
    dotProduct (natToVec d (d3RowPacked S tri)) w =
    anfCoeffAt
      ({⟨tri &&& 15, by simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
        ⟨(tri >>> 4) &&& 15, by simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩,
        ⟨(tri >>> 8) &&& 15, by simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri; omega⟩} : Finset (Fin d))
      (quadFunOfAlt (natToAltMat d S) * linForm w) := by
  simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri
  rcases htri with ⟨⟨hab, hbc⟩, hcd⟩
  set a : Fin d := ⟨tri &&& 15, by omega⟩
  set b : Fin d := ⟨(tri >>> 4) &&& 15, by omega⟩
  set c : Fin d := ⟨(tri >>> 8) &&& 15, by omega⟩
  rw [anfCoeffAt_quad_mul_lin_deg3 (natToAltMat d S) w (show a.val < b.val from hab) (show b.val < c.val from hbc)]
  unfold d3RowPacked
  rw [natToVec_xor, natToVec_xor, add_dotProduct, add_dotProduct]
  have hterm : ∀ (p : Bool) (idx : Fin d),
      dotProduct (natToVec d (if p then 1 <<< idx.val else 0)) w =
      (if p then (1 : ZMod 2) else 0) * w idx := by
    intro p idx
    cases p
    · simp [natToVec_zero]
    · simp only [↓reduceIte, one_mul, dotProduct, natToVec, Nat.shiftLeft_eq,
        Nat.testBit_two_pow]
      rw [Finset.sum_eq_single idx]
      · simp
      · intro k _ hki
        have hne : idx.val ≠ k.val := fun h => hki (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ idx) h
  rw [hterm _ c, hterm _ b, hterm _ a]
  simp [natToAltMat, a, b, c]

theorem allPairsBound_sound {d : ℕ} {f : Nat → Nat → Bool}
    (h : allPairsBound d f = true) {a b : ℕ} (hab : a < b) (hbd : b < d) :
    f a b = true := by
  have hB : ∀ (a k : ℕ), allPairsGoB a f k = true → ∀ j < k, f a (a + 1 + j) = true := by
    intro a k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
        intro hk j hj
        simp only [allPairsGoB, Bool.and_eq_true] at hk
        by_cases hjk : j = k
        · subst hjk; exact hk.1
        · exact ih hk.2 j (by omega)
  have hA : ∀ (n : ℕ), allPairsGoA d f n = true → ∀ a < n, allPairsGoB a f (d - (a + 1)) = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
        intro hn a ha
        simp only [allPairsGoA, Bool.and_eq_true] at hn
        by_cases han : a = n
        · subst han; exact hn.1
        · exact ih hn.2 a (by omega)
  have h1 := hA d h a (by omega)
  have h2 := hB a (d - (a + 1)) h1 (b - (a + 1)) (by omega)
  have heq : a + 1 + (b - (a + 1)) = b := by omega
  rwa [heq] at h2

theorem allTriplesBound_sound {d : ℕ} {f : Nat → Nat → Nat → Bool}
    (h : allTriplesBound d f = true) {a b c : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    f a b c = true := by
  have hC : ∀ (a b k : ℕ), allTriplesGoC a b f k = true → ∀ j < k, f a b (b + 1 + j) = true := by
    intro a b k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
        intro hk j hj
        simp only [allTriplesGoC, Bool.and_eq_true] at hk
        by_cases hjk : j = k
        · subst hjk; exact hk.1
        · exact ih hk.2 j (by omega)
  have hB : ∀ (a k : ℕ), allTriplesGoB d a f k = true →
      ∀ j < k, allTriplesGoC a (a + 1 + j) f (d - (a + 1 + j + 1)) = true := by
    intro a k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
        intro hk j hj
        simp only [allTriplesGoB, Bool.and_eq_true] at hk
        by_cases hjk : j = k
        · subst hjk; exact hk.1
        · exact ih hk.2 j (by omega)
  have hA : ∀ (n : ℕ), allTriplesGoA d f n = true → ∀ a < n, allTriplesGoB d a f (d - (a + 1)) = true := by
    intro n
    induction n with
    | zero => intro _ a ha; omega
    | succ n ih =>
        intro hn a ha
        simp only [allTriplesGoA, Bool.and_eq_true] at hn
        by_cases han : a = n
        · subst han; exact hn.1
        · exact ih hn.2 a (by omega)
  have h1 := hA d h a (by omega)
  have h2 := hB a (d - (a + 1)) h1 (b - (a + 1)) (by omega)
  have hb_eq : a + 1 + (b - (a + 1)) = b := by omega
  rw [hb_eq] at h2
  have h3 := hC a b (d - (b + 1)) h2 (c - (b + 1)) (by omega)
  have hc_eq : b + 1 + (c - (b + 1)) = c := by omega
  rwa [hc_eq] at h3

theorem NatBST.mem_insert_imp {x y : ℕ} {t : NatBST} (h : (t.insert x).mem y = true) :
    y = x ∨ t.mem y = true := by
  induction t with
  | empty =>
      simp only [NatBST.insert, NatBST.mem] at h
      split_ifs at h with heq
      exact Or.inl (beq_iff_eq.mp heq)
  | node v l r ihl ihr =>
      simp only [NatBST.insert] at h
      split_ifs at h with hxv hlt
      · exact Or.inr h
      · simp only [NatBST.mem] at h ⊢
        split_ifs at h with hyv hylt
        · exact Or.inr (by simp [hyv])
        · rcases ihl h with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (by simp [hyv, hylt, hm])
        · exact Or.inr (by simp [hyv, hylt, h])
      · simp only [NatBST.mem] at h ⊢
        split_ifs at h with hyv hylt
        · exact Or.inr (by simp [hyv])
        · exact Or.inr (by simp [hyv, hylt, h])
        · rcases ihr h with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (by simp [hyv, hylt, hm])

theorem NatBST.mem_ofList {xs : List Nat} {y : ℕ} (h : (NatBST.ofList xs).mem y = true) :
    y ∈ xs := by
  have hfold : ∀ (xs : List Nat) (t : NatBST),
      (xs.foldl (fun a x => a.insert x) t).mem y = true → y ∈ xs ∨ t.mem y = true := by
    intro xs
    induction xs with
    | nil => intro t ht; exact Or.inr ht
    | cons x xs ih =>
        intro t ht
        rcases ih (t.insert x) ht with hmem | hins
        · exact Or.inl (by simp [hmem])
        · rcases NatBST.mem_insert_imp hins with rfl | ht'
          · exact Or.inl (by simp)
          · exact Or.inr ht'
  rcases hfold xs .empty h with hm | hempty
  · exact hm
  · simp [NatBST.mem] at hempty

theorem msbNat_spec : ∀ (k x : ℕ), 0 < x → x < 2 ^ k →
    msbNat k x < k ∧ x.testBit (msbNat k x) = true ∧ ∀ j > msbNat k x, x.testBit j = false
  | 0, x, h0, hlt => by simp at hlt; omega
  | k + 1, x, h0, hlt => by
      unfold msbNat
      by_cases hbk : x.testBit k = true
      · refine ⟨by simp [hbk], by simp [hbk], fun j hj => ?_⟩
        simp only [hbk, ↓reduceIte] at hj
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hj))
      · have hbf : x.testBit k = false := Bool.eq_false_iff.mpr hbk
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hx_lt : x < 2 ^ k := by
          by_contra hge
          have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
          have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
          have hlt_d : x / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hlt)
          have hge_d : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using (show 2 ^ k ≤ x by omega))
          have h1 : x / 2 ^ k = 1 := by omega
          have htb : x.testBit k = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, h1]; decide
          rw [htb] at hbf; contradiction
        obtain ⟨hm1, hm2, hm3⟩ := msbNat_spec k x h0 hx_lt
        exact ⟨Nat.lt_succ_of_lt hm1, hm2, hm3⟩

theorem msbNat_lt_xor_false {k x y : ℕ} (h0 : 0 < x) (hx : x < 2 ^ k)
    (hlt : y < (x ^^^ y)) : y.testBit (msbNat k x) = false := by
  obtain ⟨_, hxp, hxhi⟩ := msbNat_spec k x h0 hx
  set p := msbNat k x
  by_contra hy_ne
  have hyp : y.testBit p = true := by cases h : y.testBit p <;> simp [h] at hy_ne ⊢
  have hdiv : (x ^^^ y) / 2 ^ (p + 1) = y / 2 ^ (p + 1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor,
        hxhi (j + (p + 1)) (by omega), Bool.false_xor]
  have hmod1 : (x ^^^ y) % 2 ^ (p + 1) < 2 ^ p := by
    set m := (x ^^^ y) % 2 ^ (p + 1)
    have htb : m.testBit p = false := by
      rw [Nat.testBit_mod_two_pow, show decide (p < p + 1) = true by simp, Bool.true_and,
          Nat.testBit_xor, hxp, hyp]; rfl
    have hlt2 : m < 2 ^ (p + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
    have hpow : 2 ^ (p + 1) = 2 ^ p * 2 := by ring
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
    have hlt_d : m / 2 ^ p < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hlt2)
    have hdiv0 : m / 2 ^ p = 0 := by
      cases hq : m / 2 ^ p with
      | zero => rfl
      | succ q' =>
          have : q' = 0 := by omega
          subst this; simp [hq] at htb
    have hdm := Nat.div_add_mod m (2 ^ p)
    have hml := Nat.mod_lt m hpos
    rw [hdiv0, mul_zero, zero_add] at hdm
    omega
  have hmod2 : 2 ^ p ≤ y % 2 ^ (p + 1) := by
    set m := y % 2 ^ (p + 1)
    have htb : m.testBit p = true := by
      rw [Nat.testBit_mod_two_pow, show decide (p < p + 1) = true by simp, Bool.true_and, hyp]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at htb
    have hge1 : 1 ≤ m / 2 ^ p := by
      cases hq : m / 2 ^ p with
      | zero => simp [hq] at htb
      | succ _ => omega
    have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
    have hle := (Nat.le_div_iff_mul_le hpos).mp hge1
    simpa using hle
  have h1 := Nat.div_add_mod (x ^^^ y) (2 ^ (p + 1))
  have h2 := Nat.div_add_mod y (2 ^ (p + 1))
  rw [hdiv] at h1
  omega

/-- Soundness of `checkRrefDual` bridging directly to `mem_submodule_of_rref_dual`. -/
theorem checkRrefDual_sound {nbits : ℕ} {basis pivs dual frees fcombs : List Nat}
    (hchk : checkRrefDual nbits basis pivs dual frees fcombs = true)
    {v : Fin nbits → ZMod 2}
    (hAnn : ∀ E ∈ dual, dotProduct (natToVec nbits E) v = 0) :
    v ∈ Submodule.span (ZMod 2) (Set.range fun i : Fin basis.length => natToVec nbits (basis[i.val]'i.isLt)) := by
  have hmask : ∀ (ps : List Nat) (acc res : Nat),
      buildDisjointMask nbits ps acc = some res →
      (∀ k, res.testBit k = (acc.testBit k || decide (k ∈ ps))) ∧
      (∀ p ∈ ps, p < nbits) ∧ ps.Nodup := by
    intro ps
    induction ps with
    | nil =>
        intro acc res h
        simp only [buildDisjointMask, Option.some.injEq] at h
        subst h; exact ⟨fun k => by simp, fun p hp => by simp at hp, List.nodup_nil⟩
    | cons p ps ih =>
        intro acc res h
        unfold buildDisjointMask at h
        by_cases hbad : (decide (p ≥ nbits) || acc.testBit p) = true
        · simp [hbad] at h
        · have hbad' : (decide (p ≥ nbits) || acc.testBit p) = false := Bool.eq_false_iff.mpr hbad
          simp only [hbad', Bool.false_eq_true, ↓reduceIte] at h
          have hlt_and : ¬ p ≥ nbits ∧ acc.testBit p = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad'; exact hbad'
          obtain ⟨hres, hlt, hnd⟩ := ih _ _ h
          have hp_lt : p < nbits := by omega
          have hp_not_ps : p ∉ ps := by
            intro hmem
            have hfail : ∀ (qs : List Nat) (a : Nat), p ∈ qs → a.testBit p = true →
                buildDisjointMask nbits qs a = none := by
              intro qs
              induction qs with
              | nil => intro _ hp'; simp at hp'
              | cons q qs ihq =>
                  intro a hp' ha'
                  unfold buildDisjointMask
                  rcases List.mem_cons.mp hp' with rfl | htail
                  · simp [ha']
                  · split_ifs
                    · rfl
                    · exact ihq _ htail (by simp [Nat.testBit_or, ha'])
            have := hfail ps (acc ||| (1 <<< p)) hmem (by simp [Nat.testBit_or, Nat.shiftLeft_eq])
            rw [this] at h; simp at h
          refine ⟨fun k => ?_, fun q hq => ?_, List.nodup_cons.mpr ⟨hp_not_ps, hnd⟩⟩
          · rw [hres k, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
            by_cases hpk : p = k
            · subst hpk; simp
            · have hkp : k ≠ p := Ne.symm hpk
              simp [hpk, hkp]
          · rcases List.mem_cons.mp hq with rfl | hq'
            · exact hp_lt
            · exact hlt q hq'
  unfold checkRrefDual at hchk
  by_cases hlen_bad : (pivs.length != dual.length || frees.length != fcombs.length) = true
  · simp [hlen_bad] at hchk
  · have hlen_f : (pivs.length != dual.length || frees.length != fcombs.length) = false :=
      Bool.eq_false_iff.mpr hlen_bad
    simp only [hlen_f, Bool.false_eq_true, ↓reduceIte] at hchk
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hlen_f
    rcases hlen_f with ⟨hlenP, hlenF⟩
    match hmP : buildDisjointMask nbits pivs 0, hmF : buildDisjointMask nbits frees 0 with
    | none, _ => rw [hmP] at hchk; simp at hchk
    | some _, none => rw [hmP, hmF] at hchk; simp at hchk
    | some pivMask, some freeMask =>
        rw [hmP, hmF] at hchk
        dsimp only at hchk
        by_cases hpart_bad : ((pivMask ||| freeMask) != (1 <<< nbits) - 1 || (pivMask &&& freeMask) != 0) = true
        · simp [hpart_bad] at hchk
        · have hpart_f : ((pivMask ||| freeMask) != (1 <<< nbits) - 1 || (pivMask &&& freeMask) != 0) = false :=
            Bool.eq_false_iff.mpr hpart_bad
          simp only [hpart_f, Bool.false_eq_true, ↓reduceIte] at hchk
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hpart_f
          rcases hpart_f with ⟨hor_eq, hand_eq⟩
          simp only [Bool.and_eq_true, List.all_eq_true] at hchk
          rcases hchk with ⟨hokDual, hokFree⟩
          obtain ⟨hpMask, _, hpNd⟩ := hmask pivs 0 pivMask hmP
          obtain ⟨hfMask, _, _⟩ := hmask frees 0 freeMask hmF
          let isPiv : Fin nbits → Bool := fun i => pivMask.testBit i.val
          have hisPiv_mem : ∀ i : Fin nbits, isPiv i = true ↔ i.val ∈ pivs := fun i => by
            simp [isPiv, hpMask i.val]
          have hisFree_mem : ∀ i : Fin nbits, isPiv i = false ↔ i.val ∈ frees := fun i => by
            have h1 := congrArg (fun n => n.testBit i.val) hor_eq
            have h2 := congrArg (fun n => n.testBit i.val) hand_eq
            simp only [Nat.testBit_or, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow_sub_one, i.isLt, decide_true, Nat.zero_testBit,
              hfMask i.val, Nat.zero_testBit, Bool.false_or] at h1 h2
            change (pivMask.testBit i.val = false) ↔ _
            cases hpm : pivMask.testBit i.val <;> simp [hpm] at h1 h2 ⊢
            · exact h1
            · exact h2
          let pd := pivs.zip dual
          let dualOfPivNat : Fin nbits → Nat := fun p =>
            match pd.find? (fun x => x.1 == p.val) with
            | some x => x.2
            | none => 0
          have hpd_len : pd.length = pivs.length := by simp [pd, hlenP]
          have hfind_mem : ∀ p : Fin nbits, isPiv p = true →
              (p.val, dualOfPivNat p) ∈ pd := by
            intro p hp
            have hmem : p.val ∈ pivs := (hisPiv_mem p).mp hp
            obtain ⟨idx, hidx, hpi⟩ := List.mem_iff_getElem.mp hmem
            have hex : ∃ x ∈ pd, (x.1 == p.val) = true :=
              ⟨(pivs[idx], dual[idx]'(by omega)),
                List.mem_iff_getElem.mpr ⟨idx, by rw [hpd_len]; exact hidx, by simp [pd]⟩,
                by simp [hpi]⟩
            match hfn : pd.find? (fun x => x.1 == p.val) with
            | none =>
                rcases hex with ⟨x, hx, hxb⟩
                exact absurd (List.find?_eq_none.mp hfn x hx) (by simp [hxb])
            | some x =>
                have hxm : x ∈ pd := List.mem_of_find?_eq_some hfn
                have hxp' := List.find?_some hfn
                have hxp : x.1 = p.val := beq_iff_eq.mp hxp'
                have hpair : x = (p.val, dualOfPivNat p) := by
                  cases x with | mk a b => simp only [dualOfPivNat, hfn]; simp at hxp; subst hxp; rfl
                rwa [← hpair]
          have hpd_uniq : ∀ (p q E : ℕ), (p, E) ∈ pd → p = q → (q, E) ∈ pd ∧
              ∀ E', (p, E') ∈ pd → E' = E := by
            intro p q E hpe hpq
            subst hpq
            refine ⟨hpe, fun E' hpe' => ?_⟩
            obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp hpe
            obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp hpe'
            have hi' : i < pivs.length := hpd_len ▸ hi
            have hj' : j < pivs.length := hpd_len ▸ hj
            simp only [pd, List.getElem_zip, Prod.mk.injEq] at hei hej
            have hij : i = j := (List.Nodup.getElem_inj_iff hpNd (i := i) (j := j) (hi := hi') (hj := hj')).mp
              (hei.1.trans hej.1.symm)
            subst hij
            exact hej.2.symm.trans hei.2
          refine mem_submodule_of_rref_dual _ isPiv (fun p => natToVec nbits (dualOfPivNat p))
            ?_ ?_ ?_ ?_
          · intro p hp
            have hmem := hfind_mem p hp
            have hok := hokDual _ hmem
            simp only [decide_eq_true_eq, beq_iff_eq] at hok
            have hbit := congrArg (fun n => n.testBit p.val) hok.2
            simp only [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
              decide_true, Bool.and_eq_true] at hbit
            simp [natToVec, hbit.1]
          · intro p q hp hq hqp
            have hmem := hfind_mem p hp
            have hok := hokDual _ hmem
            simp only [decide_eq_true_eq, beq_iff_eq] at hok
            have hbit := congrArg (fun n => n.testBit q.val) hok.2
            have hq_piv : pivMask.testBit q.val = true := hq
            have hne : p.val ≠ q.val := fun h => hqp (Fin.ext h.symm)
            simp only [Nat.testBit_and, hq_piv, Bool.and_true, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow, hne, decide_false] at hbit
            simp [natToVec, hbit]
          · intro f hf
            have hf_mem : f.val ∈ frees := (hisFree_mem f).mp hf
            obtain ⟨idx, hidx, hfi⟩ := List.mem_iff_getElem.mp hf_mem
            have hff_len : (frees.zip fcombs).length = frees.length := by simp [hlenF]
            have hpair_mem : (f.val, fcombs[idx]'(by omega)) ∈ frees.zip fcombs :=
              List.mem_iff_getElem.mpr ⟨idx, by rw [hff_len]; exact hidx, by simp [hfi]⟩
            have hok := hokFree _ hpair_mem
            simp only [beq_iff_eq] at hok
            let genNat := pd.foldl (fun acc x => if x.2.testBit f.val then acc ||| (1 <<< x.1) else acc) (1 <<< f.val)
            have hgen_eq : (fun i : Fin nbits =>
                if isPiv i then natToVec nbits (dualOfPivNat i) f else if i = f then 1 else 0) =
                natToVec nbits genNat := by
              have hfold : ∀ (l : List (Nat × Nat)) (acc : Nat) (k : ℕ),
                  (l.foldl (fun a x => if x.2.testBit f.val then a ||| (1 <<< x.1) else a) acc).testBit k = true ↔
                  acc.testBit k = true ∨ ∃ E, (k, E) ∈ l ∧ E.testBit f.val = true := by
                intro l
                induction l with
                | nil => intro acc k; simp
                | cons x xs ih =>
                    intro acc k
                    simp only [List.foldl_cons, ih]
                    cases hxb : x.2.testBit f.val
                    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
                      constructor
                      · rintro (h | ⟨E, hE, hEb⟩)
                        · exact Or.inl h
                        · exact Or.inr ⟨E, Or.inr hE, hEb⟩
                      · rintro (h | ⟨E, hE | hE, hEb⟩)
                        · exact Or.inl h
                        · rcases x with ⟨xa, xb⟩
                          simp only [Prod.mk.injEq] at hE
                          simp only at hxb
                          rw [← hE.2] at hxb; rw [hEb] at hxb; contradiction
                        · exact Or.inr ⟨E, hE, hEb⟩
                    · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq,
                        Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
                      constructor
                      · rintro ((h | hkx) | ⟨E, hE, hEb⟩)
                        · exact Or.inl h
                        · refine Or.inr ⟨x.2, Or.inl ?_, hxb⟩
                          cases x; simp at hkx ⊢; exact hkx.symm
                        · exact Or.inr ⟨E, Or.inr hE, hEb⟩
                      · rintro (h | ⟨E, hE | hE, hEb⟩)
                        · exact Or.inl (Or.inl h)
                        · cases x; simp only [Prod.mk.injEq] at hE
                          exact Or.inl (Or.inr hE.1.symm)
                        · exact Or.inr ⟨E, hE, hEb⟩
              funext i
              simp only [natToVec]
              by_cases hi : isPiv i = true
              · simp only [hi, ↓reduceIte]
                have hne : f.val ≠ i.val := fun h => by
                  have : i = f := Fin.ext h.symm; rw [this, hf] at hi; contradiction
                have htb : genNat.testBit i.val = (dualOfPivNat i).testBit f.val := by
                  have hiff : genNat.testBit i.val = true ↔
                      (1 <<< f.val).testBit i.val = true ∨ ∃ E, (i.val, E) ∈ pd ∧ E.testBit f.val = true :=
                    hfold pd (1 <<< f.val) i.val
                  have h1f : (1 <<< f.val).testBit i.val = false := by
                    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; exact decide_eq_false hne
                  simp only [h1f, Bool.false_eq_true, false_or] at hiff
                  have hmem := hfind_mem i hi
                  cases h1 : genNat.testBit i.val <;> cases h2 : (dualOfPivNat i).testBit f.val
                  · rfl
                  · have := hiff.mpr ⟨dualOfPivNat i, hmem, h2⟩; rw [h1] at this; contradiction
                  · obtain ⟨E, hEm, hEb⟩ := hiff.mp h1
                    have hEq := (hpd_uniq i.val i.val (dualOfPivNat i) hmem rfl).2 E hEm
                    rw [hEq, h2] at hEb; contradiction
                  · rfl
                rw [htb]
              · have hif : isPiv i = false := Bool.eq_false_iff.mpr hi
                simp only [hif, Bool.false_eq_true, ↓reduceIte]
                have hno : ∀ E, (i.val, E) ∉ pd := fun E hEm => by
                  have : i.val ∈ pivs := by
                    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hEm
                    have hj' : j < pivs.length := hpd_len ▸ hj
                    simp only [pd, List.getElem_zip, Prod.mk.injEq] at hje
                    exact List.mem_iff_getElem.mpr ⟨j, hj', hje.1⟩
                  have := (hisPiv_mem i).mpr this
                  rw [hif] at this; contradiction
                have htb : genNat.testBit i.val = decide (i = f) := by
                  have hiff : genNat.testBit i.val = true ↔
                      (1 <<< f.val).testBit i.val = true ∨ ∃ E, (i.val, E) ∈ pd ∧ E.testBit f.val = true :=
                    hfold pd (1 <<< f.val) i.val
                  have h1f : (1 <<< f.val).testBit i.val = decide (f.val = i.val) := by
                    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
                  rw [h1f] at hiff
                  cases h1 : genNat.testBit i.val <;> cases h2 : decide (i = f)
                  · rfl
                  · have hfi' : i = f := of_decide_eq_true h2
                    have := hiff.mpr (Or.inl (by simp [hfi']))
                    rw [h1] at this; contradiction
                  · rcases hiff.mp h1 with hf' | ⟨E, hEm, _⟩
                    · have : i = f := Fin.ext (of_decide_eq_true hf').symm
                      simp [this] at h2
                    · exact absurd hEm (hno E)
                  · rfl
                rw [htb]
                by_cases heq : i = f <;> simp [heq]
            rw [hgen_eq, show genNat = xorList basis (fcombs[idx]'(by omega)) 0 from hok,
                natToVec_xorList]
            refine Submodule.sum_mem _ fun j _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          · intro p hp
            have hmem := hfind_mem p hp
            have hEd : dualOfPivNat p ∈ dual := by
              obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmem
              have hj' : j < pivs.length := hpd_len ▸ hj
              simp only [pd, List.getElem_zip, Prod.mk.injEq] at hje
              exact List.mem_iff_getElem.mpr ⟨j, by omega, hje.2⟩
            exact hAnn _ hEd

/-- Fixed-depth structural invariant on `SigTrie`. -/
def SigTrie.HasDepth : Nat → SigTrie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | n + 1, .node z o => z.HasDepth n ∧ o.HasDepth n

theorem SigTrie.hasDepth_empty (n : Nat) : SigTrie.HasDepth n .empty := by
  cases n <;> trivial

theorem SigTrie.insert_hasDepth : ∀ (bs : List Bool) (p : Nat × Nat) (t : SigTrie),
    t.HasDepth bs.length → (t.insert bs p).HasDepth bs.length
  | [], _, .empty, _ => trivial
  | [], _, .leaf _, _ => trivial
  | [], _, .node _ _, h => False.elim h
  | false :: bs, p, .empty, _ => ⟨insert_hasDepth bs p .empty (hasDepth_empty _), hasDepth_empty _⟩
  | true :: bs, p, .empty, _ => ⟨hasDepth_empty _, insert_hasDepth bs p .empty (hasDepth_empty _)⟩
  | false :: bs, p, .node z _, ⟨hz, ho⟩ => ⟨insert_hasDepth bs p z hz, ho⟩
  | true :: bs, p, .node _ o, ⟨hz, ho⟩ => ⟨hz, insert_hasDepth bs p o ho⟩
  | _ :: _, _, .leaf _, h => False.elim h

theorem SigTrie.mem_lookup_insert_self : ∀ (bs : List Bool) (p : Nat × Nat) (t : SigTrie),
    t.HasDepth bs.length → p ∈ (t.insert bs p).lookup bs
  | [], p, .empty, _ => by simp [SigTrie.insert, SigTrie.lookup]
  | [], p, .leaf _, _ => by simp [SigTrie.insert, SigTrie.lookup]
  | [], _, .node _ _, h => False.elim h
  | false :: bs, p, .empty, _ => mem_lookup_insert_self bs p .empty (hasDepth_empty _)
  | true :: bs, p, .empty, _ => mem_lookup_insert_self bs p .empty (hasDepth_empty _)
  | false :: bs, p, .node z _, ⟨hz, _⟩ => mem_lookup_insert_self bs p z hz
  | true :: bs, p, .node _ o, ⟨_, ho⟩ => mem_lookup_insert_self bs p o ho
  | _ :: _, _, .leaf _, h => False.elim h

theorem SigTrie.mem_lookup_insert_mono : ∀ (bs bs' : List Bool) (p q : Nat × Nat) (t : SigTrie),
    t.HasDepth bs.length → q ∈ t.lookup bs' → q ∈ (t.insert bs p).lookup bs'
  | _, _, _, _, .empty, _, hq => by simp [SigTrie.lookup] at hq
  | [], [], p, q, .leaf ps, _, hq => by simp [SigTrie.insert, SigTrie.lookup] at hq ⊢; exact Or.inr hq
  | [], _ :: _, _, _, .leaf _, _, hq => by simp [SigTrie.lookup] at hq
  | [], _, _, _, .node _ _, h, _ => False.elim h
  | _ :: _, _, _, _, .leaf _, h, _ => False.elim h
  | _ :: _, [], _, _, .node _ _, _, hq => by simp [SigTrie.lookup] at hq
  | false :: bs, false :: bs', p, q, .node z _, ⟨hz, _⟩, hq =>
      mem_lookup_insert_mono bs bs' p q z hz hq
  | false :: _, true :: _, _, _, .node _ _, _, hq => hq
  | true :: _, false :: _, _, _, .node _ _, _, hq => hq
  | true :: bs, true :: bs', p, q, .node _ o, ⟨_, ho⟩, hq =>
      mem_lookup_insert_mono bs bs' p q o ho hq

theorem checkListPairs_sound {hasCommon : Bool} {ps : List (Nat × Nat)}
    (h : checkListPairs hasCommon ps = true) {p1 p2 : Nat × Nat}
    (h1 : p1 ∈ ps) (h2 : p2 ∈ ps) (hne : p1 ≠ p2) :
    isValidQstarColl hasCommon p1 p2 = true ∨ isValidQstarColl hasCommon p2 p1 = true := by
  induction ps with
  | nil => simp at h1
  | cons p ps ih =>
      simp only [checkListPairs, Bool.and_eq_true, List.all_eq_true] at h
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact Or.inl (h.1 p2 h2')
      · exact Or.inr (h.1 p1 h1')
      · exact ih h.2 h1' h2'

theorem SigTrie.validQstar_sound {hasCommon : Bool} {t : SigTrie}
    (h : t.validQstar hasCommon = true) (bs : List Bool) {p1 p2 : Nat × Nat}
    (h1 : p1 ∈ t.lookup bs) (h2 : p2 ∈ t.lookup bs) (hne : p1 ≠ p2) :
    isValidQstarColl hasCommon p1 p2 = true ∨ isValidQstarColl hasCommon p2 p1 = true := by
  induction t generalizing bs with
  | empty => simp [SigTrie.lookup] at h1
  | leaf ps =>
      cases bs with
      | nil => exact checkListPairs_sound h h1 h2 hne
      | cons _ _ => simp [SigTrie.lookup] at h1
  | node z o ihz iho =>
      simp only [SigTrie.validQstar, Bool.and_eq_true] at h
      cases bs with
      | nil => simp [SigTrie.lookup] at h1
      | cons b bs =>
          cases b
          · exact ihz h.1 bs h1 h2
          · exact iho h.2 bs h1 h2

theorem checkMaskHits_sound (kMax x : Nat) (aPlanes : List (Nat × Nat))
    (pairHit : Nat → Nat → Nat → Nat → Bool) :
    ∀ n mask, n ≤ kMax → checkMaskHits kMax x aPlanes pairHit n mask = true →
      ∀ k < n, mask.testBit k = true →
        ∀ p ∈ aPlanes, pairHit p.1 p.2 x (kMax - n + k) = true
  | 0, _, _, _, k, hk, _ => by omega
  | n + 1, 0, _, _, k, _, htb => by simp at htb
  | n + 1, m + 1, hn, hchk, k, hk, htb => by
      simp only [checkMaskHits, Bool.and_eq_true] at hchk
      cases k with
      | zero =>
          have h1 : ((m + 1) &&& 1 == 1) = true := by
            rw [Nat.testBit_zero, decide_eq_true_eq] at htb
            rw [Nat.and_one_is_mod, beq_iff_eq]; exact htb
          have hok := hchk.1
          simp only [h1, ↓reduceIte, List.all_eq_true] at hok
          intro p hp
          simpa using hok p hp
      | succ k' =>
          have htb' : ((m + 1) >>> 1).testBit k' = true := by
            rw [Nat.testBit_shiftRight, add_comm 1 k']; exact htb
          have hrec := checkMaskHits_sound kMax x aPlanes pairHit n ((m + 1) >>> 1)
            (by omega) hchk.2 k' (by omega) htb'
          have heq : kMax - n + k' = kMax - (n + 1) + (k' + 1) := by omega
          simpa [heq] using hrec

theorem SigTrie.checkHits_sound (kMax allOnesK x : Nat)
    (pairHit : Nat → Nat → Nat → Nat → Bool)
    (hAll : allOnesK = (1 <<< kMax) - 1) :
    ∀ (t : SigTrie) (qTTs : List Nat) (mask : Nat),
      t.HasDepth qTTs.length →
      t.checkHits kMax allOnesK x qTTs pairHit mask = true →
      ∀ y < kMax, mask.testBit y = true →
        ∀ p ∈ t.lookup (qTTs.map (·.testBit y)), pairHit p.1 p.2 x y = true
  | .empty, _, _, _, _, _, _, _, _, hp => by simp [SigTrie.lookup] at hp
  | .leaf aPlanes, qTTs, mask, hd, hchk, y, hy, hmask, p, hp => by
      cases qTTs with
      | nil =>
          cases mask with
          | zero => simp at hmask
          | succ m =>
              have hres := checkMaskHits_sound kMax x aPlanes pairHit kMax (m + 1)
                le_rfl hchk y hy hmask p hp
              simpa using hres
      | cons _ _ => exact False.elim hd
  | .node z o, qTTs, mask, hd, hchk, y, hy, hmask, p, hp => by
      cases qTTs with
      | nil => exact False.elim hd
      | cons qtt rest =>
          cases mask with
          | zero => simp at hmask
          | succ m =>
              simp only [SigTrie.checkHits, Bool.and_eq_true] at hchk
              simp only [List.map_cons] at hp
              have hall_y : allOnesK.testBit y = true := by
                rw [hAll, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
                exact decide_eq_true hy
              cases hqy : qtt.testBit y
              · simp only [hqy, SigTrie.lookup] at hp
                have hm0 : ((m + 1) &&& (allOnesK ^^^ qtt)).testBit y = true := by
                  simp [Nat.testBit_and, Nat.testBit_xor, hmask, hall_y, hqy]
                exact checkHits_sound kMax allOnesK x pairHit hAll z rest _ hd.1 hchk.1 y hy hm0 p hp
              · simp only [hqy, SigTrie.lookup] at hp
                have hm1 : ((m + 1) &&& qtt).testBit y = true := by
                  simp [Nat.testBit_and, hmask, hqy]
                exact checkHits_sound kMax allOnesK x pairHit hAll o rest _ hd.2 hchk.2 y hy hm1 p hp

/-! ### 3.3 Master Soundness Theorem (`oneSlackSealed_of_tier1Cert`) -/

theorem linForm_add {d : ℕ} (u v : Fin d → ZMod 2) :
    linForm (u + v) = linForm u + linForm v := by
  funext x; simp [linForm, add_mul, Finset.sum_add_distrib]

theorem linForm_zero {d : ℕ} : linForm (0 : Fin d → ZMod 2) = 0 := by
  funext x; simp [linForm]

theorem linForm_smul {d : ℕ} (r : ZMod 2) (u : Fin d → ZMod 2) :
    linForm (r • u) = r • linForm u := by
  funext x; simp [linForm, Finset.mul_sum, mul_assoc]

theorem hadamardVec_natToVec (d u v : ℕ) :
    hadamardVec (natToVec d u) (natToVec d v) = natToVec d (u &&& v) := by
  funext i
  simp only [hadamardVec, natToVec, Nat.testBit_and]
  cases u.testBit i.val <;> cases v.testBit i.val <;> decide

theorem wedgeMat_symm {d : ℕ} (u v : Fin d → ZMod 2) :
    wedgeMat u v = wedgeMat v u := by
  ext i j; simp [wedgeMat]; ring

theorem wedgeMat_add_left {d : ℕ} (u₁ u₂ v : Fin d → ZMod 2) :
    wedgeMat (u₁ + u₂) v = wedgeMat u₁ v + wedgeMat u₂ v := by
  ext i j; simp [wedgeMat]; ring

theorem wedgeMat_add_right {d : ℕ} (u v₁ v₂ : Fin d → ZMod 2) :
    wedgeMat u (v₁ + v₂) = wedgeMat u v₁ + wedgeMat u v₂ := by
  ext i j; simp [wedgeMat]; ring

theorem wedgeMat_self {d : ℕ} (u : Fin d → ZMod 2) :
    wedgeMat u u = 0 := by
  ext i j
  simp only [wedgeMat, Matrix.of_apply, Matrix.zero_apply]
  rw [mul_comm (u j), z2_add_self]

theorem xorList_xorList_map (bP : List Nat) :
    ∀ (ms : List Nat) (idx acc : Nat),
      xorList bP (xorList ms idx acc) 0 =
      xorList bP acc 0 ^^^ xorList (ms.map (fun m => xorList bP m 0)) idx 0
  | [], idx, acc => by simp [xorList]
  | m :: ms, idx, acc => by
      by_cases h0 : idx = 0
      · subst h0; simp [xorList]
      · conv_lhs => arg 2; unfold xorList
        conv_rhs => arg 2; rw [List.map_cons]; unfold xorList
        simp only [beq_iff_eq, h0, ↓reduceIte]
        by_cases h1 : (idx &&& 1) = 1
        · simp only [h1, ↓reduceIte, Nat.zero_xor]
          rw [xorList_xorList_map bP ms (idx >>> 1) (acc ^^^ m), xorList_xor,
              xorList_acc _ (idx >>> 1) (xorList bP m 0)]
          ac_rfl
        · simp only [h1, ↓reduceIte]
          exact xorList_xorList_map bP ms (idx >>> 1) acc

theorem xorList_append :
    ∀ (xs ys : List Nat) (idx acc : Nat),
      xorList (xs ++ ys) idx acc =
      xorList xs idx acc ^^^ xorList ys (idx >>> xs.length) 0
  | [], ys, idx, acc => by
      simp only [List.nil_append, List.length_nil, Nat.shiftRight_zero, xorList]
      rw [xorList_acc, Nat.xor_comm]
  | x :: xs, ys, idx, acc => by
      by_cases h0 : idx = 0
      · subst h0
        have hys : xorList ys 0 0 = 0 := by cases ys <;> rfl
        simp [xorList, hys]
      · conv_lhs => rw [List.cons_append]; unfold xorList
        conv_rhs => arg 1; unfold xorList
        have h0b : (idx == 0) = false := beq_false_of_ne h0
        simp only [h0b, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hsh : (idx >>> 1) >>> xs.length = idx >>> (xs.length + 1) := by
          simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
          rw [mul_comm 2]
        rw [← hsh]
        exact xorList_append xs ys (idx >>> 1) (if idx &&& 1 == 1 then acc ^^^ x else acc)

theorem xorList_and_mask (xs : List Nat) (idx : Nat) :
    xorList xs (idx &&& ((1 <<< xs.length) - 1)) 0 = xorList xs idx 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hz : (if (xorList xs (idx &&& ((1 <<< xs.length) - 1)) 0).testBit k then (1 : ZMod 2) else 0) =
      (if (xorList xs idx 0).testBit k then (1 : ZMod 2) else 0) := by
    rw [xorList_testBit_z2, xorList_testBit_z2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.shiftLeft_eq, i.isLt]
  cases a : (xorList xs (idx &&& ((1 <<< xs.length) - 1)) 0).testBit k <;>
    cases b : (xorList xs idx 0).testBit k <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

theorem xorList_two_pow :
    ∀ (xs : List Nat) (j : Nat) (hj : j < xs.length),
      xorList xs (1 <<< j) 0 = xs[j]'hj
  | [], j, hj => by simp at hj
  | x :: xs, 0, _ => by
      have h1 : (1 <<< 0 : Nat) = 1 := rfl
      rw [h1]
      unfold xorList
      have hxs : xorList xs 0 x = x := by cases xs <;> rfl
      simpa using hxs
  | x :: xs, j + 1, hj => by
      have hne : 1 <<< (j + 1) ≠ 0 := by simp [Nat.shiftLeft_eq]
      have hand : (1 <<< (j + 1)) &&& 1 = 0 := by
        rw [Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
      have hsh : (1 <<< (j + 1)) >>> 1 = 1 <<< j := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
        rw [Nat.mul_div_cancel _ (by omega)]
      conv_lhs => unfold xorList
      simp only [beq_iff_eq, hne, ↓reduceIte, hand, hsh]
      have h01 : (0 : Nat) ≠ 1 := by omega
      simp only [h01, ↓reduceIte]
      exact xorList_two_pow xs j (by simpa using hj)

theorem xorList_lt_two_pow {L : ℕ} :
    ∀ (xs : List Nat) (m acc : Nat),
      (∀ x ∈ xs, x < 2 ^ L) → acc < 2 ^ L → xorList xs m acc < 2 ^ L
  | [], _, acc, _, hacc => by simpa [xorList] using hacc
  | x :: xs, m, acc, hxs, hacc => by
      unfold xorList
      split_ifs with h0 h1
      · exact hacc
      · exact xorList_lt_two_pow xs (m >>> 1) (acc ^^^ x)
          (fun y hy => hxs y (by simp [hy]))
          (Nat.xor_lt_two_pow hacc (hxs x (by simp)))
      · exact xorList_lt_two_pow xs (m >>> 1) acc
          (fun y hy => hxs y (by simp [hy])) hacc

theorem wedgePacked_testBit_out {d u v k : ℕ} (hd : d ≤ 16)
    (hu : u < 2 ^ d) (hv : v < 2 ^ d) (hout : d ≤ k / 16 ∨ d ≤ k % 16) :
    (wedgePacked d u v).testBit k = false := by
  have hgo : ∀ (n acc : ℕ), n ≤ d → acc.testBit k = false →
      (wedgePackedGo u v n acc).testBit k = false := by
    intro n
    induction n with
    | zero => intro acc _ hacc; simpa [wedgePackedGo] using hacc
    | succ n ih =>
        intro acc hn hacc
        unfold wedgePackedGo
        apply ih _ (by omega)
        rw [Nat.testBit_or, hacc, Bool.false_or, Nat.testBit_shiftLeft]
        set row := (if u.testBit n then v else 0) ^^^ (if v.testBit n then u else 0)
        have hrow_lt : row < 2 ^ d := by
          have h1 : (if u.testBit n then v else 0) < 2 ^ d := by split_ifs <;> [exact hv; positivity]
          have h2 : (if v.testBit n then u else 0) < 2 ^ d := by split_ifs <;> [exact hu; positivity]
          exact Nat.xor_lt_two_pow h1 h2
        by_cases hle : n <<< 4 ≤ k
        · simp only [hle, decide_true, Bool.true_and]
          have hsh : n <<< 4 = n * 16 := by simp [Nat.shiftLeft_eq]
          rw [hsh]
          have hge_d : d ≤ k - n * 16 := by
            rcases hout with hdiv | hmod
            · have : d * 16 ≤ k := by omega
              have : (n + 1) * 16 ≤ d * 16 := Nat.mul_le_mul_right 16 hn
              omega
            · by_cases hlt : k / 16 = n
              · have := Nat.div_add_mod k 16; omega
              · have h1 : n + 1 ≤ k / 16 := by omega
                have := Nat.div_add_mod k 16
                omega
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hrow_lt (Nat.pow_le_pow_right (by omega) hge_d))
        · simp [hle]
  exact hgo d 0 le_rfl (by simp)

theorem wedgePacked_eq_of_wedgeMat_eq {d u v x y : ℕ} (hd : d ≤ 16)
    (hu : u < 2 ^ d) (hv : v < 2 ^ d) (hx : x < 2 ^ d) (hy : y < 2 ^ d)
    (h : wedgeMat (natToVec d u) (natToVec d v) = wedgeMat (natToVec d x) (natToVec d y)) :
    wedgePacked d u v = wedgePacked d x y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hin : k / 16 < d ∧ k % 16 < d
  · have hk : k = ((k / 16) <<< 4) + k % 16 := by
      simp only [Nat.shiftLeft_eq]; have := Nat.div_add_mod k 16; omega
    have hmat := congrFun (congrFun h ⟨k / 16, hin.1⟩) ⟨k % 16, hin.2⟩
    rw [← natToAltMat_wedgePacked hd hu hv, ← natToAltMat_wedgePacked hd hx hy] at hmat
    simp only [natToAltMat, Matrix.of_apply, matBit] at hmat
    rw [hk]
    cases a : (wedgePacked d u v).testBit (((k / 16) <<< 4) + k % 16) <;>
      cases b : (wedgePacked d x y).testBit (((k / 16) <<< 4) + k % 16) <;>
      simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hmat ⊢
    · exact absurd hmat (by decide)
    · exact absurd hmat (by decide)
  · have hout : d ≤ k / 16 ∨ d ≤ k % 16 := by omega
    rw [wedgePacked_testBit_out hd hu hv hout, wedgePacked_testBit_out hd hx hy hout]

theorem allOnes_sub_one_testBit {N m : ℕ} (hN : 0 < N) :
    (((1 <<< N) - 1) - 1).testBit m = true ↔ 0 < m ∧ m < N := by
  have hsub : ((1 <<< N) - 1) - 1 = 2 * (2 ^ (N - 1) - 1) := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN, Nat.pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
    omega
  rw [hsub]
  cases m with
  | zero => simp
  | succ m' =>
      rw [Nat.testBit_succ, Nat.mul_div_right _ (by omega), Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      omega

theorem exists_testBit_false_of_lt_allOnes {N x : ℕ} (hx : x < (1 <<< N) - 1) :
    ∃ m < N, x.testBit m = false := by
  by_contra hall
  push Not at hall
  have hge : (1 <<< N) - 1 ≤ x := by
    have haux : ∀ k ≤ N, (∀ m < k, x.testBit m = true) → 2 ^ k - 1 ≤ x := by
      intro k
      induction k with
      | zero => intro _ _; simp
      | succ k ih =>
          intro hk hbits
          have hprev := ih (by omega) (fun m hm => hbits m (by omega))
          have hbk := hbits k (by omega)
          have hpow : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
            have := Nat.one_le_two_pow (n := k); rw [Nat.pow_succ]; omega
          have hdiv : 1 ≤ x / 2 ^ k := by
            rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbk
            cases hq : x / 2 ^ k with
            | zero => rw [hq] at hbk; simp at hbk
            | succ _ => omega
          have hmod : 2 ^ k - 1 ≤ x % 2 ^ k := by
            have hrem : ∀ m < k, (x % 2 ^ k).testBit m = true := fun m hm => by
              rw [Nat.testBit_mod_two_pow, decide_eq_true hm, Bool.true_and]; exact hbits m (by omega)
            have hlt_rem : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
            have hsub_eq : x % 2 ^ k = 2 ^ k - 1 := by
              apply Nat.eq_of_testBit_eq
              intro m
              by_cases hm : m < k
              · rw [hrem m hm, Nat.testBit_two_pow_sub_one, decide_eq_true hm]
              · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_rem (Nat.pow_le_pow_right (by omega) (by omega))),
                    Nat.testBit_two_pow_sub_one, decide_eq_false hm]
            omega
          have hdm := Nat.div_add_mod x (2 ^ k)
          have hmul : 2 ^ k ≤ 2 ^ k * (x / 2 ^ k) := Nat.le_mul_of_pos_right _ hdiv
          omega
    have := haux N le_rfl (fun m hm => Bool.eq_true_of_not_eq_false (hall m hm))
    simpa [Nat.shiftLeft_eq] using this
  omega

theorem foldl_or_testBit {α : Type*} (f : α → Nat) :
    ∀ (xs : List α) (init m : Nat),
      (xs.foldl (fun acc e => acc ||| f e) init).testBit m = true ↔
      init.testBit m = true ∨ ∃ e ∈ xs, (f e).testBit m = true
  | [], init, m => by simp
  | x :: xs, init, m => by
      simp only [List.foldl_cons, foldl_or_testBit f xs, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((hi | hx) | ⟨e, he, hfe⟩)
        · exact Or.inl hi
        · exact Or.inr ⟨x, Or.inl rfl, hx⟩
        · exact Or.inr ⟨e, Or.inr he, hfe⟩
      · rintro (hi | ⟨e, rfl | he, hfe⟩)
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr hfe)
        · exact Or.inr ⟨e, he, hfe⟩

theorem foldl_and_testBit {α : Type*} (f : α → Nat) :
    ∀ (xs : List α) (init m : Nat),
      (xs.foldl (fun acc e => acc &&& f e) init).testBit m = true ↔
      init.testBit m = true ∧ ∀ e ∈ xs, (f e).testBit m = true
  | [], init, m => by simp
  | x :: xs, init, m => by
      simp only [List.foldl_cons, foldl_and_testBit f xs, Nat.testBit_and, Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ⟨⟨hi, hx⟩, hxs⟩
        refine ⟨hi, fun e he => ?_⟩
        rcases he with rfl | he'
        · exact hx
        · exact hxs e he'
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall x (Or.inl rfl)⟩, fun e he => hall e (Or.inr he)⟩

theorem foldl_xor_filter {α : Type*} (f : α → Nat) (p : α → Bool) :
    ∀ (xs : List α) (init : Nat),
      (∀ x ∈ xs, p x = false → f x = 0) →
      (xs.filter p).foldl (fun acc x => acc ^^^ f x) init =
      xs.foldl (fun acc x => acc ^^^ f x) init
  | [], init, _ => rfl
  | x :: xs, init, h0 => by
      simp only [List.filter_cons, List.foldl_cons]
      cases hp : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [h0 x (by simp) hp, Nat.xor_zero]
        exact foldl_xor_filter f p xs init (fun y hy => h0 y (by simp [hy]))
      · simp only [↓reduceIte, List.foldl_cons]
        exact foldl_xor_filter f p xs (init ^^^ f x) (fun y hy => h0 y (by simp [hy]))

theorem deg4Packed_comm (S1 S2 a b c e : Nat) :
    deg4Packed S1 S2 a b c e = deg4Packed S2 S1 a b c e := by
  unfold deg4Packed
  cases matBit S1 a b <;> cases matBit S2 c e <;>
  cases matBit S1 c e <;> cases matBit S2 a b <;>
  cases matBit S1 a c <;> cases matBit S2 b e <;>
  cases matBit S1 b e <;> cases matBit S2 a c <;>
  cases matBit S1 a e <;> cases matBit S2 b c <;>
  cases matBit S1 b c <;> cases matBit S2 a e <;> rfl

theorem deg4Packed_zero_left (S2 a b c e : Nat) : deg4Packed 0 S2 a b c e = false := by
  simp [deg4Packed, matBit]

theorem deg4Packed_xor_left (S1 S1' S2 a b c e : Nat) :
    deg4Packed (S1 ^^^ S1') S2 a b c e = xor (deg4Packed S1 S2 a b c e) (deg4Packed S1' S2 a b c e) := by
  have hz : (if deg4Packed (S1 ^^^ S1') S2 a b c e then (1 : ZMod 2) else 0) =
      (if xor (deg4Packed S1 S2 a b c e) (deg4Packed S1' S2 a b c e) then (1 : ZMod 2) else 0) := by
    unfold deg4Packed matBit
    simp only [Nat.testBit_xor]
    repeat rw [ite_z2_xor]
    repeat rw [ite_z2_and]
    repeat rw [ite_z2_xor]
    ring
  cases u : deg4Packed (S1 ^^^ S1') S2 a b c e <;>
    cases v : xor (deg4Packed S1 S2 a b c e) (deg4Packed S1' S2 a b c e) <;>
    simp only [u, v, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

theorem deg4Packed_xor_right (S1 S2 S2' a b c e : Nat) :
    deg4Packed S1 (S2 ^^^ S2') a b c e = xor (deg4Packed S1 S2 a b c e) (deg4Packed S1 S2' a b c e) := by
  rw [deg4Packed_comm, deg4Packed_xor_left, deg4Packed_comm S2, deg4Packed_comm S2']

theorem deg4Packed_xorList_left (xs : List Nat) (idx S2 a b c e : Nat) :
    (if deg4Packed (xorList xs idx 0) S2 a b c e then (1 : ZMod 2) else 0) =
    ∑ i : Fin xs.length,
      (if idx.testBit i.val then (1 : ZMod 2) else 0) *
      (if deg4Packed (xs[i.val]'i.isLt) S2 a b c e then (1 : ZMod 2) else 0) := by
  induction xs generalizing idx with
  | nil => simp [xorList, deg4Packed_zero_left]
  | cons x xs ih =>
      by_cases h0 : idx = 0
      · subst h0; simp [xorList, deg4Packed_zero_left]
      · conv_lhs => unfold xorList
        simp only [beq_iff_eq, h0, ↓reduceIte]
        have hsum := Fin.sum_univ_succ (n := xs.length) (fun i : Fin (xs.length + 1) =>
          (if idx.testBit i.val then (1 : ZMod 2) else 0) *
          (if deg4Packed ((x :: xs)[i.val]'i.isLt) S2 a b c e then (1 : ZMod 2) else 0))
        change _ = ∑ i : Fin (xs.length + 1), _
        rw [hsum]
        by_cases h1 : (idx &&& 1) = 1
        · simp only [h1, ↓reduceIte, Nat.zero_xor]
          rw [xorList_acc, deg4Packed_xor_left, ite_z2_xor, ih (idx >>> 1)]
          have htb0 : idx.testBit 0 = true := by
            rw [Nat.testBit_zero, decide_eq_true_eq]; rwa [Nat.and_one_is_mod] at h1
          simp only [Fin.val_zero, htb0, ↓reduceIte, one_mul, Fin.val_succ, List.getElem_cons_zero,
            List.getElem_cons_succ, Nat.testBit_succ]
          rfl
        · simp only [h1, ↓reduceIte]
          rw [ih (idx >>> 1)]
          have htb0 : idx.testBit 0 = false := by
            rw [Nat.testBit_zero, decide_eq_false_iff_not]; rwa [Nat.and_one_is_mod] at h1
          simp only [Fin.val_zero, htb0, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add,
            Fin.val_succ, List.getElem_cons_succ, Nat.testBit_succ]
          rfl

theorem deg4RowBitmask_testBit (Ss a b cc e : Nat) :
    ∀ (xs : List Nat) (sh acc k : Nat),
      (deg4RowBitmask Ss a b cc e xs (1 <<< sh) acc).testBit k =
      (acc.testBit k ||
        (decide (sh ≤ k ∧ k < sh + xs.length) && deg4Packed (xs.getD (k - sh) 0) Ss a b cc e))
  | [], sh, acc, k => by
      simp only [deg4RowBitmask, List.length_nil, add_zero]
      have hnot : ¬ (sh ≤ k ∧ k < sh) := by omega
      simp [hnot]
  | Sr :: rest, sh, acc, k => by
      unfold deg4RowBitmask
      have hsh1 : (1 <<< sh) <<< 1 = 1 <<< (sh + 1) := by
        simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]
      rw [hsh1, deg4RowBitmask_testBit Ss a b cc e rest (sh + 1)]
      by_cases hks : k = sh
      · subst hks
        have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + rest.length) := by omega
        have hin : k ≤ k ∧ k < k + (Sr :: rest).length := by simp
        rw [decide_eq_false hnot, decide_eq_true hin]
        simp only [Bool.false_and, Bool.or_false, Bool.true_and, Nat.sub_self, List.getD_cons_zero]
        cases deg4Packed Sr Ss a b cc e
        · simp
        · simp [Nat.testBit_or, Nat.shiftLeft_eq]
      · have hbit_ne : (1 <<< sh).testBit k = false := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hks)
        have hacc' : (if deg4Packed Sr Ss a b cc e then acc ||| (1 <<< sh) else acc).testBit k = acc.testBit k := by
          split_ifs <;> simp [Nat.testBit_or, hbit_ne]
        rw [hacc']
        by_cases hgt : sh + 1 ≤ k ∧ k < sh + 1 + rest.length
        · have hin : sh ≤ k ∧ k < sh + (Sr :: rest).length := by simp; omega
          have hsub : k - sh = (k - (sh + 1)) + 1 := by omega
          have hget : (Sr :: rest).getD (k - sh) 0 = rest.getD (k - (sh + 1)) 0 := by rw [hsub]; rfl
          rw [decide_eq_true hgt, decide_eq_true hin, hget]
        · have hnot : ¬ (sh ≤ k ∧ k < sh + (Sr :: rest).length) := by simp; omega
          rw [decide_eq_false hgt, decide_eq_false hnot]; simp

theorem deg4RowBitmask_zero_testBit (Ss a b cc e : Nat) (xs : List Nat) (k : Nat) :
    (deg4RowBitmask Ss a b cc e xs 1 0).testBit k =
    (decide (k < xs.length) && deg4Packed (xs.getD k 0) Ss a b cc e) := by
  have h := deg4RowBitmask_testBit Ss a b cc e xs 0 0 k
  simpa using h

theorem deg4RowBitmask_dotProduct (Ss a b cc e : Nat) (xs : List Nat) (m : Nat) :
    dotProduct (natToVec xs.length (deg4RowBitmask Ss a b cc e xs 1 0)) (natToVec xs.length m) =
    if deg4Packed (xorList xs m 0) Ss a b cc e then 1 else 0 := by
  rw [deg4Packed_xorList_left]
  simp only [dotProduct, natToVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deg4RowBitmask_zero_testBit, decide_eq_true i.isLt, Bool.true_and,
      getD_eq_getElem_nat i.isLt, mul_comm]

theorem d3RowPacked_lt {d S tri : ℕ} (htri : tripleOrdered d tri = true) :
    d3RowPacked S tri < 2 ^ d := by
  simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri
  unfold d3RowPacked
  have h1 : (if matBit S (tri &&& 15) ((tri >>> 4) &&& 15) then 1 <<< ((tri >>> 8) &&& 15) else 0) < 2 ^ d := by
    split_ifs
    · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) htri.2
    · positivity
  have h2 : (if matBit S (tri &&& 15) ((tri >>> 8) &&& 15) then 1 <<< ((tri >>> 4) &&& 15) else 0) < 2 ^ d := by
    split_ifs
    · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    · positivity
  have h3 : (if matBit S ((tri >>> 4) &&& 15) ((tri >>> 8) &&& 15) then 1 <<< (tri &&& 15) else 0) < 2 ^ d := by
    split_ifs
    · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
    · positivity
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3

theorem packKer0Row_lt {d tri : ℕ} (htri : tripleOrdered d tri = true) :
    ∀ (xs : List Nat) (sh acc : Nat), acc < 2 ^ sh →
      packKer0Row d tri xs sh acc < 2 ^ (sh + xs.length * d)
  | [], sh, acc, hacc => by simpa [packKer0Row] using hacc
  | Sj :: rest, sh, acc, hacc => by
      unfold packKer0Row
      have h1 : acc < 2 ^ (sh + d) := lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : (d3RowPacked Sj tri <<< sh) < 2 ^ (sh + d) := by
        rw [Nat.shiftLeft_eq, Nat.pow_add, mul_comm (2 ^ sh)]
        exact Nat.mul_lt_mul_of_pos_right (d3RowPacked_lt htri) (Nat.two_pow_pos sh)
      have hrec := packKer0Row_lt htri rest (sh + d) (acc ||| (d3RowPacked Sj tri <<< sh)) (Nat.or_lt_two_pow h1 h2)
      have hexp : sh + d + rest.length * d = sh + (Sj :: rest).length * d := by simp [Nat.add_mul]; omega
      rwa [hexp] at hrec

theorem packKer0Row_testBit {d tri : ℕ} (htri : tripleOrdered d tri = true) :
    ∀ (xs : List Nat) (sh acc k : Nat),
      (packKer0Row d tri xs sh acc).testBit k = true ↔
      acc.testBit k = true ∨
      ∃ j : Fin xs.length, sh + j.val * d ≤ k ∧ k < sh + (j.val + 1) * d ∧
        (d3RowPacked (xs[j.val]'j.isLt) tri).testBit (k - (sh + j.val * d)) = true
  | [], sh, acc, k => by simp [packKer0Row]
  | Sj :: rest, sh, acc, k => by
      unfold packKer0Row
      rw [packKer0Row_testBit htri rest (sh + d), Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((hacc | ⟨hle, htb⟩) | ⟨j, hge, hlt, htb⟩)
        · exact Or.inl hacc
        · have hlt_d : k - sh < d := by
            by_contra hge
            have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (d3RowPacked_lt (S := Sj) htri)
              (Nat.pow_le_pow_right (by omega) (show d ≤ k - sh by omega)))
            rw [this] at htb; contradiction
          exact Or.inr ⟨⟨0, by simp⟩, by simp only [zero_mul, add_zero]; exact hle,
            by simp only [zero_add, one_mul]; omega, by simpa using htb⟩
        · refine Or.inr ⟨⟨j.val + 1, by simp [j.isLt]⟩, ?_, ?_, ?_⟩
          · dsimp only; rw [Nat.add_mul, one_mul]; omega
          · dsimp only; rw [Nat.add_mul, Nat.add_mul, one_mul]; rw [Nat.add_mul, one_mul] at hlt; omega
          · have heq : k - (sh + (j.val + 1) * d) = k - (sh + d + j.val * d) := by
              rw [Nat.add_mul, one_mul]; omega
            rw [heq]; exact htb
      · rintro (hacc | ⟨j, hge, hlt, htb⟩)
        · exact Or.inl (Or.inl hacc)
        · cases hj : j.val with
          | zero =>
              simp only [hj, zero_mul, add_zero, List.getElem_cons_zero] at hge hlt htb
              exact Or.inl (Or.inr ⟨hge, htb⟩)
          | succ j' =>
              have hj'_lt : j' < rest.length := by have := j.isLt; simp [hj] at this; omega
              refine Or.inr ⟨⟨j', hj'_lt⟩, ?_, ?_, ?_⟩
              · dsimp only; simp only [hj, Nat.add_mul, one_mul] at hge; omega
              · dsimp only; simp only [hj, Nat.add_mul, one_mul] at hlt; rw [Nat.add_mul, one_mul]; omega
              · simp only [hj, List.getElem_cons_succ] at htb
                have heq : k - (sh + d + j' * d) = k - (sh + (j' + 1) * d) := by
                  rw [Nat.add_mul, one_mul]; omega
                rw [heq]; exact htb

def flattenVec {m d : ℕ} (hd : 0 < d) (M : Fin m → (Fin d → ZMod 2)) : Fin (m * d) → ZMod 2 :=
  fun idx => M ⟨idx.val / d, Nat.div_lt_of_lt_mul (mul_comm m d ▸ idx.isLt)⟩
               ⟨idx.val % d, Nat.mod_lt _ hd⟩

def unflattenVec {m d : ℕ} (v : Fin (m * d) → ZMod 2) : Fin m → (Fin d → ZMod 2) :=
  fun j i => v ⟨j.val * d + i.val, by
    have : j.val * d + i.val < (j.val + 1) * d := by rw [Nat.add_mul, one_mul]; omega
    exact lt_of_lt_of_le this (Nat.mul_le_mul_right d j.isLt)⟩

theorem unflattenVec_flattenVec {m d : ℕ} (hd : 0 < d) (M : Fin m → (Fin d → ZMod 2)) :
    unflattenVec (flattenVec hd M) = M := by
  funext j i
  simp only [unflattenVec, flattenVec]
  have hdiv : (j.val * d + i.val) / d = j.val := by
    rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt, add_zero]
  have hmod : (j.val * d + i.val) % d = i.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

theorem packKer0Row_dotProduct {d tri : ℕ} (hd : 0 < d) (htri : tripleOrdered d tri = true)
    (xs : List Nat) (M : Fin xs.length → (Fin d → ZMod 2)) :
    dotProduct (natToVec (xs.length * d) (packKer0Row d tri xs 0 0)) (flattenVec hd M) =
    ∑ j : Fin xs.length, dotProduct (natToVec d (d3RowPacked (xs[j.val]'j.isLt) tri)) (M j) := by
  let e : Fin xs.length × Fin d ≃ Fin (xs.length * d) :=
    { toFun := fun p => ⟨p.1.val * d + p.2.val, by
        have : p.1.val * d + p.2.val < (p.1.val + 1) * d := by rw [Nat.add_mul, one_mul]; omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right d p.1.isLt)⟩
      invFun := fun idx => (⟨idx.val / d, Nat.div_lt_of_lt_mul (mul_comm xs.length d ▸ idx.isLt)⟩,
                            ⟨idx.val % d, Nat.mod_lt _ hd⟩)
      left_inv := fun ⟨j, i⟩ => by
        ext
        · simp [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.isLt]
        · simp [mul_comm, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun idx => by
        ext; dsimp only; have := Nat.div_add_mod idx.val d; rw [mul_comm]; omega }
  simp only [dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hflat : flattenVec hd M (e (j, i)) = M j i := by
    have := congrFun (congrFun (unflattenVec_flattenVec hd M) j) i
    exact this
  rw [hflat]
  congr 1
  simp only [natToVec]
  have htb : (packKer0Row d tri xs 0 0).testBit (e (j, i)).val =
      (d3RowPacked (xs[j.val]'j.isLt) tri).testBit i.val := by
    have hiff := packKer0Row_testBit htri xs 0 0 (e (j, i)).val
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, zero_add] at hiff
    have hev : (e (j, i)).val = j.val * d + i.val := rfl
    cases a : (packKer0Row d tri xs 0 0).testBit (e (j, i)).val <;>
      cases b : (d3RowPacked (xs[j.val]'j.isLt) tri).testBit i.val
    · rfl
    · have htr := hiff.mpr ⟨j, by rw [hev]; omega,
        by rw [hev, Nat.add_mul, one_mul]; omega,
        by rw [hev, Nat.add_sub_cancel_left]; exact b⟩
      rw [a] at htr; contradiction
    · obtain ⟨j', hge, hlt, htb'⟩ := hiff.mp a
      rw [hev] at hge hlt htb'
      have hjj' : j' = j := by
        apply Fin.ext
        have h1 : j'.val ≤ j.val := by
          by_contra hgt; have : (j.val + 1) * d ≤ j'.val * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have h2 : j.val ≤ j'.val := by
          by_contra hgt; have : (j'.val + 1) * d ≤ j.val * d := Nat.mul_le_mul_right d (by omega)
          omega
        omega
      subst hjj'
      rw [Nat.add_sub_cancel_left] at htb'; rw [b] at htb'; contradiction
    · rfl
  rw [htb]

theorem mem_spanList_of_mem_span {d : ℕ} {bs : List Nat}
    (hbs : ∀ b ∈ bs, b < 2 ^ d) {v : Fin d → ZMod 2}
    (hv : v ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin bs.length => natToVec d (bs[j.val]'j.isLt))) :
    vecToNat v ∈ spanList bs [0] := by
  have hlin : ∃ idx < 2 ^ bs.length, v = natToVec d (xorList bs idx 0) := by
    refine Submodule.span_induction
      (p := fun w _ => ∃ idx < 2 ^ bs.length, w = natToVec d (xorList bs idx 0)) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, rfl⟩
      refine ⟨1 <<< j.val, ?_, ?_⟩
      · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) j.isLt
      · rw [xorList_two_pow bs j.val j.isLt]
    · exact ⟨0, Nat.two_pow_pos _, by
        have hx0 : xorList bs 0 0 = 0 := by cases bs <;> rfl
        rw [hx0, natToVec_zero]⟩
    · rintro w₁ w₂ _ _ ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, rfl⟩
      exact ⟨i₁ ^^^ i₂, Nat.xor_lt_two_pow hi₁ hi₂, by rw [xorList_xor, natToVec_xor]⟩
    · rintro r w _ ⟨i, hi, rfl⟩
      rcases z2_eq_zero_or_one r with rfl | rfl
      · exact ⟨0, Nat.two_pow_pos _, by
          have hx0 : xorList bs 0 0 = 0 := by cases bs <;> rfl
          rw [zero_smul, hx0, natToVec_zero]⟩
      · exact ⟨i, hi, by simp⟩
  rcases hlin with ⟨idx, hidx, rfl⟩
  have hlt : xorList bs idx 0 < 2 ^ d := xorList_lt_two_pow bs idx 0 hbs (Nat.two_pow_pos d)
  have hvec : vecToNat (natToVec d (xorList bs idx 0)) = xorList bs idx 0 := by
    apply natToVec_inj (vecToNat_lt _) hlt
    rw [natToVec_vecToNat]
  rw [hvec, ← spanList_getElem bs idx hidx]
  exact List.getElem_mem _

theorem mem_tail_of_mem_spanList_ne_zero {bs : List Nat} {x : ℕ}
    (hx : x ∈ spanList bs [0]) (hne : x ≠ 0) :
    x ∈ (spanList bs [0]).tail! := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlen := spanList_length bs
  have h0 : idx ≠ 0 := by
    intro hz; subst hz
    have hget := spanList_getElem bs 0 (Nat.two_pow_pos _)
    have hx0 : xorList bs 0 0 = 0 := by cases bs <;> rfl
    rw [hx0] at hget; exact hne hget
  have hne_nil : spanList bs [0] ≠ [] := by
    intro h; rw [h] at hlen; have := Nat.two_pow_pos bs.length; simp at hlen; omega
  obtain ⟨a, rest, hsp⟩ := List.exists_cons_of_ne_nil hne_nil
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hidx' : j + 1 < (a :: rest).length := by simpa [hsp] using hidx
  have hj_lt : j < rest.length := by simpa using hidx'
  have hget_eq : (spanList bs [0])[j + 1]'hidx = rest[j]'hj_lt := by simp [hsp]
  rw [hget_eq, hsp, List.tail!_cons]
  exact List.getElem_mem hj_lt

private theorem nat_xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem nat_xor_cancel_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem nat_xor_eq_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b :=
  ⟨fun h => by rw [← nat_xor_cancel_right a b, h, Nat.zero_xor], fun h => by subst h; exact Nat.xor_self a⟩

theorem triple_min_two {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) :
    ∃ x y, (x = u ∨ x = v ∨ x = u ^^^ v) ∧ (y = u ∨ y = v ∨ y = u ^^^ v) ∧
      0 < x ∧ x < y ∧ y < x ^^^ y := by
  set w := u ^^^ v
  have hw : 0 < w := by
    by_contra h0; have hw0 : u ^^^ v = 0 := by omega
    exact huv (nat_xor_eq_zero_iff.mp hw0)
  have huw : u ≠ w := fun h => by
    have : v = 0 := by rw [← nat_xor_cancel_left u v, show u ^^^ v = w from rfl, ← h, Nat.xor_self]
    omega
  have hvw : v ≠ w := fun h => by
    have : u = 0 := by rw [← nat_xor_cancel_right u v, show u ^^^ v = w from rfl, ← h, Nat.xor_self]
    omega
  by_cases h1 : u < v
  · by_cases h2 : v < w
    · exact ⟨u, v, Or.inl rfl, Or.inr (Or.inl rfl), hu, h1, h2⟩
    · by_cases h3 : u < w
      · exact ⟨u, w, Or.inl rfl, Or.inr (Or.inr rfl), hu, h3, by
          have : u ^^^ w = v := nat_xor_cancel_left u v
          rw [this]; omega⟩
      · exact ⟨w, u, Or.inr (Or.inr rfl), Or.inl rfl, hw, by omega, by
          have : w ^^^ u = v := by rw [Nat.xor_comm]; exact nat_xor_cancel_left u v
          rw [this]; exact h1⟩
  · by_cases h2 : u < w
    · exact ⟨v, u, Or.inr (Or.inl rfl), Or.inl rfl, hv, by omega, by rwa [Nat.xor_comm]⟩
    · by_cases h3 : v < w
      · exact ⟨v, w, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), hv, h3, by
          have : v ^^^ w = u := by rw [Nat.xor_comm]; exact nat_xor_cancel_right u v
          rw [this]; omega⟩
      · exact ⟨w, v, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hw, by omega, by
          have : w ^^^ v = u := nat_xor_cancel_right u v
          rw [this]; omega⟩

theorem buildTrieAGoA2_sound (hasCommon : Bool) {L : Nat} (limM a1 : Nat) (qTTs : List Nat) (hLen : qTTs.length = L) :
    ∀ (fuel a2 : Nat) (tIn tOut : SigTrie),
      tIn.HasDepth L →
      buildTrieAGoA2 hasCommon limM a1 qTTs fuel a2 tIn = some tOut →
      tOut.HasDepth L ∧
      (∀ bs p, p ∈ tIn.lookup bs → p ∈ tOut.lookup bs) ∧
      (∀ y, a2 ≤ y → y < limM → y < a2 + fuel → y < a1 ^^^ y →
        let bits := qTTs.map (·.testBit y)
        (bits.all (· == false) = true ∧ hasCommon = true ∧ a1 = 1 ∧ y = 2) ∨
        (bits.all (· == false) = false ∧ (a1, y) ∈ tOut.lookup bits))
  | 0, a2, tIn, tOut, hd, h => by
      simp only [buildTrieAGoA2, Option.some.injEq] at h; subst h
      exact ⟨hd, fun _ _ hp => hp, fun _ h1 _ h2 => by omega⟩
  | fuel + 1, a2, tIn, tOut, hd, h => by
      unfold buildTrieAGoA2 at h
      by_cases hge : a2 >= limM
      · simp only [hge, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨hd, fun _ _ hp => hp, fun _ h1 h2 => by omega⟩
      · simp only [hge, ↓reduceIte] at h
        by_cases hlt : a2 < (a1 ^^^ a2)
        · simp only [hlt, ↓reduceIte] at h
          set bits := qTTs.map (·.testBit a2)
          have hblen : bits.length = L := by simp [bits, hLen]
          by_cases hzero : bits.all (· == false) = true
          · simp only [hzero, ↓reduceIte] at h
            by_cases hspec : (hasCommon && (a1 == 1) && (a2 == 2)) = true
            · simp only [hspec, ↓reduceIte] at h
              obtain ⟨hdOut, hmono, hrec⟩ := buildTrieAGoA2_sound hasCommon limM a1 qTTs hLen fuel (a2 + 1) tIn tOut hd h
              refine ⟨hdOut, hmono, fun y hy1 hy2 hy3 hy4 => ?_⟩
              by_cases hya : y = a2
              · subst hya
                simp only [Bool.and_eq_true, beq_iff_eq] at hspec
                exact Or.inl ⟨hzero, hspec.1.1, hspec.1.2, hspec.2⟩
              · exact hrec y (by omega) hy2 (by omega) hy4
            · have hspec_f : (hasCommon && (a1 == 1) && (a2 == 2)) = false := Bool.eq_false_iff.mpr hspec
              simp [hspec_f] at h
          · have hzero_f : bits.all (· == false) = false := Bool.eq_false_iff.mpr hzero
            simp only [hzero_f, Bool.false_eq_true, ↓reduceIte] at h
            have hd' : (tIn.insert bits (a1, a2)).HasDepth L := by
              rw [← hblen]; exact SigTrie.insert_hasDepth bits (a1, a2) tIn (hblen ▸ hd)
            obtain ⟨hdOut, hmono, hrec⟩ :=
              buildTrieAGoA2_sound hasCommon limM a1 qTTs hLen fuel (a2 + 1) (tIn.insert bits (a1, a2)) tOut hd' h
            refine ⟨hdOut, fun bs p hp => hmono bs p (SigTrie.mem_lookup_insert_mono bits bs (a1, a2) p tIn (hblen ▸ hd) hp),
              fun y hy1 hy2 hy3 hy4 => ?_⟩
            by_cases hya : y = a2
            · subst hya
              exact Or.inr ⟨hzero_f, hmono bits (a1, y) (SigTrie.mem_lookup_insert_self bits (a1, y) tIn (hblen ▸ hd))⟩
            · exact hrec y (by omega) hy2 (by omega) hy4
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨hdOut, hmono, hrec⟩ := buildTrieAGoA2_sound hasCommon limM a1 qTTs hLen fuel (a2 + 1) tIn tOut hd h
          refine ⟨hdOut, hmono, fun y hy1 hy2 hy3 hy4 => ?_⟩
          by_cases hya : y = a2
          · subst hya; exact absurd hy4 hlt
          · exact hrec y (by omega) hy2 (by omega) hy4

theorem buildTrieA_sound (hasCommon : Bool) (limM L : Nat) :
    ∀ (a1 : Nat) (rows : List (List Nat)) (tIn tOut : SigTrie),
      (∀ r ∈ rows, r.length = L) →
      tIn.HasDepth L →
      buildTrieA hasCommon limM a1 rows tIn = some tOut →
      tOut.HasDepth L ∧
      (∀ bs p, p ∈ tIn.lookup bs → p ∈ tOut.lookup bs) ∧
      (∀ x y, a1 ≤ x → 0 < x → x < limM → (hxlen : x - a1 < rows.length) →
        x < y → y < limM → y < x ^^^ y →
        let bits := (rows[x - a1]'hxlen).map (·.testBit y)
        (bits.all (· == false) = true ∧ hasCommon = true ∧ x = 1 ∧ y = 2) ∨
        (bits.all (· == false) = false ∧ (x, y) ∈ tOut.lookup bits))
  | _, [], tIn, tOut, _, hd, h => by
      simp only [buildTrieA, Option.some.injEq] at h; subst h
      exact ⟨hd, fun _ _ hp => hp, fun _ _ _ _ _ hlt => by simp at hlt⟩
  | a1, qTTs :: rest, tIn, tOut, hrows, hd, h => by
      unfold buildTrieA at h
      have hqLen : qTTs.length = L := hrows qTTs (by simp)
      have hrest : ∀ r ∈ rest, r.length = L := fun r hr => hrows r (by simp [hr])
      by_cases ha0 : a1 = 0
      · subst ha0
        simp only [beq_self_eq_true, ↓reduceIte] at h
        obtain ⟨hdOut, hmono, hrec⟩ := buildTrieA_sound hasCommon limM L 1 rest tIn tOut hrest hd h
        refine ⟨hdOut, hmono, fun x y hx1 hxpos hxlim hxlen hxy hy1 hy2 => ?_⟩
        have hrec' := hrec x y (by omega) hxpos hxlim (by simp at hxlen; omega) hxy hy1 hy2
        have hidx : (qTTs :: rest)[x - 0]'hxlen = rest[x - 1]'(by simp at hxlen; omega) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
          simp
        dsimp only
        rw [hidx]; exact hrec'
      · simp only [beq_iff_eq, ha0, ↓reduceIte] at h
        by_cases hge : a1 >= limM
        · simp only [hge, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ⟨hd, fun _ _ hp => hp, fun x _ hx1 _ hxlim => by omega⟩
        · simp only [hge, ↓reduceIte] at h
          match hm : buildTrieAGoA2 hasCommon limM a1 qTTs limM (a1 + 1) tIn with
          | none => rw [hm] at h; simp at h
          | some tMid =>
              rw [hm] at h
              obtain ⟨hdMid, hmonoMid, hA2⟩ :=
                buildTrieAGoA2_sound hasCommon limM a1 qTTs hqLen limM (a1 + 1) tIn tMid hd hm
              obtain ⟨hdOut, hmonoOut, hrec⟩ :=
                buildTrieA_sound hasCommon limM L (a1 + 1) rest tMid tOut hrest hdMid h
              refine ⟨hdOut, fun bs p hp => hmonoOut bs p (hmonoMid bs p hp),
                fun x y hx1 hxpos hxlim hxlen hxy hy1 hy2 => ?_⟩
              by_cases hxa : x = a1
              · subst hxa
                have hget : (qTTs :: rest)[x - x]'hxlen = qTTs := by simp
                have hres := hA2 y (by omega) hy1 (by omega) hy2
                dsimp only; rw [hget]
                rcases hres with h1 | ⟨h2, hmem⟩
                · exact Or.inl h1
                · exact Or.inr ⟨h2, hmonoOut _ _ hmem⟩
              · have hrec' := hrec x y (by omega) hxpos hxlim (by simp at hxlen; omega) hxy hy1 hy2
                have hget : (qTTs :: rest)[x - a1]'hxlen = rest[x - (a1 + 1)]'(by simp at hxlen; omega) := by
                  have hsub : x - a1 = (x - (a1 + 1)) + 1 := by omega
                  simp [hsub]
                dsimp only; rw [hget]; exact hrec'

theorem scanTrieX_sound (kDim limM limK allOnesK maskOutQstar : Nat) (trieA : SigTrie)
    (pairHit : Nat → Nat → Nat → Nat → Bool)
    (hLimK : limK = 1 <<< kDim) (hAll : allOnesK = (1 <<< limK) - 1)
    (hMaskOut : maskOutQstar = allOnesK ^^^ ((1 <<< limM) - 1)) :
    ∀ (x0 : Nat) (rows : List (List Nat)),
      (∀ r ∈ rows, trieA.HasDepth r.length) →
      scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit x0 rows = true →
      ∀ x y, x0 ≤ x → 0 < x → x < y → y < limK → limM ≤ y → y < x ^^^ y →
        (hxlen : x - x0 < rows.length) →
        ∀ p ∈ trieA.lookup ((rows[x - x0]'hxlen).map (·.testBit y)),
          pairHit p.1 p.2 x y = true
  | _, [], _, _, _, _, _, _, _, _, _, _, hxlen, _, _ => by simp at hxlen
  | x0, qTTs :: rest, hdp, hchk, x, y, hx0, hxpos, hxy, hylim, hyM, hyxor, hxlen, p, hp => by
      unfold scanTrieX at hchk
      have hdpRest : ∀ r ∈ rest, trieA.HasDepth r.length := fun r hr => hdp r (by simp [hr])
      by_cases h0 : x0 = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte] at hchk
        have hidx : (qTTs :: rest)[x - 0]'hxlen = rest[x - 1]'(by simp at hxlen; omega) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0); simp
        exact scanTrieX_sound kDim limM limK allOnesK maskOutQstar trieA pairHit hLimK hAll hMaskOut
          1 rest hdpRest hchk x y (by omega) hxpos hxy hylim hyM hyxor (by simp at hxlen; omega) p (hidx ▸ hp)
      · simp only [beq_iff_eq, h0, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases hxx : x = x0
        · subst hxx
          have hget : (qTTs :: rest)[x - x]'hxlen = qTTs := by simp
          rw [hget] at hp
          set maskX := (allOnesK ^^^ ((1 <<< (x + 1)) - 1)) &&&
                       (allOnesK ^^^ bitTT kDim (msbNat kDim x)) &&&
                       maskOutQstar
          have hmask_y : maskX.testBit y = true := by
            have hall_y : allOnesK.testBit y = true := by
              rw [hAll, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hylim
            have hgt_x : ((1 <<< (x + 1)) - 1).testBit y = false := by
              rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
            have hxlim : x < 2 ^ kDim := by rw [hLimK, Nat.shiftLeft_eq, Nat.one_mul] at hylim; omega
            have hylim2 : y < 2 ^ kDim := by rw [hLimK, Nat.shiftLeft_eq, Nat.one_mul] at hylim; exact hylim
            have hmsb_lt : msbNat kDim x < kDim := (msbNat_spec kDim x hxpos hxlim).1
            have hmsb_f : (bitTT kDim (msbNat kDim x)).testBit y = false := by
              rw [bitTT_testBit hmsb_lt hylim2]
              exact msbNat_lt_xor_false hxpos hxlim hyxor
            have hout_y : maskOutQstar.testBit y = true := by
              rw [hMaskOut, Nat.testBit_xor, hall_y, Nat.shiftLeft_eq, Nat.one_mul,
                  Nat.testBit_two_pow_sub_one, decide_eq_false (by omega)]; rfl
            simp [maskX, Nat.testBit_and, Nat.testBit_xor, hall_y, hgt_x, hmsb_f, hout_y]
          exact SigTrie.checkHits_sound limK allOnesK x pairHit hAll trieA qTTs maskX
            (hdp qTTs (by simp)) hchk.1 y hylim hmask_y p hp
        · have hget : (qTTs :: rest)[x - x0]'hxlen = rest[x - (x0 + 1)]'(by simp at hxlen; omega) := by
            have hsub : x - x0 = (x - (x0 + 1)) + 1 := by omega
            simp [hsub]
          exact scanTrieX_sound kDim limM limK allOnesK maskOutQstar trieA pairHit hLimK hAll hMaskOut
            (x0 + 1) rest hdpRest hchk.2 x y (by omega) hxpos hxy hylim hyM hyxor (by simp at hxlen; omega) p (hget ▸ hp)

theorem checkTFLoop_sound (qtrapDual : List Nat) :
    ∀ (rows : List (List Nat)) (wits : List (List Nat)),
      checkTFLoop qtrapDual rows wits = true →
      ∀ idx (hidx : idx < rows.length), ∀ H ∈ qtrapDual,
        ∃ w, xorList (rows[idx]'hidx) w 0 = H
  | [], [], _, idx, hidx => by simp at hidx
  | r :: rs, w :: ws, h, idx, hidx => by
      simp only [checkTFLoop, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      cases idx with
      | zero =>
          intro H hH
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hH
          have hpair : (qtrapDual[j], w[j]'(by omega)) ∈ qtrapDual.zip w :=
            List.mem_iff_getElem.mpr ⟨j, by simp [h.1.1, hj], by simp⟩
          exact ⟨w[j]'(by omega), h.1.2 _ hpair⟩
      | succ idx' =>
          exact checkTFLoop_sound qtrapDual rs ws h.2 idx' (by simpa using hidx)
  | [], _ :: _, h, _, _ => by simp [checkTFLoop] at h
  | _ :: _, [], h, _, _ => by simp [checkTFLoop] at h

theorem checkQpLoop_sound (d mDim limD limK maskD shQp : Nat)
    (ker0Rows triples3 qtP : List Nat) (qstarP_diags : List (Nat × Nat)) (allLpsBST : NatBST) :
    ∀ (ss : List Nat)
      (es : List (List Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List (Nat × Nat × Nat × List Nat))),
      checkQpLoop d mDim limD limK maskD shQp ker0Rows triples3 qtP qstarP_diags allLpsBST ss es = true →
      ∀ idx (hidx : idx < ss.length),
        ∃ (e : List Nat × List Nat × List Nat × List Nat × List Nat × List Nat × List (Nat × Nat × Nat × List Nat)),
          let (uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits) := e
          let Sqp := ss[idx]'hidx
          let combRows := (ker0Rows.zip triples3).map fun (kr, tri) => kr ||| (d3RowPacked Sqp tri <<< shQp)
          (uBasis.all (· < limD) = true) ∧
          (checkRrefDual d uBasis uPivs uDual uFrees uFCombs = true) ∧
          (uDual.length = uWits.length) ∧
          ((uDual.zip uWits).all (fun (u, w) => xorList combRows w 0 == (u <<< shQp)) = true) ∧
          ((spanList uBasis [0]).tail!.all (fun lp =>
            if lp == 0 then true else
            allLpsBST.mem lp &&
            match redWits.find? (fun rw => rw.1 == lp) with
            | none => false
            | some (_, qtRed, wRed, mRed) =>
                qtRed < limK && wRed < limD && mRed.length == mDim && mRed.all (· < limD) &&
                let Sqt := xorList qtP qtRed 0
                let mPairs := (qstarP_diags.zip mRed).filter (fun (_, mj) => mj != 0)
                let okDeg3 := allPairsBound d fun a b =>
                  let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b)
                              (row3QL maskD Sqp lp a b)
                  (w3 >>> (b + 1)) == 0
                let d2Init := deg2QLMat d maskD Sqp lp ^^^ Sqt ^^^ wedgePacked d lp wRed
                let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
                  acc ^^^ deg2QLMat d maskD Sj mj ^^^ wedgePacked d mj dj) d2Init
                okDeg3 && d2Tot == 0) = true)
  | [], [], _, idx, hidx => by simp at hidx
  | Sqp :: ss, (uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits) :: es, h, idx, hidx => by
      simp only [checkQpLoop, Bool.and_eq_true] at h
      cases idx with
      | zero =>
          exact ⟨(uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits),
            h.1.1.1.1.1, h.1.1.1.1.2, beq_iff_eq.mp h.1.1.1.2, h.1.1.2, h.1.2⟩
      | succ idx' =>
          exact checkQpLoop_sound d mDim limD limK maskD shQp ker0Rows triples3 qtP qstarP_diags allLpsBST
            ss es h.2 idx' (by simpa using hidx)
  | [], _ :: _, h, _, _ => by simp [checkQpLoop] at h
  | _ :: _, [], h, _, _ => by simp [checkQpLoop] at h

def certQstarP (c : Tier1Cert) : List Nat :=
  (c.rk2Basis.map (·.1)).map (fun m => xorList c.basisS m 0)

def certQprimeP (c : Tier1Cert) : List Nat :=
  c.qprimeBasis.map (fun m => xorList c.basisS m 0)

def certQtP (c : Tier1Cert) : List Nat :=
  certQstarP c ++ certQprimeP c

def certQstarDiags (c : Tier1Cert) : List Nat :=
  c.rk2Basis.map (fun (_, aj, bj) => aj &&& bj)

def certQstarSpace (c : Tier1Cert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔
    Submodule.span (ZMod 2) (Set.range fun j : Fin (certQstarP c).length =>
      quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'j.isLt)))

def certQtrapSpace (c : Tier1Cert) : Submodule (ZMod 2) (F2Fun c.d) :=
  affineSubspace c.d ⊔
    Submodule.span (ZMod 2) (Set.range fun j : Fin (certQtP c).length =>
      quadFunOfAlt (natToAltMat c.d ((certQtP c)[j.val]'j.isLt)))

def certQTilde (c : Tier1Cert) (idx : Nat) : F2Fun c.d :=
  quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) idx 0)) +
  linForm (natToVec c.d (xorList (certQstarDiags c) (idx &&& ((1 <<< c.rk2Basis.length) - 1)) 0))

theorem certQTilde_zero (c : Tier1Cert) : certQTilde c 0 = 0 := by
  unfold certQTilde
  have h1 : xorList (certQtP c) 0 0 = 0 := by cases certQtP c <;> rfl
  have h2 : xorList (certQstarDiags c) (0 &&& ((1 <<< c.rk2Basis.length) - 1)) 0 = 0 := by
    simp only [Nat.zero_and]; cases certQstarDiags c <;> rfl
  rw [h1, h2, natToAltMat_zero, quadFunOfAlt_zero, natToVec_zero, linForm_zero, add_zero]

private theorem nat_xor_and_distrib_right (a b m : ℕ) :
    (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> cases m.testBit k <;> rfl

theorem certQTilde_xor (c : Tier1Cert) (i₁ i₂ : Nat) :
    certQTilde c (i₁ ^^^ i₂) = certQTilde c i₁ + certQTilde c i₂ := by
  unfold certQTilde
  rw [nat_xor_and_distrib_right, xorList_xor, xorList_xor, natToAltMat_xor, quadFunOfAlt_add,
      natToVec_xor, linForm_add]
  ring

theorem linForm_mem_polySubspace_one {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w ∈ polySubspace d 1 :=
  polySubspace_one_eq_affineSubspace d ▸ linForm_mem_affineSubspace w

theorem polySubspace_mul_mem_of_le {d a b k : ℕ} {f g : F2Fun d}
    (hf : f ∈ polySubspace d a) (hg : g ∈ polySubspace d b) (hab : a + b ≤ k) :
    f * g ∈ polySubspace d k :=
  polySubspace_mono hab (polySubspace_mul_mem hf hg)

theorem certQTilde_mem_polySubspace (c : Tier1Cert) (idx : Nat) :
    certQTilde c idx ∈ polySubspace c.d 2 :=
  Submodule.add_mem _ (quadFunOfAlt_mem_polySubspace _)
    (polySubspace_mono (by omega : 1 ≤ 2) (linForm_mem_polySubspace_one _))

theorem quadFunOfAlt_xorList_mem_span {d : ℕ} (xs : List Nat) (idx : Nat) :
    quadFunOfAlt (natToAltMat d (xorList xs idx 0)) ∈
    Submodule.span (ZMod 2) (Set.range fun j : Fin xs.length =>
      quadFunOfAlt (natToAltMat d (xs[j.val]'j.isLt))) := by
  rw [natToAltMat_xorList]
  let Q : Matrix (Fin d) (Fin d) (ZMod 2) →ₗ[ZMod 2] F2Fun d :=
    { toFun := quadFunOfAlt, map_add' := quadFunOfAlt_add, map_smul' := quadFunOfAlt_smul }
  change Q (∑ i : Fin xs.length, _) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem certQTilde_mem_qtrap (c : Tier1Cert) (idx : Nat) :
    certQTilde c idx ∈ certQtrapSpace c :=
  Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span _ _))
    (Submodule.mem_sup_left (linForm_mem_affineSubspace _))

theorem certQTilde_mem_qstar (c : Tier1Cert) {idx : Nat} (hidx : idx < 2 ^ c.rk2Basis.length) :
    certQTilde c idx ∈ certQstarSpace c := by
  unfold certQTilde
  have hsh0 : idx >>> (certQstarP c).length = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
    rw [hlen]; exact Nat.div_eq_of_lt hidx
  have hqt : xorList (certQtP c) idx 0 = xorList (certQstarP c) idx 0 := by
    rw [certQtP, xorList_append, hsh0]
    have h0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
    rw [h0, Nat.xor_zero]
  rw [hqt]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span _ _))
    (Submodule.mem_sup_left (linForm_mem_affineSubspace _))

theorem certQTilde_j_eq (c : Tier1Cert) (j : Fin c.rk2Basis.length) :
    certQTilde c (1 <<< j.val) =
    quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'(by simp [certQstarP]))) +
    linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by simp [certQstarDiags]))) := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  have hj_q : j.val < (certQstarP c).length := by rw [hqlen]; exact j.isLt
  have hj_d : j.val < (certQstarDiags c).length := by rw [hdlen]; exact j.isLt
  have hj_qt : j.val < (certQtP c).length := by simp [certQtP, hqlen]; omega
  have hqt_j : (certQtP c)[j.val]'hj_qt = (certQstarP c)[j.val]'hj_q := by
    simp [certQtP, List.getElem_append_left hj_q]
  have hmask_j : (1 <<< j.val) &&& ((1 <<< c.rk2Basis.length) - 1) = 1 <<< j.val := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hjk : j.val = k
    · subst hjk; simp [j.isLt]
    · simp [hjk]
  unfold certQTilde
  rw [xorList_two_pow _ j.val hj_qt, hqt_j, hmask_j, xorList_two_pow _ j.val hj_d]

theorem certQTilde_two_pow_rk2 (c : Tier1Cert) (hd : c.d ≤ 16)
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (j : Fin c.rk2Basis.length) :
    certQTilde c (1 <<< j.val) =
    linForm (natToVec c.d (c.rk2Basis[j.val]'j.isLt).2.1) *
    linForm (natToVec c.d (c.rk2Basis[j.val]'j.isLt).2.2) := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hj_q : j.val < (certQstarP c).length := by rw [hqlen]; exact j.isLt
  have hj_d : j.val < (certQstarDiags c).length := by simp [certQstarDiags]
  have hpair : (c.rk2Basis[j.val]'j.isLt, (certQstarP c)[j.val]'hj_q) ∈
      c.rk2Basis.zip (certQstarP c) :=
    List.mem_iff_getElem.mpr ⟨j.val, by simp [hqlen, j.isLt], by simp⟩
  have hok := List.all_eq_true.mp hokRk2 _ hpair
  rcases hrel : c.rk2Basis[j.val]'j.isLt with ⟨cj, aj, bj⟩
  rw [hrel] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
  rcases hok with ⟨⟨⟨_, haj⟩, hbj⟩, hSj⟩
  have hdiag_j : (certQstarDiags c)[j.val]'hj_d = aj &&& bj := by
    simp [certQstarDiags, hrel]
  rw [certQTilde_j_eq c j, hSj, hdiag_j, natToAltMat_wedgePacked hd haj hbj,
      ← hadamardVec_natToVec, ← linForm_mul_linForm_eq]

theorem certQTilde_split (c : Tier1Cert) (idx : Nat) :
    certQTilde c idx =
    (∑ j : Fin c.rk2Basis.length, if idx.testBit j.val then certQTilde c (1 <<< j.val) else 0) +
    quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) (idx >>> c.rk2Basis.length) 0)) := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  let Q : Matrix (Fin c.d) (Fin c.d) (ZMod 2) →ₗ[ZMod 2] F2Fun c.d :=
    { toFun := quadFunOfAlt, map_add' := quadFunOfAlt_add, map_smul' := quadFunOfAlt_smul }
  let L : (Fin c.d → ZMod 2) →ₗ[ZMod 2] F2Fun c.d :=
    { toFun := linForm, map_add' := linForm_add, map_smul' := linForm_smul }
  have hsum_q : quadFunOfAlt (natToAltMat c.d (xorList (certQstarP c) idx 0)) =
      ∑ j : Fin c.rk2Basis.length,
        if idx.testBit j.val then quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'(by rw [hqlen]; exact j.isLt))) else 0 := by
    rw [natToAltMat_xorList]
    change Q _ = _
    rw [map_sum, ← Equiv.sum_comp (finCongr hqlen).symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    simp only [finCongr_symm_apply, Fin.val_cast]
    split_ifs with h <;> simp [Q, h]
  have hsum_d : linForm (natToVec c.d (xorList (certQstarDiags c) (idx &&& ((1 <<< c.rk2Basis.length) - 1)) 0)) =
      ∑ j : Fin c.rk2Basis.length,
        if idx.testBit j.val then linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by rw [hdlen]; exact j.isLt))) else 0 := by
    rw [show ((1 <<< c.rk2Basis.length) - 1) = ((1 <<< (certQstarDiags c).length) - 1) by rw [hdlen],
        xorList_and_mask, natToVec_xorList]
    change L _ = _
    rw [map_sum, ← Equiv.sum_comp (finCongr hdlen).symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    simp only [finCongr_symm_apply, Fin.val_cast]
    split_ifs with h <;> simp [L, h]
  unfold certQTilde
  rw [certQtP, xorList_append, hqlen, natToAltMat_xor, quadFunOfAlt_add, hsum_q, hsum_d,
      add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact (certQTilde_j_eq c j).symm
  · simp

private theorem rk2_common_of_match : ∀ (rks : List (Nat × Nat × Nat)),
    (match rks with | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1 | _ => false) = true →
    ∃ (h2 : 2 ≤ rks.length), (rks[0]'(by omega)).2.1 = (rks[1]'(by omega)).2.1
  | (_, a0, _) :: (_, a1, _) :: _, h => ⟨by simp, beq_iff_eq.mp h⟩
  | [], h => by simp at h
  | [_], h => by simp at h

theorem certQTilde_common_mul (c : Tier1Cert) (hd : c.d ≤ 16)
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hCommon : c.hasCommon = true)
    (hokCommon : (!c.hasCommon || match c.rk2Basis with
      | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
      | _ => false) = true) :
    ∃ (h2 : 2 ≤ c.rk2Basis.length),
      let b1 := (c.rk2Basis[1]'(by omega)).2.2
      certQTilde c 1 * certQTilde c 2 = certQTilde c 1 * linForm (natToVec c.d b1) ∧
      ∀ r1 r4, 1 ≤ r1 → r1 ≤ 3 → 1 ≤ r4 → r4 ≤ 3 → r1 ≠ r4 →
        ∃ v ∈ certQtrapSpace c,
          certQTilde c r1 * certQTilde c r4 = certQTilde c 1 * linForm (natToVec c.d b1) + v := by
  rw [hCommon] at hokCommon
  simp only [Bool.not_true, Bool.false_or] at hokCommon
  obtain ⟨hlen2, ha_eq⟩ := rk2_common_of_match c.rk2Basis hokCommon
  have h12 : certQTilde c 1 * certQTilde c 2 =
      certQTilde c 1 * linForm (natToVec c.d (c.rk2Basis[1]'(by omega)).2.2) := by
    have hq1 := certQTilde_two_pow_rk2 c hd hokRk2 ⟨0, by omega⟩
    have hq2 := certQTilde_two_pow_rk2 c hd hokRk2 ⟨1, by omega⟩
    change certQTilde c 1 = _ at hq1
    change certQTilde c 2 = _ at hq2
    rw [← ha_eq] at hq2
    rw [hq1, hq2]
    have hsq : linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
        linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) =
        linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) := f2fun_mul_self _
    calc (linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
            linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.2)) *
          (linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
            linForm (natToVec c.d (c.rk2Basis[1]'(by omega)).2.2))
        = (linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
            linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1)) *
          linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.2) *
          linForm (natToVec c.d (c.rk2Basis[1]'(by omega)).2.2) := by ring
      _ = linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.1) *
          linForm (natToVec c.d (c.rk2Basis[0]'(by omega)).2.2) *
          linForm (natToVec c.d (c.rk2Basis[1]'(by omega)).2.2) := by rw [hsq]
  refine ⟨hlen2, h12, ?_⟩
  have h3 : certQTilde c 3 = certQTilde c 1 + certQTilde c 2 := by
    rw [show (3 : Nat) = 1 ^^^ 2 from rfl, certQTilde_xor]
  intro r1 r4 hr1a hr1b hr4a hr4b hne
  have hr1 : r1 = 1 ∨ r1 = 2 ∨ r1 = 3 := by omega
  have hr4 : r4 = 1 ∨ r4 = 2 ∨ r4 = 3 := by omega
  rcases hr1 with rfl | rfl | rfl <;> rcases hr4 with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨0, Submodule.zero_mem _, by rw [h12, add_zero]⟩
  · refine ⟨certQTilde c 1, certQTilde_mem_qtrap c 1, ?_⟩
    rw [h3, mul_add, f2fun_mul_self, h12, add_comm]
  · exact ⟨0, Submodule.zero_mem _, by rw [mul_comm, h12, add_zero]⟩
  · exact absurd rfl hne
  · refine ⟨certQTilde c 2, certQTilde_mem_qtrap c 2, ?_⟩
    rw [h3, mul_add, mul_comm (certQTilde c 2) (certQTilde c 1), f2fun_mul_self, h12]
  · refine ⟨certQTilde c 1, certQTilde_mem_qtrap c 1, ?_⟩
    rw [h3, add_mul, f2fun_mul_self, mul_comm (certQTilde c 2), h12, add_comm]
  · refine ⟨certQTilde c 2, certQTilde_mem_qtrap c 2, ?_⟩
    rw [h3, add_mul, f2fun_mul_self, h12]
  · exact absurd rfl hne

theorem plane_change_mod_qtrap (c : Tier1Cert) (p1 p2 q1 q2 : Nat)
    (hne : q1 ≠ q2)
    (h1 : q1 = p1 ∨ q1 = p2 ∨ q1 = p1 ^^^ p2)
    (h2 : q2 = p1 ∨ q2 = p2 ∨ q2 = p1 ^^^ p2)
    (l1 l2 : Fin c.d → ZMod 2) :
    ∃ (l1' l2' : Fin c.d → ZMod 2) (v : F2Fun c.d),
      v ∈ certQtrapSpace c ∧
      (certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2) =
      (certQTilde c q1 + linForm l1') * (certQTilde c q2 + linForm l2') + v := by
  have hmem : ∀ idx (l : Fin c.d → ZMod 2), certQTilde c idx + linForm l ∈ certQtrapSpace c :=
    fun idx l => Submodule.add_mem _ (certQTilde_mem_qtrap c idx) (Submodule.mem_sup_left (linForm_mem_affineSubspace l))
  have hshear : ∀ (X Y : F2Fun c.d), X * Y = X * (X + Y) + X := fun X Y => by
    rw [mul_add, f2fun_mul_self, add_comm X (X * Y), add_assoc, f2fun_add_self, add_zero]
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]; exact ⟨l1, l2, 0, Submodule.zero_mem _, by rw [add_zero]⟩
  · rw [h1, h2]
    refine ⟨l1, l1 + l2, certQTilde c p1 + linForm l1, hmem p1 l1, ?_⟩
    rw [certQTilde_xor, linForm_add]
    have hs := hshear (certQTilde c p1 + linForm l1) (certQTilde c p2 + linForm l2)
    convert hs using 2; ring
  · rw [h1, h2]; exact ⟨l2, l1, 0, Submodule.zero_mem _, by rw [add_zero, mul_comm]⟩
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]
    refine ⟨l2, l1 + l2, certQTilde c p2 + linForm l2, hmem p2 l2, ?_⟩
    rw [certQTilde_xor, linForm_add]
    have hs := hshear (certQTilde c p2 + linForm l2) (certQTilde c p1 + linForm l1)
    rw [mul_comm (certQTilde c p1 + linForm l1)]
    convert hs using 2; ring
  · rw [h1, h2]
    refine ⟨l1 + l2, l1, certQTilde c p1 + linForm l1, hmem p1 l1, ?_⟩
    rw [certQTilde_xor, linForm_add, mul_comm (certQTilde c p1 + certQTilde c p2 + (linForm l1 + linForm l2))]
    have hs := hshear (certQTilde c p1 + linForm l1) (certQTilde c p2 + linForm l2)
    convert hs using 2; ring
  · rw [h1, h2]
    refine ⟨l1 + l2, l2, certQTilde c p2 + linForm l2, hmem p2 l2, ?_⟩
    rw [certQTilde_xor, linForm_add, mul_comm (certQTilde c p1 + certQTilde c p2 + (linForm l1 + linForm l2)),
        mul_comm (certQTilde c p1 + linForm l1)]
    have hs := hshear (certQTilde c p2 + linForm l2) (certQTilde c p1 + linForm l1)
    convert hs using 2; ring
  · exact absurd (h1.trans h2.symm) hne

theorem plane_normalize_mod_qtrap (c : Tier1Cert) {lim : Nat} {k : Nat} (hlim : lim = 2 ^ k)
    (p1 p2 : Nat) (hp1 : p1 < lim) (hp2 : p2 < lim) (l1 l2 : Fin c.d → ZMod 2) :
    ∃ (q1 q2 : Nat) (l1' l2' : Fin c.d → ZMod 2) (v : F2Fun c.d),
      q1 < lim ∧ q2 < lim ∧
      ((q1 = 0 ∧ (p1 ≠ 0 ∨ p2 ≠ 0 → 0 < q2)) ∨ (0 < q1 ∧ q1 < q2 ∧ q2 < q1 ^^^ q2)) ∧
      v ∈ certQtrapSpace c ∧
      (certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2) =
      (certQTilde c q1 + linForm l1') * (certQTilde c q2 + linForm l2') + v := by
  by_cases h1 : p1 = 0
  · subst h1
    exact ⟨0, p2, l1, l2, 0, hp1, hp2, Or.inl ⟨rfl, fun h => by rcases h with h | h <;> omega⟩,
      Submodule.zero_mem _, by rw [add_zero]⟩
  · by_cases h2 : p2 = 0
    · subst h2
      exact ⟨0, p1, l2, l1, 0, hp2, hp1, Or.inl ⟨rfl, fun _ => by omega⟩,
        Submodule.zero_mem _, by rw [add_zero, mul_comm]⟩
    · by_cases heq : p1 = p2
      · subst heq
        refine ⟨0, p1, l1 + l2, l1, certQTilde c p1 + linForm l1, by omega, hp1,
          Or.inl ⟨rfl, fun _ => by omega⟩,
          Submodule.add_mem _ (certQTilde_mem_qtrap c p1) (Submodule.mem_sup_left (linForm_mem_affineSubspace l1)), ?_⟩
        simp only [certQTilde_zero, zero_add, linForm_add]
        have hshear : ∀ (X Y : F2Fun c.d), X * Y = X * (X + Y) + X := fun X Y => by
          rw [mul_add, f2fun_mul_self, add_comm X (X * Y), add_assoc, f2fun_add_self, add_zero]
        rw [hshear (certQTilde c p1 + linForm l1) (certQTilde c p1 + linForm l2),
            mul_comm (linForm l1 + linForm l2)]
        congr 2
        calc (certQTilde c p1 + linForm l1) + (certQTilde c p1 + linForm l2)
            = (certQTilde c p1 + certQTilde c p1) + (linForm l1 + linForm l2) := by ring
          _ = linForm l1 + linForm l2 := by rw [f2fun_add_self, zero_add]
      · obtain ⟨x, y, hx, hy, hxpos, hxy, hyxor⟩ := triple_min_two (by omega : 0 < p1) (by omega : 0 < p2) heq
        have hxlt : x < lim := by
          rcases hx with rfl | rfl | rfl
          · exact hp1
          · exact hp2
          · rw [hlim] at hp1 hp2 ⊢; exact Nat.xor_lt_two_pow hp1 hp2
        have hylt : y < lim := by
          rcases hy with rfl | rfl | rfl
          · exact hp1
          · exact hp2
          · rw [hlim] at hp1 hp2 ⊢; exact Nat.xor_lt_two_pow hp1 hp2
        obtain ⟨l1', l2', v, hv, hprod⟩ := plane_change_mod_qtrap c p1 p2 x y (by omega) hx hy l1 l2
        exact ⟨x, y, l1', l2', v, hxlt, hylt, Or.inr ⟨hxpos, hxy, hyxor⟩, hv, hprod⟩

private theorem deg2QLMat_zero_w (d maskD S : Nat) : deg2QLMat d maskD S 0 = 0 := by
  have hgo : ∀ n, deg2QLMatGo maskD S 0 n 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [deg2QLMatGo, ih]
  exact hgo d

private theorem wedgePacked_zero_u (d v : Nat) : wedgePacked d 0 v = 0 := by
  have hgo : ∀ n, wedgePackedGo 0 v n 0 = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [wedgePackedGo, ih]
  exact hgo d

private theorem row3QL_zero_w (maskD S a b : Nat) : row3QL maskD S 0 a b = 0 := by
  simp [row3QL]

private theorem foldl_xor_testBit_z2 {α : Type*} (f : α → Nat) (k : Nat) :
    ∀ (xs : List α) (init : Nat),
      (if (xs.foldl (fun acc x => acc ^^^ f x) init).testBit k then (1 : ZMod 2) else 0) =
      (if init.testBit k then (1 : ZMod 2) else 0) +
      ∑ j : Fin xs.length, (if (f (xs[j.val]'j.isLt)).testBit k then (1 : ZMod 2) else 0)
  | [], init => by
      change (if init.testBit k then (1 : ZMod 2) else 0) = (if init.testBit k then 1 else 0) + ∑ j : Fin 0, _
      rw [Fin.sum_univ_zero, add_zero]
  | x :: xs, init => by
      change (if (xs.foldl (fun acc y => acc ^^^ f y) (init ^^^ f x)).testBit k then (1 : ZMod 2) else 0) = _
      rw [foldl_xor_testBit_z2 f k xs, Nat.testBit_xor, ite_z2_xor]
      have hsum := Fin.sum_univ_succ (n := xs.length) (fun j : Fin (xs.length + 1) =>
        if (f ((x :: xs)[j.val]'j.isLt)).testBit k then (1 : ZMod 2) else 0)
      change _ = (if init.testBit k then 1 else 0) + ∑ j : Fin (xs.length + 1), _
      rw [hsum]; simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      rw [add_assoc]; rfl

theorem anfCoeffAt_certQTilde_mul_deg4 (c : Tier1Cert) (p q : Nat)
    {a b cc e : Fin c.d} (hab : a.val < b.val) (hbc : b.val < cc.val) (hce : cc.val < e.val) :
    anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (certQTilde c p * certQTilde c q) =
    if (row4QQ ((1 <<< c.d) - 1) (xorList (certQtP c) p 0) (xorList (certQtP c) q 0) a.val b.val cc.val).testBit e.val
      then 1 else 0 := by
  have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
    have h1 : a ≠ b := fun h => by subst h; omega
    have h2 : a ≠ cc := fun h => by subst h; omega
    have h3 : a ≠ e := fun h => by subst h; omega
    have h4 : b ≠ cc := fun h => by subst h; omega
    have h5 : b ≠ e := fun h => by subst h; omega
    have h6 : cc ≠ e := fun h => by subst h; omega
    simp [h1, h2, h3, h4, h5, h6]
  unfold certQTilde
  rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
  have h01 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
      (quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) p 0)) *
       linForm (natToVec c.d (xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mul_mem (quadFunOfAlt_mem_polySubspace _) (linForm_mem_polySubspace_one _))
  have h02 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
      (linForm (natToVec c.d (xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0)) *
       quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) q 0))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (quadFunOfAlt_mem_polySubspace _))
  have h03 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
      (linForm (natToVec c.d (xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0)) *
       linForm (natToVec c.d (xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mono (by omega : 2 ≤ 3)
        (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _)))
  rw [h01, h02, h03, add_zero, add_zero, add_zero, row4QQ_testBit b.isLt cc.isLt e.isLt, deg4Packed_z2 hab hbc hce]

theorem anfCoeffAt_certQTilde_mul_deg3 (c : Tier1Cert) (p q : Nat)
    {a b cc : Fin c.d} (hab : a.val < b.val) (hbc : b.val < cc.val) :
    let maskD := (1 <<< c.d) - 1
    let maskM := (1 <<< c.rk2Basis.length) - 1
    let Sp := xorList (certQtP c) p 0; let dp := xorList (certQstarDiags c) (p &&& maskM) 0
    let Sq := xorList (certQtP c) q 0; let dq := xorList (certQstarDiags c) (q &&& maskM) 0
    anfCoeffAt ({a, b, cc} : Finset (Fin c.d)) (certQTilde c p * certQTilde c q) =
    if (row3QQ maskD Sp Sq a.val b.val ^^^ row3QL maskD Sp dq a.val b.val ^^^
        row3QL maskD Sq dp a.val b.val).testBit cc.val then 1 else 0 := by
  dsimp only
  have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
    have h1 : a ≠ b := fun h => by subst h; omega
    have h2 : a ≠ cc := fun h => by subst h; omega
    have h3 : b ≠ cc := fun h => by subst h; omega
    simp [h1, h2, h3]
  unfold certQTilde
  rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
  have hll0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
      (linForm (natToVec c.d (xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0)) *
       linForm (natToVec c.d (xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _))
  rw [hll0, add_zero, mul_comm (linForm _),
      anfCoeffAt_quad_mul_quad_deg3 _ _ hab hbc,
      anfCoeffAt_quad_mul_lin_deg3 _ _ hab hbc,
      anfCoeffAt_quad_mul_lin_deg3 _ _ hab hbc]
  simp only [Nat.testBit_xor, ite_z2_xor, row3QQ_testBit b.isLt cc.isLt, row3QL_testBit cc.isLt,
    natToAltMat, Matrix.of_apply, natToVec]
  repeat rw [ite_z2_and]
  ring

theorem altMat_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → F2Fun d) :
    altMat (∑ i ∈ s, f i) = ∑ i ∈ s, altMat (f i) :=
  map_sum ({ toFun := altMat, map_add' := altMat_add, map_smul' := altMat_smul } :
    F2Fun d →ₗ[ZMod 2] Matrix (Fin d) (Fin d) (ZMod 2)) f s

private theorem altMat_qtilde_bool_eq (sp sq pa pb qa qb w : Bool) :
    ((if sp then (1 : ZMod 2) else 0) * (if sq then 1 else 0) +
     (if sp then 1 else 0) * ((if qa then 1 else 0) + (if qb then 1 else 0)) +
     (if sq then 1 else 0) * ((if pa then 1 else 0) + (if pb then 1 else 0)) +
     (if w then 1 else 0)) =
    (if xor (xor (xor (sp && sq) (sp && xor qa qb)) (sq && xor pa pb)) w then 1 else 0) := by
  cases sp <;> cases sq <;> cases pa <;> cases pb <;> cases qa <;> cases qb <;> cases w <;> decide

theorem altMat_certQTilde_mul (c : Tier1Cert) (hd : c.d ≤ 16)
    (hqtAlt : ∀ S ∈ certQtP c, IsAltMat (natToAltMat c.d S))
    (hdiagsLt : ∀ x ∈ certQstarDiags c, x < 2 ^ c.d)
    (p q : Nat) {a b : Fin c.d} (hab : a.val < b.val) :
    let maskD := (1 <<< c.d) - 1
    let maskM := (1 <<< c.rk2Basis.length) - 1
    let Sp := xorList (certQtP c) p 0; let dp := xorList (certQstarDiags c) (p &&& maskM) 0
    let Sq := xorList (certQtP c) q 0; let dq := xorList (certQstarDiags c) (q &&& maskM) 0
    altMat (certQTilde c p * certQTilde c q) a b =
    if matBit ((Sp &&& Sq) ^^^ deg2QLMat c.d maskD Sp dq ^^^ deg2QLMat c.d maskD Sq dp ^^^
        wedgePacked c.d dp dq) a.val b.val then 1 else 0 := by
  dsimp only
  unfold certQTilde
  have hSp : IsAltMat (natToAltMat c.d (xorList (certQtP c) p 0)) := isAltMat_xorList hqtAlt p
  have hSq : IsAltMat (natToAltMat c.d (xorList (certQtP c) q 0)) := isAltMat_xorList hqtAlt q
  have hdp_lt : xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0 < 2 ^ c.d :=
    xorList_lt_two_pow _ _ 0 hdiagsLt (Nat.two_pow_pos c.d)
  have hdq_lt : xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0 < 2 ^ c.d :=
    xorList_lt_two_pow _ _ 0 hdiagsLt (Nat.two_pow_pos c.d)
  rw [add_mul, mul_add, mul_add, altMat_add, altMat_add, altMat_add]
  simp only [Matrix.add_apply]
  rw [altMat_quad_mul_quad hSp hSq hab, altMat_quad_mul_lin hSp _ hab,
      mul_comm (linForm _), altMat_quad_mul_lin hSq _ hab,
      altMat_linForm_mul_linForm, ← natToAltMat_wedgePacked hd hdp_lt hdq_lt]
  have hd1 := deg2QLMat_testBit (d := c.d) (S := xorList (certQtP c) p 0)
    (w := xorList (certQstarDiags c) (q &&& ((1 <<< c.rk2Basis.length) - 1)) 0) hd a.isLt b.isLt
  have hd2 := deg2QLMat_testBit (d := c.d) (S := xorList (certQtP c) q 0)
    (w := xorList (certQstarDiags c) (p &&& ((1 <<< c.rk2Basis.length) - 1)) 0) hd a.isLt b.isLt
  unfold matBit at hd1 hd2 ⊢
  simp only [Nat.testBit_xor, Nat.testBit_and, hd1, hd2, natToAltMat, Matrix.of_apply, natToVec, matBit]
  rw [← add_assoc]
  exact altMat_qtilde_bool_eq _ _ _ _ _ _ _

private theorem certQstarDiags_lt (c : Tier1Cert)
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true) :
    ∀ x ∈ certQstarDiags c, x < 2 ^ c.d := by
  intro x hx
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj' : j < c.rk2Basis.length := hdlen ▸ hj
  have hjq : j < (certQstarP c).length := by rw [hqlen]; exact hj'
  have hpair : (c.rk2Basis[j]'hj', (certQstarP c)[j]'hjq) ∈ c.rk2Basis.zip (certQstarP c) :=
    List.mem_iff_getElem.mpr ⟨j, by simp [hqlen, hj'], by simp⟩
  have hok := List.all_eq_true.mp hokRk2 _ hpair
  rcases hrel : c.rk2Basis[j]'hj' with ⟨cj, aj, bj⟩
  rw [hrel] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
  have hget : (certQstarDiags c)[j]'hj = aj &&& bj := by simp [certQstarDiags, hrel]
  rw [hget]; exact lt_of_le_of_lt Nat.and_le_left hok.1.1.2

private theorem foldl_mPairs_row3QL_z2 (c : Tier1Cert) (mVec : List Nat)
    (hmLen : mVec.length = c.rk2Basis.length) (init : Nat)
    {a b cc : Fin c.d} (hab : a.val < b.val) (hbc : b.val < cc.val) :
    let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip mVec).filter (fun (_, mj) => mj != 0)
    (if (mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL ((1 <<< c.d) - 1) Sj mj a.val b.val) init).testBit cc.val
      then (1 : ZMod 2) else 0) =
    (if init.testBit cc.val then (1 : ZMod 2) else 0) +
    ∑ j : Fin c.rk2Basis.length,
      anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
        (certQTilde c (1 <<< j.val) * linForm (natToVec c.d (mVec[j.val]'(by rw [hmLen]; exact j.isLt)))) := by
  dsimp only
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
    have h1 : a ≠ b := fun h => by subst h; omega
    have h2 : a ≠ cc := fun h => by subst h; omega
    have h3 : b ≠ cc := fun h => by subst h; omega
    simp [h1, h2, h3]
  have hfilt := foldl_xor_filter (fun (x : (Nat × Nat) × Nat) => row3QL ((1 <<< c.d) - 1) x.1.1 x.2 a.val b.val)
    (fun (_, mj) => mj != 0) (((certQstarP c).zip (certQstarDiags c)).zip mVec) init
    (fun x _ h => by have hm0 : x.2 = 0 := (by simpa using h); rw [hm0]; exact row3QL_zero_w _ _ _ _)
  rw [hfilt, foldl_xor_testBit_z2]
  congr 1
  have hzlen : (((certQstarP c).zip (certQstarDiags c)).zip mVec).length = c.rk2Basis.length := by
    simp [hqlen, hdlen, hmLen]
  rw [← Equiv.sum_comp (finCongr hzlen).symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [certQTilde_j_eq c j, add_mul, map_add]
  have hdl0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
      (linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by rw [hdlen]; exact j.isLt))) *
       linForm (natToVec c.d (mVec[j.val]'(by rw [hmLen]; exact j.isLt)))) = 0 :=
    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
      (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _))
  rw [hdl0, add_zero, anfCoeffAt_quad_mul_lin_deg3 _ _ hab hbc]
  simp only [finCongr_symm_apply, Fin.val_cast, List.getElem_zip, row3QL_testBit cc.isLt,
    natToAltMat, Matrix.of_apply, natToVec]
  repeat rw [ite_z2_xor]
  repeat rw [ite_z2_and]

private theorem foldl_mPairs_d2_z2 (c : Tier1Cert) (hd : c.d ≤ 16)
    (hqAlt : ∀ S ∈ certQstarP c, IsAltMat (natToAltMat c.d S))
    (hdiagsLt : ∀ x ∈ certQstarDiags c, x < 2 ^ c.d)
    (mVec : List Nat) (hmLen : mVec.length = c.rk2Basis.length) (hmLt : ∀ m ∈ mVec, m < 2 ^ c.d)
    (init : Nat) {a b : Fin c.d} (hab : a.val < b.val) :
    let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip mVec).filter (fun (_, mj) => mj != 0)
    (if matBit (mPairs.foldl (fun acc ((Sj, dj), mj) =>
        acc ^^^ deg2QLMat c.d ((1 <<< c.d) - 1) Sj mj ^^^ wedgePacked c.d mj dj) init) a.val b.val
      then (1 : ZMod 2) else 0) =
    (if matBit init a.val b.val then (1 : ZMod 2) else 0) +
    ∑ j : Fin c.rk2Basis.length,
      altMat (certQTilde c (1 <<< j.val) * linForm (natToVec c.d (mVec[j.val]'(by rw [hmLen]; exact j.isLt)))) a b := by
  dsimp only
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hdlen : (certQstarDiags c).length = c.rk2Basis.length := by simp [certQstarDiags]
  have hassoc : ∀ (xs : List ((Nat × Nat) × Nat)) (i0 : Nat),
      xs.foldl (fun acc ((Sj, dj), mj) => acc ^^^ deg2QLMat c.d ((1 <<< c.d) - 1) Sj mj ^^^ wedgePacked c.d mj dj) i0 =
      xs.foldl (fun acc x => acc ^^^ (deg2QLMat c.d ((1 <<< c.d) - 1) x.1.1 x.2 ^^^ wedgePacked c.d x.2 x.1.2)) i0 :=
    fun xs i0 => by congr 1; funext acc x; exact Nat.xor_assoc _ _ _
  have hfilt := foldl_xor_filter
    (fun (x : (Nat × Nat) × Nat) => deg2QLMat c.d ((1 <<< c.d) - 1) x.1.1 x.2 ^^^ wedgePacked c.d x.2 x.1.2)
    (fun (_, mj) => mj != 0) (((certQstarP c).zip (certQstarDiags c)).zip mVec) init
    (fun x _ h => by have hm0 : x.2 = 0 := (by simpa using h); rw [hm0, deg2QLMat_zero_w, wedgePacked_zero_u]; rfl)
  rw [hassoc, hfilt]
  unfold matBit
  rw [foldl_xor_testBit_z2]
  congr 1
  have hzlen : (((certQstarP c).zip (certQstarDiags c)).zip mVec).length = c.rk2Basis.length := by
    simp [hqlen, hdlen, hmLen]
  rw [← Equiv.sum_comp (finCongr hzlen).symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_q : j.val < (certQstarP c).length := by rw [hqlen]; exact j.isLt
  have hj_d : j.val < (certQstarDiags c).length := by rw [hdlen]; exact j.isLt
  have hj_m : j.val < mVec.length := by rw [hmLen]; exact j.isLt
  rw [certQTilde_j_eq c j, add_mul, altMat_add, Matrix.add_apply,
      altMat_quad_mul_lin (hqAlt _ (List.getElem_mem hj_q)) _ hab,
      mul_comm (linForm (natToVec c.d ((certQstarDiags c)[j.val]'hj_d))),
      altMat_linForm_mul_linForm, ← natToAltMat_wedgePacked hd (hmLt _ (List.getElem_mem hj_m)) (hdiagsLt _ (List.getElem_mem hj_d))]
  have hdeg := deg2QLMat_testBit (d := c.d) (S := (certQstarP c)[j.val]'hj_q) (w := mVec[j.val]'hj_m) hd a.isLt b.isLt
  unfold matBit at hdeg
  simp only [finCongr_symm_apply, Fin.val_cast, List.getElem_zip, Nat.testBit_xor, ite_z2_xor,
    hdeg, natToAltMat, Matrix.of_apply, natToVec, matBit, ite_z2_and]
  rfl

theorem poly4_red_sound (c : Tier1Cert) (hd : c.d ≤ 16)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (Sqp lp qtRed wRed : Nat) (mRed : List Nat)
    (hSqpAlt : IsAltMat (natToAltMat c.d Sqp))
    (hlp : lp < 2 ^ c.d) (hwRed : wRed < 2 ^ c.d)
    (hmLen : mRed.length = c.rk2Basis.length) (hmLt : ∀ m ∈ mRed, m < 2 ^ c.d)
    (hDeg3 : allPairsBound c.d (fun a b =>
      let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip mRed).filter (fun (_, mj) => mj != 0)
      let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL ((1 <<< c.d) - 1) Sj mj a b)
                  (row3QL ((1 <<< c.d) - 1) Sqp lp a b)
      (w3 >>> (b + 1)) == 0) = true)
    (hDeg2 : (((((certQstarP c).zip (certQstarDiags c)).zip mRed).filter (fun (_, mj) => mj != 0)).foldl
      (fun acc ((Sj, dj), mj) => acc ^^^ deg2QLMat c.d ((1 <<< c.d) - 1) Sj mj ^^^ wedgePacked c.d mj dj)
      (deg2QLMat c.d ((1 <<< c.d) - 1) Sqp lp ^^^ xorList (certQtP c) qtRed 0 ^^^ wedgePacked c.d lp wRed) == 0) = true) :
    quadFunOfAlt (natToAltMat c.d Sqp) * linForm (natToVec c.d lp) +
    (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (mRed[j.val]'(by rw [hmLen]; exact j.isLt)))) +
    certQTilde c qtRed +
    linForm (natToVec c.d lp) * linForm (natToVec c.d wRed) ∈ affineSubspace c.d := by
  have hqAlt : ∀ S ∈ certQstarP c, IsAltMat (natToAltMat c.d S) := by
    intro S hS; simp only [certQstarP, List.mem_map] at hS; rcases hS with ⟨_, _, rfl⟩; exact isAltMat_xorList hbAlt _
  have hqtAlt : ∀ S ∈ certQtP c, IsAltMat (natToAltMat c.d S) := by
    intro S hS; simp only [certQtP, certQstarP, certQprimeP, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact isAltMat_xorList hbAlt _
  have hdiagsLt := certQstarDiags_lt c hokRk2
  have hp3 : quadFunOfAlt (natToAltMat c.d Sqp) * linForm (natToVec c.d lp) +
      (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (mRed[j.val]'(by rw [hmLen]; exact j.isLt)))) +
      certQTilde c qtRed +
      linForm (natToVec c.d lp) * linForm (natToVec c.d wRed) ∈ polySubspace c.d 3 := by
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) (linForm_mem_polySubspace_one _) (by omega)
    · exact Submodule.sum_mem _ fun j _ =>
        polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c (1 <<< j.val)) (linForm_mem_polySubspace_one _) (by omega)
    · exact polySubspace_mono (by omega : 2 ≤ 3) (certQTilde_mem_polySubspace c qtRed)
    · exact polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega)
  apply mem_affineSubspace_of_poly4_anf_zero (polySubspace_mono (by omega : 3 ≤ 4) hp3)
  · intro a b cc e hab hbc hce
    have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
      have h1 : a ≠ b := fun h => by subst h; omega
      have h2 : a ≠ cc := fun h => by subst h; omega
      have h3 : a ≠ e := fun h => by subst h; omega
      have h4 : b ≠ cc := fun h => by subst h; omega
      have h5 : b ≠ e := fun h => by subst h; omega
      have h6 : cc ≠ e := fun h => by subst h; omega
      simp [h1, h2, h3, h4, h5, h6]
    exact anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hp3
  · intro a b cc hab hbc
    have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
      have h1 : a ≠ b := fun h => by subst h; omega
      have h2 : a ≠ cc := fun h => by subst h; omega
      have h3 : b ≠ cc := fun h => by subst h; omega
      simp [h1, h2, h3]
    have hpair := beq_iff_eq.mp (allPairsBound_sound hDeg3 hab b.isLt)
    have hbit0 := congrArg (fun n => if n.testBit (cc.val - (b.val + 1)) then (1 : ZMod 2) else 0) hpair
    rw [Nat.testBit_shiftRight, show b.val + 1 + (cc.val - (b.val + 1)) = cc.val by omega,
        Nat.zero_testBit, foldl_mPairs_row3QL_z2 c mRed hmLen _ hab hbc] at hbit0
    simp only [Bool.false_eq_true, ↓reduceIte] at hbit0
    have hqt0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d)) (certQTilde c qtRed) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (certQTilde_mem_polySubspace c qtRed)
    have hll0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d)) (linForm (natToVec c.d lp) * linForm (natToVec c.d wRed)) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
        (polySubspace_mul_mem (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _))
    simp only [map_add, map_sum, hqt0, hll0, add_zero]
    rw [← hbit0]; congr 1
    rw [anfCoeffAt_quad_mul_lin_deg3 _ _ hab hbc, row3QL_testBit cc.isLt]
    simp only [natToAltMat, Matrix.of_apply, natToVec]
    repeat rw [ite_z2_xor]
    repeat rw [ite_z2_and]
  · intro a b hab
    have hd2_0 := beq_iff_eq.mp hDeg2
    have hbit0 := congrArg (fun n => if matBit n a.val b.val then (1 : ZMod 2) else 0) hd2_0
    rw [foldl_mPairs_d2_z2 c hd hqAlt hdiagsLt mRed hmLen hmLt _ hab] at hbit0
    simp only [matBit, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte] at hbit0
    rw [altMat_add, altMat_add, altMat_add, altMat_sum]
    simp only [Matrix.add_apply, Matrix.sum_apply]
    rw [altMat_quad_mul_lin hSqpAlt _ hab, altMat_linForm_mul_linForm, ← natToAltMat_wedgePacked hd hlp hwRed]
    have halt_qt : altMat (certQTilde c qtRed) a b =
        if (xorList (certQtP c) qtRed 0).testBit ((a.val <<< 4) + b.val) then 1 else 0 := by
      unfold certQTilde
      rw [altMat_add, altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero,
          altMat_quadFunOfAlt (isAltMat_xorList hqtAlt qtRed)]; rfl
    rw [halt_qt]
    have hdeg := deg2QLMat_testBit (d := c.d) (S := Sqp) (w := lp) hd a.isLt b.isLt
    unfold matBit at hdeg
    have hbool : ∀ (s pa pb q w : Bool),
        (if s then (1 : ZMod 2) else 0) * ((if pa then 1 else 0) + (if pb then 1 else 0)) +
        (if q then 1 else 0) + (if w then 1 else 0) =
        (if xor (xor (s && xor pa pb) q) w then 1 else 0) := by
      intro s pa pb q w; cases s <;> cases pa <;> cases pb <;> cases q <;> cases w <;> decide
    calc (natToAltMat c.d Sqp a b * (natToVec c.d lp a + natToVec c.d lp b) +
          ∑ x : Fin c.rk2Basis.length,
            altMat (certQTilde c (1 <<< x.val) * linForm (natToVec c.d (mRed[x.val]'(by rw [hmLen]; exact x.isLt)))) a b) +
          (if (xorList (certQtP c) qtRed 0).testBit ((a.val <<< 4) + b.val) then (1 : ZMod 2) else 0) +
          natToAltMat c.d (wedgePacked c.d lp wRed) a b
        = (natToAltMat c.d Sqp a b * (natToVec c.d lp a + natToVec c.d lp b) +
            (if (xorList (certQtP c) qtRed 0).testBit ((a.val <<< 4) + b.val) then (1 : ZMod 2) else 0) +
            natToAltMat c.d (wedgePacked c.d lp wRed) a b) +
          ∑ x : Fin c.rk2Basis.length,
            altMat (certQTilde c (1 <<< x.val) * linForm (natToVec c.d (mRed[x.val]'(by rw [hmLen]; exact x.isLt)))) a b := by ring
      _ = (if (deg2QLMat c.d ((1 <<< c.d) - 1) Sqp lp ^^^ xorList (certQtP c) qtRed 0 ^^^ wedgePacked c.d lp wRed).testBit
              ((a.val <<< 4) + b.val) then (1 : ZMod 2) else 0) +
          ∑ x : Fin c.rk2Basis.length,
            altMat (certQTilde c (1 <<< x.val) * linForm (natToVec c.d (mRed[x.val]'(by rw [hmLen]; exact x.isLt)))) a b := by
          congr 1
          simp only [Nat.testBit_xor, hdeg, natToAltMat, Matrix.of_apply, natToVec, matBit]
          exact hbool _ _ _ _ _
      _ = 0 := hbit0

theorem poly4_pair_sound (c : Tier1Cert) (hd : c.d ≤ 16)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (a1 a2 r1p r2p qtc : Nat) (Ms : List Nat)
    (hmLen : Ms.length = c.rk2Basis.length) (hmLt : ∀ m ∈ Ms, m < 2 ^ c.d)
    (hDeg4 : allTriplesBound c.d (fun a b cc =>
      let maskD := (1 <<< c.d) - 1
      let wR := row4QQ maskD (xorList (certQtP c) r1p 0) (xorList (certQtP c) r2p 0) a b cc
      let wA := if a1 != 0 then row4QQ maskD (xorList (certQtP c) a1 0) (xorList (certQtP c) a2 0) a b cc else 0
      ((wR ^^^ wA) >>> (cc + 1)) == 0) = true)
    (hDeg3 : allPairsBound c.d (fun a b =>
      let maskD := (1 <<< c.d) - 1
      let maskM := (1 <<< c.rk2Basis.length) - 1
      let SA1 := xorList (certQtP c) a1 0; let dA1 := xorList (certQstarDiags c) (a1 &&& maskM) 0
      let SA2 := xorList (certQtP c) a2 0; let dA2 := xorList (certQstarDiags c) (a2 &&& maskM) 0
      let SR1 := xorList (certQtP c) r1p 0; let dR1 := xorList (certQstarDiags c) (r1p &&& maskM) 0
      let SR2 := xorList (certQtP c) r2p 0; let dR2 := xorList (certQstarDiags c) (r2p &&& maskM) 0
      let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip Ms).filter (fun (_, mj) => mj != 0)
      let wR := row3QQ maskD SR1 SR2 a b ^^^ row3QL maskD SR1 dR2 a b ^^^ row3QL maskD SR2 dR1 a b
      let wA := if a1 != 0 then row3QQ maskD SA1 SA2 a b ^^^ row3QL maskD SA1 dA2 a b ^^^ row3QL maskD SA2 dA1 a b else 0
      let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b) (wR ^^^ wA)
      (w3 >>> (b + 1)) == 0) = true)
    (hDeg2 : (let maskD := (1 <<< c.d) - 1
      let maskM := (1 <<< c.rk2Basis.length) - 1
      let SA1 := xorList (certQtP c) a1 0; let dA1 := xorList (certQstarDiags c) (a1 &&& maskM) 0
      let SA2 := xorList (certQtP c) a2 0; let dA2 := xorList (certQstarDiags c) (a2 &&& maskM) 0
      let SR1 := xorList (certQtP c) r1p 0; let dR1 := xorList (certQstarDiags c) (r1p &&& maskM) 0
      let SR2 := xorList (certQtP c) r2p 0; let dR2 := xorList (certQstarDiags c) (r2p &&& maskM) 0
      let Sqt := xorList (certQtP c) qtc 0
      let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip Ms).filter (fun (_, mj) => mj != 0)
      let d2R := (SR1 &&& SR2) ^^^ deg2QLMat c.d maskD SR1 dR2 ^^^ deg2QLMat c.d maskD SR2 dR1 ^^^ wedgePacked c.d dR1 dR2
      let d2A := if a1 != 0 then (SA1 &&& SA2) ^^^ deg2QLMat c.d maskD SA1 dA2 ^^^ deg2QLMat c.d maskD SA2 dA1 ^^^ wedgePacked c.d dA1 dA2 else 0
      let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
        acc ^^^ deg2QLMat c.d maskD Sj mj ^^^ wedgePacked c.d mj dj) (d2R ^^^ d2A ^^^ Sqt)
      d2Tot == 0) = true) :
    certQTilde c r1p * certQTilde c r2p +
    (if a1 != 0 then certQTilde c a1 * certQTilde c a2 else 0) +
    certQTilde c qtc +
    (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (Ms[j.val]'(by rw [hmLen]; exact j.isLt)))) ∈
    affineSubspace c.d := by
  have hqAlt : ∀ S ∈ certQstarP c, IsAltMat (natToAltMat c.d S) := by
    intro S hS; simp only [certQstarP, List.mem_map] at hS; rcases hS with ⟨_, _, rfl⟩; exact isAltMat_xorList hbAlt _
  have hqtAlt : ∀ S ∈ certQtP c, IsAltMat (natToAltMat c.d S) := by
    intro S hS; simp only [certQtP, certQstarP, certQprimeP, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact isAltMat_xorList hbAlt _
  have hdiagsLt := certQstarDiags_lt c hokRk2
  have hp4 : certQTilde c r1p * certQTilde c r2p +
      (if a1 != 0 then certQTilde c a1 * certQTilde c a2 else 0) +
      certQTilde c qtc +
      (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (Ms[j.val]'(by rw [hmLen]; exact j.isLt)))) ∈
      polySubspace c.d 4 := by
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c r1p) (certQTilde_mem_polySubspace c r2p) (by omega)
    · split_ifs
      · exact polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c a1) (certQTilde_mem_polySubspace c a2) (by omega)
      · exact Submodule.zero_mem _
    · exact polySubspace_mono (by omega : 2 ≤ 4) (certQTilde_mem_polySubspace c qtc)
    · exact Submodule.sum_mem _ fun j _ =>
        polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c (1 <<< j.val)) (linForm_mem_polySubspace_one _) (by omega)
  apply mem_affineSubspace_of_poly4_anf_zero hp4
  · intro a b cc e hab hbc hce
    have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
      have h1 : a ≠ b := fun h => by subst h; omega
      have h2 : a ≠ cc := fun h => by subst h; omega
      have h3 : a ≠ e := fun h => by subst h; omega
      have h4 : b ≠ cc := fun h => by subst h; omega
      have h5 : b ≠ e := fun h => by subst h; omega
      have h6 : cc ≠ e := fun h => by subst h; omega
      simp [h1, h2, h3, h4, h5, h6]
    have htri := beq_iff_eq.mp (allTriplesBound_sound hDeg4 hab hbc cc.isLt)
    have hbit0 := congrArg (fun n => if n.testBit (e.val - (cc.val + 1)) then (1 : ZMod 2) else 0) htri
    rw [Nat.testBit_shiftRight, show cc.val + 1 + (e.val - (cc.val + 1)) = e.val by omega,
        Nat.zero_testBit, Nat.testBit_xor, ite_z2_xor] at hbit0
    simp only [Bool.false_eq_true, ↓reduceIte] at hbit0
    have hqt0 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (certQTilde c qtc) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (certQTilde_mem_polySubspace c qtc)
    have hsum0 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
        (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (natToVec c.d (Ms[j.val]'(by rw [hmLen]; exact j.isLt)))) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (Submodule.sum_mem _ fun j _ =>
        polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c (1 <<< j.val)) (linForm_mem_polySubspace_one _) (by omega : 2 + 1 ≤ 3))
    simp only [map_add, hqt0, hsum0, add_zero, anfCoeffAt_certQTilde_mul_deg4 c r1p r2p hab hbc hce]
    cases ha1 : (a1 != 0)
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte, map_zero, add_zero, Nat.zero_testBit] at hbit0 ⊢
      exact hbit0
    · simp only [ha1, ↓reduceIte] at hbit0 ⊢
      rw [anfCoeffAt_certQTilde_mul_deg4 c a1 a2 hab hbc hce]; exact hbit0
  · intro a b cc hab hbc
    have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
      have h1 : a ≠ b := fun h => by subst h; omega
      have h2 : a ≠ cc := fun h => by subst h; omega
      have h3 : b ≠ cc := fun h => by subst h; omega
      simp [h1, h2, h3]
    have hpair := beq_iff_eq.mp (allPairsBound_sound hDeg3 hab b.isLt)
    have hbit0 := congrArg (fun n => if n.testBit (cc.val - (b.val + 1)) then (1 : ZMod 2) else 0) hpair
    rw [Nat.testBit_shiftRight, show b.val + 1 + (cc.val - (b.val + 1)) = cc.val by omega,
        Nat.zero_testBit, foldl_mPairs_row3QL_z2 c Ms hmLen _ hab hbc, Nat.testBit_xor, ite_z2_xor] at hbit0
    simp only [Bool.false_eq_true, ↓reduceIte] at hbit0
    have hqt0 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d)) (certQTilde c qtc) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (certQTilde_mem_polySubspace c qtc)
    simp only [map_add, map_sum, hqt0, add_zero, anfCoeffAt_certQTilde_mul_deg3 c r1p r2p hab hbc]
    cases ha1 : (a1 != 0)
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte, map_zero, add_zero, Nat.zero_testBit] at hbit0 ⊢
      exact hbit0
    · simp only [ha1, ↓reduceIte] at hbit0 ⊢
      rw [anfCoeffAt_certQTilde_mul_deg3 c a1 a2 hab hbc]; exact hbit0
  · intro a b hab
    have hd2_0 := beq_iff_eq.mp hDeg2
    have hbit0 := congrArg (fun n => if matBit n a.val b.val then (1 : ZMod 2) else 0) hd2_0
    rw [foldl_mPairs_d2_z2 c hd hqAlt hdiagsLt Ms hmLen hmLt _ hab] at hbit0
    simp only [matBit, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor, ite_z2_xor] at hbit0
    have halt_qt : altMat (certQTilde c qtc) a b =
        if (xorList (certQtP c) qtc 0).testBit ((a.val <<< 4) + b.val) then 1 else 0 := by
      unfold certQTilde
      rw [altMat_add, altMat_eq_zero_of_affine (linForm_mem_affineSubspace _), add_zero,
          altMat_quadFunOfAlt (isAltMat_xorList hqtAlt qtc)]; rfl
    rw [altMat_add, altMat_add, altMat_add, altMat_sum]
    simp only [Matrix.add_apply, Matrix.sum_apply, altMat_certQTilde_mul c hd hqtAlt hdiagsLt r1p r2p hab,
      halt_qt, matBit, Nat.testBit_xor, ite_z2_xor]
    cases ha1 : (a1 != 0)
    · simp only [ha1, Bool.false_eq_true, ↓reduceIte, altMat_eq_zero_of_affine (Submodule.zero_mem _),
        Matrix.zero_apply, add_zero, Nat.zero_testBit] at hbit0 ⊢
      exact hbit0
    · simp only [ha1, ↓reduceIte] at hbit0 ⊢
      rw [altMat_certQTilde_mul c hd hqtAlt hdiagsLt a1 a2 hab]
      simp only [matBit, Nat.testBit_xor, ite_z2_xor] at hbit0 ⊢
      exact hbit0

theorem deg4RowBitmask_xor_right (S1 S2 a b cc e : Nat) (bP : List Nat) :
    deg4RowBitmask (S1 ^^^ S2) a b cc e bP 1 0 =
    deg4RowBitmask S1 a b cc e bP 1 0 ^^^ deg4RowBitmask S2 a b cc e bP 1 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, deg4RowBitmask_zero_testBit, deg4RowBitmask_zero_testBit,
      deg4RowBitmask_zero_testBit, deg4Packed_xor_right]
  cases decide (k < bP.length) <;> simp

theorem deg4RowBitmask_zero_right (a b cc e : Nat) (bP : List Nat) :
    deg4RowBitmask 0 a b cc e bP 1 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [deg4RowBitmask_zero_testBit, deg4Packed_comm, deg4Packed_zero_left]
  simp

theorem deg4RowBitmask_xorList (a b cc e : Nat) (bP : List Nat) :
    ∀ (xs : List Nat) (iz : Nat),
      xorList (xs.map (fun Ss => deg4RowBitmask Ss a b cc e bP 1 0)) iz 0 =
      deg4RowBitmask (xorList xs iz 0) a b cc e bP 1 0
  | [], iz => by simp [xorList, deg4RowBitmask_zero_right]
  | S :: rest, iz => by
      by_cases h0 : iz = 0
      · subst h0; simp [xorList, deg4RowBitmask_zero_right]
      · conv_lhs => rw [List.map_cons]; unfold xorList
        conv_rhs => arg 1; unfold xorList
        simp only [beq_iff_eq, h0, ↓reduceIte]
        by_cases h1 : (iz &&& 1) = 1
        · simp only [h1, ↓reduceIte, Nat.zero_xor]
          rw [xorList_acc, xorList_acc rest (iz >>> 1) S, deg4RowBitmask_xor_right,
              deg4RowBitmask_xorList a b cc e bP rest (iz >>> 1)]
        · simp only [h1, ↓reduceIte]
          exact deg4RowBitmask_xorList a b cc e bP rest (iz >>> 1)

private theorem mem_quadSpan_iff {d : ℕ} (xs : List Nat) (f : F2Fun d) :
    f ∈ affineSubspace d ⊔ Submodule.span (ZMod 2) (Set.range fun j : Fin xs.length =>
      quadFunOfAlt (natToAltMat d (xs[j.val]'j.isLt))) ↔
    ∃ idx < 2 ^ xs.length, ∃ a ∈ affineSubspace d,
      f = quadFunOfAlt (natToAltMat d (xorList xs idx 0)) + a := by
  constructor
  · intro hf
    rw [Submodule.mem_sup] at hf
    rcases hf with ⟨a, ha, q, hq, rfl⟩
    have hq_ex : ∃ idx < 2 ^ xs.length, q = quadFunOfAlt (natToAltMat d (xorList xs idx 0)) := by
      refine Submodule.span_induction
        (p := fun u _ => ∃ idx < 2 ^ xs.length, u = quadFunOfAlt (natToAltMat d (xorList xs idx 0)))
        ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨j, rfl⟩
        refine ⟨1 <<< j.val, ?_, ?_⟩
        · simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) j.isLt
        · rw [xorList_two_pow xs j.val j.isLt]
      · refine ⟨0, Nat.two_pow_pos _, ?_⟩
        have hx0 : xorList xs 0 0 = 0 := by cases xs <;> rfl
        rw [hx0, natToAltMat_zero, quadFunOfAlt_zero]
      · rintro u₁ u₂ _ _ ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, rfl⟩
        exact ⟨i₁ ^^^ i₂, Nat.xor_lt_two_pow hi₁ hi₂, by rw [xorList_xor, natToAltMat_xor, quadFunOfAlt_add]⟩
      · rintro r u _ ⟨i, hi, rfl⟩
        rcases z2_eq_zero_or_one r with rfl | rfl
        · refine ⟨0, Nat.two_pow_pos _, ?_⟩
          have hx0 : xorList xs 0 0 = 0 := by cases xs <;> rfl
          rw [zero_smul, hx0, natToAltMat_zero, quadFunOfAlt_zero]
        · exact ⟨i, hi, by simp⟩
    rcases hq_ex with ⟨idx, hidx, rfl⟩
    exact ⟨idx, hidx, a, ha, add_comm _ _⟩
  · rintro ⟨idx, _, a, ha, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span xs idx))
      (Submodule.mem_sup_left ha)

private theorem cert_mem_ambient_iff (c : Tier1Cert) (hbLen : c.basisS.length = c.r1) (f : F2Fun c.d) :
    f ∈ certAmbientSubspace c ↔
    ∃ m < 2 ^ c.r1, ∃ a ∈ affineSubspace c.d,
      f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a := by
  unfold certAmbientSubspace
  rw [mem_quadSpan_iff, hbLen]

private theorem cert_inj (c : Tier1Cert) (_hr1_pos : 0 < c.r1) (hbLen : c.basisS.length = c.r1)
    (hinj : (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc row => row.foldl (· ||| ·) acc) 0 = ((1 <<< (1 <<< c.r1)) - 1) - 1) :
    ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0 := by
  intro m hm hzero
  by_contra hmne
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hmne
  have hN_pos : 0 < 1 <<< c.r1 := by simp [Nat.shiftLeft_eq]
  have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
  have hbit_true : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).foldl
      (fun acc (row : List Nat) => row.foldl (· ||| ·) acc) 0).testBit m = true := by
    rw [hinj, allOnes_sub_one_testBit hN_pos]; exact ⟨hm_pos, hm_ltN⟩
  have hfold_rows : ∀ (rows : List (List Nat)) (acc : Nat),
      (rows.foldl (fun a (row : List Nat) => row.foldl (· ||| ·) a) acc).testBit m = true ↔
      acc.testBit m = true ∨ ∃ row ∈ rows, ∃ e ∈ row, e.testBit m = true := by
    intro rows
    induction rows with
    | nil => intro acc; simp
    | cons r rs ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.mem_cons]
        have hr_or : (r.foldl (· ||| ·) acc).testBit m = true ↔
            acc.testBit m = true ∨ ∃ e ∈ r, e.testBit m = true :=
          foldl_or_testBit (fun x : Nat => x) r acc m
        rw [hr_or]
        constructor
        · rintro ((ha | ⟨e, he, hte⟩) | ⟨row, hrow, e, he, hte⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨r, Or.inl rfl, e, he, hte⟩
          · exact Or.inr ⟨row, Or.inr hrow, e, he, hte⟩
        · rintro (ha | ⟨row, rfl | hrow, e, he, hte⟩)
          · exact Or.inl (Or.inl ha)
          · exact Or.inl (Or.inr ⟨e, he, hte⟩)
          · exact Or.inr ⟨row, hrow, e, he, hte⟩
  rw [hfold_rows] at hbit_true
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit_true
  rcases hbit_true with ⟨row, hrow_mem, e, he_mem, hte⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow_mem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he_mem
  have hlen_eTT : (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).length = c.d := by
    simp [mkEdgeTT]
  have hi_d : i < c.d := hlen_eTT ▸ hi
  have hj_d : j < c.d := by
    have : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))[i]'hi).length = c.d := by
      simp [mkEdgeTT]
    exact this ▸ hj
  have hget_eq : ((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))[i]'hi)[j]'hj =
      (((mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).getD i []).getD j 0) := by
    have hi' : (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))).getD i [] =
        (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1)))[i]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hi', getD_eq_getElem_nat hj]
  rw [hget_eq, mkEdgeTT_testBit hbLen hi_d hj_d hm] at hte
  have hmat := congrFun (congrFun hzero ⟨i, hi_d⟩) ⟨j, hj_d⟩
  simp only [natToAltMat, Matrix.of_apply, Matrix.zero_apply, hte, ↓reduceIte] at hmat
  exact absurd hmat (by decide)

private theorem cert_coord_unique (c : Tier1Cert)
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    {m₁ m₂ : ℕ} (hm₁ : m₁ < 2 ^ c.r1) (hm₂ : m₂ < 2 ^ c.r1)
    (heq : natToAltMat c.d (xorList c.basisS m₁ 0) = natToAltMat c.d (xorList c.basisS m₂ 0)) :
    m₁ = m₂ := by
  have h0 : natToAltMat c.d (xorList c.basisS (m₁ ^^^ m₂) 0) = 0 := by
    rw [xorList_xor, natToAltMat_xor, heq]
    ext i j; simp [z2_add_self]
  exact nat_xor_eq_zero_iff.mp (hinj (m₁ ^^^ m₂) (Nat.xor_lt_two_pow hm₁ hm₂) h0)

private theorem cert_altMat_of_rep (c : Tier1Cert)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    {f a : F2Fun c.d} {m : ℕ} (ha : a ∈ affineSubspace c.d)
    (hf : f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a) :
    altMat f = natToAltMat c.d (xorList c.basisS m 0) := by
  rw [hf, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m)]

private theorem cert_rk2Closure_eq_qstar (c : Tier1Cert) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1) :
    rk2Closure (certAmbientSubspace c) = certQstarSpace c := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  apply le_antisymm
  · apply sup_le
    · exact le_sup_left
    · apply Submodule.span_le.mpr
      rintro f ⟨hfA, a, b, ha, hb, rfl⟩
      obtain ⟨m, hm, aff, haff, hrep⟩ := (cert_mem_ambient_iff c hbLen (a * b)).mp hfA
      have halt := cert_altMat_of_rep c hbAlt haff hrep
      have hrk2 : HasAltRankLe 2 (altMat (a * b)) := hasAltRankLe_aff_mul_aff ha hb
      have hbit := congrArg (fun n => n.testBit m) hm4Cov
      have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
      rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
          decide_eq_true hm_ltN, Bool.or_eq_true] at hbit
      rcases hbit with hpf | hqs
      · exfalso
        rw [foldl_or_testBit] at hpf
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hpf
        rcases hpf with ⟨q, hq_mem, hq_bit⟩
        have hq_val := List.all_eq_true.mp hm4Valid q hq_mem
        have hpf_z2 := pf4TT_testBit hbLen hq_val hm
        rw [hq_bit, ← halt] at hpf_z2
        simp only [↓reduceIte] at hpf_z2
        have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat (a * b))
          (by rw [← hpf_z2]; decide)
        unfold HasAltRankLe at hrk2; omega
      · rw [spanTT_testBit] at hqs
        rcases hqs with ⟨idx, hidx, rfl⟩
        rw [SetLike.mem_coe, certQstarSpace, mem_quadSpan_iff]
        refine ⟨idx, by simpa [certQstarP] using hidx, aff, haff, ?_⟩
        rw [hrep, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]; rfl
  · apply sup_le
    · exact le_sup_left
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hj' : j.val < c.rk2Basis.length := by rw [← hqlen]; exact j.isLt
      have hpair : (c.rk2Basis[j.val]'hj', (certQstarP c)[j.val]'j.isLt) ∈
          c.rk2Basis.zip (certQstarP c) :=
        List.mem_iff_getElem.mpr ⟨j.val, by simp [hqlen, hj'], by simp⟩
      have hok := List.all_eq_true.mp hokRk2 _ hpair
      rcases hrel : c.rk2Basis[j.val]'hj' with ⟨cj, aj, bj⟩
      rw [hrel] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
      rcases hok with ⟨⟨⟨hcj, haj⟩, hbj⟩, hSj⟩
      have hprod_eq : quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'j.isLt)) =
          linForm (natToVec c.d aj) * linForm (natToVec c.d bj) +
          linForm (hadamardVec (natToVec c.d aj) (natToVec c.d bj)) := by
        rw [hSj, natToAltMat_wedgePacked hd haj hbj, linForm_mul_linForm_eq, add_assoc, f2fun_add_self, add_zero]
      have hq_memA : quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'j.isLt)) ∈ certAmbientSubspace c := by
        rw [cert_mem_ambient_iff c hbLen]
        refine ⟨cj, hcj, 0, Submodule.zero_mem _, ?_⟩
        simp only [add_zero, certQstarP, List.getElem_map, hrel]
      have hprod_memA : linForm (natToVec c.d aj) * linForm (natToVec c.d bj) ∈ certAmbientSubspace c := by
        have : linForm (natToVec c.d aj) * linForm (natToVec c.d bj) =
            quadFunOfAlt (natToAltMat c.d ((certQstarP c)[j.val]'j.isLt)) +
            linForm (hadamardVec (natToVec c.d aj) (natToVec c.d bj)) := by
          rw [hprod_eq, add_assoc, f2fun_add_self, add_zero]
        rw [this]
        exact Submodule.add_mem _ hq_memA (Submodule.mem_sup_left (linForm_mem_affineSubspace _))
      dsimp only; rw [SetLike.mem_coe, hprod_eq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.subset_span ⟨hprod_memA, _, _, linForm_mem_affineSubspace _, linForm_mem_affineSubspace _, rfl⟩))
        (Submodule.mem_sup_left (linForm_mem_affineSubspace _))

private theorem cert_qtrap_iff (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hQpLt : ∀ m ∈ c.qprimeBasis, m < 2 ^ c.r1)
    (hDualEq : spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) =
      c.qtrapDual.foldl (fun acc H => acc &&& (((1 <<< (1 <<< c.r1)) - 1) ^^^ xorList ((List.range c.r1).map (bitTT c.r1)) H 0))
        ((1 <<< (1 <<< c.r1)) - 1)) :
    ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true) ∧
      (f ∈ certQtrapSpace c ↔ ∀ H ∈ c.qtrapDual, parityNat c.r1 (H &&& m) false = false) ∧
      (f ∈ certQstarSpace c ↔ (spanTT (c.rk2Basis.map (·.1))).testBit m = true) := by
  intro f m hm hfA halt
  have hqt_map : certQtP c = (c.rk2Basis.map (·.1) ++ c.qprimeBasis).map (fun x => xorList c.basisS x 0) := by
    simp [certQtP, certQstarP, certQprimeP, List.map_append]
  have hqt_lt : ∀ x ∈ c.rk2Basis.map (·.1) ++ c.qprimeBasis, x < 2 ^ c.r1 := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hRk2Lt x h1
    · exact hQpLt x h2
  have hqtrap_span : f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true := by
    rw [certQtrapSpace, mem_quadSpan_iff, spanTT_testBit]
    constructor
    · rintro ⟨idx, hidx, a, ha, hrep⟩
      have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1) ++ c.qprimeBasis).length := by
        simpa [hqt_map] using hidx
      have hrep_m : natToAltMat c.d (xorList c.basisS m 0) =
          natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1) ++ c.qprimeBasis) idx 0) 0) := by
        rw [← halt, hrep, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
            altMat_quadFunOfAlt (isAltMat_xorList (fun S hS => by
              rw [hqt_map, List.mem_map] at hS; rcases hS with ⟨x, _, rfl⟩; exact isAltMat_xorList hbAlt x) idx),
            hqt_map, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      have hm_eq := cert_coord_unique c hinj hm
        (xorList_lt_two_pow _ idx 0 hqt_lt (Nat.two_pow_pos _)) hrep_m
      exact ⟨idx, hidx', hm_eq⟩
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨m', hm', a, ha, hrep⟩ := (cert_mem_ambient_iff c hbLen f).mp hfA
      have halt' := cert_altMat_of_rep c hbAlt ha hrep
      have hm_eq := cert_coord_unique c hinj hm' hm (halt'.symm.trans halt)
      subst hm_eq
      refine ⟨idx, by simpa [hqt_map] using hidx, a, ha, ?_⟩
      rw [hrep, hqt_map, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
  have hqstar_span : f ∈ certQstarSpace c ↔ (spanTT (c.rk2Basis.map (·.1))).testBit m = true := by
    rw [certQstarSpace, mem_quadSpan_iff, spanTT_testBit]
    constructor
    · rintro ⟨idx, hidx, a, ha, hrep⟩
      have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1)).length := by simpa [certQstarP] using hidx
      have hrep_m : natToAltMat c.d (xorList c.basisS m 0) =
          natToAltMat c.d (xorList c.basisS (xorList (c.rk2Basis.map (·.1)) idx 0) 0) := by
        rw [← halt, hrep, altMat_add, altMat_eq_zero_of_affine ha, add_zero,
            altMat_quadFunOfAlt (isAltMat_xorList (fun S hS => by
              simp only [certQstarP, List.mem_map] at hS; rcases hS with ⟨x, _, rfl⟩; exact isAltMat_xorList hbAlt x) idx),
            certQstarP, xorList_xorList_map]
        have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
        rw [hx0, Nat.zero_xor]
      have hm_eq := cert_coord_unique c hinj hm
        (xorList_lt_two_pow _ idx 0 hRk2Lt (Nat.two_pow_pos _)) hrep_m
      exact ⟨idx, hidx', hm_eq⟩
    · rintro ⟨idx, hidx, rfl⟩
      obtain ⟨m', hm', a, ha, hrep⟩ := (cert_mem_ambient_iff c hbLen f).mp hfA
      have halt' := cert_altMat_of_rep c hbAlt ha hrep
      have hm_eq := cert_coord_unique c hinj hm' hm (halt'.symm.trans halt)
      subst hm_eq
      refine ⟨idx, by simpa [certQstarP] using hidx, a, ha, ?_⟩
      rw [hrep, certQstarP, xorList_xorList_map]
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [hx0, Nat.zero_xor]
  refine ⟨hqtrap_span, ?_, hqstar_span⟩
  rw [hqtrap_span, hDualEq, foldl_and_testBit]
  have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
  have hall_m : ((1 <<< (1 <<< c.r1)) - 1).testBit m = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hm_ltN
  simp only [hall_m, true_and]
  refine forall_congr' fun H => imp_congr_right fun _ => ?_
  rw [Nat.testBit_xor, hall_m, xorList_bitTTs_testBit hm]
  cases parityNat c.r1 (H &&& m) false <;> decide

private def certKerLam (c : Tier1Cert) (lam : Nat) : Submodule (ZMod 2) (F2Fun c.d) where
  carrier := {f : F2Fun c.d | ∃ m < 2 ^ c.r1, ∃ a ∈ affineSubspace c.d,
    f = quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) + a ∧
    parityNat c.r1 (lam &&& m) false = false}
  zero_mem' := ⟨0, Nat.two_pow_pos _, 0, Submodule.zero_mem _, by
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, natToAltMat_zero, quadFunOfAlt_zero, add_zero],
    by cases c.r1 <;> simp [parityNat]⟩
  add_mem' := by
    rintro _ _ ⟨m₁, hm₁, a₁, ha₁, rfl, hp₁⟩ ⟨m₂, hm₂, a₂, ha₂, rfl, hp₂⟩
    refine ⟨m₁ ^^^ m₂, Nat.xor_lt_two_pow hm₁ hm₂, a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, ?_, ?_⟩
    · rw [xorList_xor, natToAltMat_xor, quadFunOfAlt_add]; ring
    · have hz : (if parityNat c.r1 (lam &&& (m₁ ^^^ m₂)) false then (1 : ZMod 2) else 0) = 0 := by
        rw [parityNat_and_eq_dotProduct, natToVec_xor, dotProduct_add,
            ← parityNat_and_eq_dotProduct, ← parityNat_and_eq_dotProduct, hp₁, hp₂]
        simp
      cases hp : parityNat c.r1 (lam &&& (m₁ ^^^ m₂)) false
      · rfl
      · rw [hp] at hz; exact absurd hz (by decide)
  smul_mem' := by
    rintro r _ ⟨m, hm, a, ha, rfl, hp⟩
    rcases z2_eq_zero_or_one r with rfl | rfl
    · refine ⟨0, Nat.two_pow_pos _, 0, Submodule.zero_mem _, ?_, by cases c.r1 <;> simp [parityNat]⟩
      have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
      rw [zero_smul, hx0, natToAltMat_zero, quadFunOfAlt_zero, add_zero]
    · exact ⟨m, hm, a, ha, by simp, hp⟩

private theorem certKerLam_props (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    {lam : Nat} (hlam_pos : 0 < lam) (hlam_lt : lam < 2 ^ c.r1)
    (hlam_perp : (c.rk2Basis.map (·.1)).all (fun b => !parityNat c.r1 (lam &&& b) false) = true) :
    certKerLam c lam ≤ certAmbientSubspace c ∧
    certQstarSpace c ≤ certKerLam c lam ∧
    (∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 → f ∈ certAmbientSubspace c →
      altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certKerLam c lam ↔ parityNat c.r1 (lam &&& m) false = false)) ∧
    (∀ g : F2Fun c.d, g ∉ certAmbientSubspace c →
      ¬ certAmbientSubspace c ≤ certKerLam c lam ⊔ Submodule.span (ZMod 2) {g}) := by
  have hleA : certKerLam c lam ≤ certAmbientSubspace c := by
    rintro f ⟨m, hm, a, ha, hrep, _⟩
    exact (cert_mem_ambient_iff c hbLen f).mpr ⟨m, hm, a, ha, hrep⟩
  have hqstar_le : certQstarSpace c ≤ certKerLam c lam := by
    intro f hf
    rw [certQstarSpace, mem_quadSpan_iff] at hf
    rcases hf with ⟨idx, hidx, a, ha, rfl⟩
    let m := xorList (c.rk2Basis.map (·.1)) idx 0
    have hm_lt : m < 2 ^ c.r1 := xorList_lt_two_pow _ idx 0 hRk2Lt (Nat.two_pow_pos _)
    have hpar : parityNat c.r1 (lam &&& m) false = false := by
      have hz : (if parityNat c.r1 (lam &&& m) false then (1 : ZMod 2) else 0) = 0 := by
        rw [parityNat_and_eq_dotProduct, natToVec_xorList, dotProduct_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [dotProduct_smul, ← parityNat_and_eq_dotProduct]
        have hok := List.all_eq_true.mp hlam_perp _ (List.getElem_mem j.isLt)
        simp only [Bool.not_eq_true'] at hok
        rw [hok]; simp
      cases hp : parityNat c.r1 (lam &&& m) false
      · rfl
      · rw [hp] at hz; exact absurd hz (by decide)
    refine ⟨m, hm_lt, a, ha, ?_, hpar⟩
    rw [certQstarP, xorList_xorList_map]
    have hx0 : xorList c.basisS 0 0 = 0 := by cases c.basisS <;> rfl
    rw [hx0, Nat.zero_xor]
  refine ⟨hleA, hqstar_le, fun {f m} hm hfA halt => ?_, fun g hgA hle => ?_⟩
  · constructor
    · rintro ⟨m', hm', a', ha', hrep', hp'⟩
      have halt' := cert_altMat_of_rep c hbAlt ha' hrep'
      have heq := cert_coord_unique c hinj hm hm' (halt.symm.trans halt')
      rwa [heq]
    · intro hp
      obtain ⟨m', hm', a', ha', hrep'⟩ := (cert_mem_ambient_iff c hbLen _).mp hfA
      have halt' := cert_altMat_of_rep c hbAlt ha' hrep'
      have heq := cert_coord_unique c hinj hm hm' (halt.symm.trans halt')
      exact ⟨m, hm, a', ha', heq ▸ hrep', hp⟩
  · have hbit_ex : ∃ j < c.r1, lam.testBit j = true := by
      by_contra hnone; push Not at hnone
      have h0 : lam = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit]
        by_cases hk : k < c.r1
        · exact Bool.eq_false_iff.mpr (hnone k hk)
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlam_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    rcases hbit_ex with ⟨j, hj, hlam_j⟩
    let ej : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS (1 <<< j) 0))
    have hej_lt : 1 <<< j < 2 ^ c.r1 := by simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hj
    have hej_A : ej ∈ certAmbientSubspace c :=
      (cert_mem_ambient_iff c hbLen ej).mpr ⟨1 <<< j, hej_lt, 0, Submodule.zero_mem _, by rw [add_zero]⟩
    have hmem := hle hej_A
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨k, hk, s, hs, heq⟩
    rw [Submodule.mem_span_singleton] at hs
    rcases hs with ⟨γ, rfl⟩
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · simp only [zero_smul, add_zero] at heq
      rw [heq] at hk
      rcases hk with ⟨m', hm', a', ha', hrep', hp'⟩
      have halt_ej : altMat ej = natToAltMat c.d (xorList c.basisS (1 <<< j) 0) :=
        altMat_quadFunOfAlt (isAltMat_xorList hbAlt _)
      have halt' := cert_altMat_of_rep c hbAlt ha' hrep'
      have hm_eq := cert_coord_unique c hinj hej_lt hm' (halt_ej.symm.trans halt')
      rw [← hm_eq] at hp'
      have hz : (if parityNat c.r1 (lam &&& (1 <<< j)) false then (1 : ZMod 2) else 0) = 1 := by
        rw [parityNat_and_eq_dotProduct, dotProduct, Finset.sum_eq_single ⟨j, hj⟩]
        · simp [natToVec, hlam_j, Nat.shiftLeft_eq]
        · intro i _ hij
          have hne : j ≠ i.val := fun h => hij (Fin.ext h.symm)
          simp [natToVec, Nat.shiftLeft_eq, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hp'] at hz; exact absurd hz (by decide)
    · simp only [one_smul] at heq
      have hg_eq : g = ej + k := by
        rw [← heq, add_comm k g, add_assoc, f2fun_add_self, add_zero]
      exact hgA (hg_eq ▸ Submodule.add_mem _ hej_A (hleA hk))

private theorem cert_case1_sealed (c : Tier1Cert) (_hd_pos : 0 < c.d) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hinj : ∀ m < 2 ^ c.r1, natToAltMat c.d (xorList c.basisS m 0) = 0 → m = 0)
    (hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1)
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hokCase1 : (let eTT := mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))
      let limR1 := 1 <<< c.r1; let limD := 1 <<< c.d; let maskD := limD - 1
      let allOnes := (1 <<< limR1) - 1; let bitTTs := (List.range c.r1).map (bitTT c.r1)
      let rk2Masks := c.rk2Basis.map (·.1); let qstarTT := spanTT rk2Masks
      let covM6 := c.m6.foldl (fun acc q => acc ||| pf6TT eTT q) 0
      match c.case1 with
      | .univ lam =>
          0 < lam && lam < limR1 &&
          rk2Masks.all (fun b => !parityNat c.r1 (lam &&& b) false) &&
          ((covM6 ||| (allOnes ^^^ xorList bitTTs lam 0)) == allOnes)
      | .ch1 lam0 rk4Out ch1Planes =>
          let rk4TT := rk4Out.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
          let rk4Packed := rk4Out.map fun e => (e.1, xorList c.basisS e.1 0)
          let lookupSm (m : Nat) : Nat :=
            match rk4Packed.find? (fun p => p.1 == m) with | some p => p.2 | none => 0
          let wedgeBST := NatBST.ofList (ch1Planes.map fun (u, v, _, _) => wedgePacked c.d u v)
          let okRk4 := rk4Out.all fun (m, b4, colMasks) =>
            let Sm := lookupSm m
            m < limR1 && b4.length == 4 && b4.all (· < limD) && colMasks.length == c.d &&
            ((List.range c.d).zip colMasks).all (fun (j, cm) => ((Sm >>> (j <<< 4)) &&& maskD) == xorList b4 cm 0) &&
            let sp := (spanList b4 [0]).tail!
            sp.all fun x => sp.all fun y =>
              !(x < y && y < (x ^^^ y)) || wedgeBST.mem (wedgePacked c.d x y)
          let okPlanes := ch1Planes.all fun (u, v, lamp, kl) =>
            let Sg := wedgePacked c.d u v
            u < limD && v < limD && 0 < lamp && lamp < limR1 &&
            rk2Masks.all (fun b => !parityNat c.r1 (lamp &&& b) false) &&
            rk4Out.all fun (m, _, _) =>
              !parityNat c.r1 (lamp &&& m) false ||
              kl.any fun (m', q) => m' == m && quadValid c.d q && pf4Packed (lookupSm m ^^^ Sg) q
          0 < lam0 && lam0 < limR1 &&
          rk2Masks.all (fun b => !parityNat c.r1 (lam0 &&& b) false) &&
          ((covM6 ||| qstarTT ||| rk4TT) == allOnes) && okRk4 && okPlanes) = true)
    {u v : F2Fun c.d} (hu : u ∈ rk2Closure (certAmbientSubspace c))
    (hv : v ∈ rk2Closure (certAmbientSubspace c))
    (hgA : u * v ∉ certAmbientSubspace c) (hgP2 : u * v ∈ polySubspace c.d 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun c.d),
      rk2Closure (certAmbientSubspace c) ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (certAmbientSubspace c ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ certAmbientSubspace c ≤ W := by
  let g := u * v
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  have hqstar_le_A : certQstarSpace c ≤ certAmbientSubspace c := by
    rw [← hRk2Eq]
    apply sup_le
    · exact le_sup_left
    · apply Submodule.span_le.mpr; rintro f ⟨hfA, _⟩; exact hfA
  have huP2 : u ∈ polySubspace c.d 2 := hA_le_P2 (hqstar_le_A (hRk2Eq ▸ hu))
  have hvP2 : v ∈ polySubspace c.d 2 := hA_le_P2 (hqstar_le_A (hRk2Eq ▸ hv))
  have hg_ab : ∃ a_g b_g : F2Fun c.d, a_g ∈ affineSubspace c.d ∧ b_g ∈ affineSubspace c.d ∧ g = a_g * b_g := by
    rcases quad_prod_rigidity u v huP2 hvP2 hgP2 with h1 | ⟨α, β, cc, hlin⟩
    · exact h1
    · exfalso; apply hgA
      have hmem : α • u + β • v + cc • (1 : F2Fun c.d) ∈ certAmbientSubspace c :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ α (hqstar_le_A (hRk2Eq ▸ hu)))
          (Submodule.smul_mem _ β (hqstar_le_A (hRk2Eq ▸ hv))))
          (Submodule.smul_mem _ cc (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))
      exact hlin ▸ hmem
  rcases hg_ab with ⟨a_g, b_g, ha_g, hb_g, hg_eq⟩
  obtain ⟨ca, u_g, rfl⟩ := affineSubspace_eq_const_add_linForm ha_g
  obtain ⟨cb, v_g, rfl⟩ := affineSubspace_eq_const_add_linForm hb_g
  have halt_g : altMat g = wedgeMat u_g v_g := by
    rw [hg_eq]
    have hexp : (constFun ca + linForm u_g) * (constFun cb + linForm v_g) =
        linForm u_g * linForm v_g + (constFun (ca * cb) + ca • linForm v_g + cb • linForm u_g) := by
      funext x; simp [constFun]; ring
    rw [hexp, altMat_add, altMat_linForm_mul_linForm,
        altMat_eq_zero_of_affine (Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
          (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))),
        add_zero]
  have hrk_g : HasAltRankLe 2 (altMat g) := halt_g ▸ hasAltRankLe_wedgeMat u_g v_g
  have hcovM6_false : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      altMat f = natToAltMat c.d (xorList c.basisS m 0) → HasAltRankLe 4 (altMat f) →
      (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0).testBit m = false := by
    intro f m hm halt hrk4
    by_contra htrue
    have ht := Bool.eq_true_of_not_eq_false htrue
    rw [foldl_or_testBit] at ht
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at ht
    rcases ht with ⟨q, hq_mem, hq_bit⟩
    have hq_val := List.all_eq_true.mp hm6Valid q hq_mem
    have hpf := pf6TT_testBit hbLen hq_val hm
    rw [hq_bit, ← halt] at hpf; simp only [↓reduceIte] at hpf
    have h6 := six_le_finrank_colSpace_of_pfaff6_ne_zero (altMat_isAltMat f) (by rw [← hpf]; decide)
    unfold HasAltRankLe at hrk4; omega
  have hbuild_W : ∀ (lam : Nat), 0 < lam → lam < 2 ^ c.r1 →
      (c.rk2Basis.map (·.1)).all (fun b => !parityNat c.r1 (lam &&& b) false) = true →
      (∀ (f : F2Fun c.d) (a' b' : F2Fun c.d) (m : ℕ),
        m < 2 ^ c.r1 → f ∈ certAmbientSubspace c →
        a' ∈ affineSubspace c.d → b' ∈ affineSubspace c.d →
        f = a' * b' + g → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
        parityNat c.r1 (lam &&& m) false = false) →
      ∃ W : Submodule (ZMod 2) (F2Fun c.d),
        rk2Closure (certAmbientSubspace c) ⊔ Submodule.span (ZMod 2) {g} ≤ W ∧
        IsMulClosedIn (certAmbientSubspace c ⊔ Submodule.span (ZMod 2) {g}) W ∧
        ¬ certAmbientSubspace c ≤ W := by
    intro lam hlp hlt hperp hkill
    obtain ⟨hleA, hqs_le, hmem_iff, hnot_le_fn⟩ := certKerLam_props c hbLen hbAlt hinj hRk2Lt hlp hlt hperp
    have hnot_le : ¬ certAmbientSubspace c ≤ certKerLam c lam ⊔ Submodule.span (ZMod 2) {g} :=
      hnot_le_fn g hgA
    refine ⟨certKerLam c lam ⊔ Submodule.span (ZMod 2) {g},
      sup_le (le_trans (hRk2Eq ▸ hqs_le) le_sup_left) le_sup_right, ?_, hnot_le⟩
    intro x hx y hy hxyA
    have hW_P2 : certKerLam c lam ⊔ Submodule.span (ZMod 2) {g} ≤ polySubspace c.d 2 :=
      sup_le (le_trans hleA hA_le_P2) (Submodule.span_le.mpr (by rintro _ rfl; exact hgP2))
    have hAg_P2 : certAmbientSubspace c ⊔ Submodule.span (ZMod 2) {g} ≤ polySubspace c.d 2 :=
      sup_le hA_le_P2 (Submodule.span_le.mpr (by rintro _ rfl; exact hgP2))
    rcases quad_prod_rigidity x y (hW_P2 hx) (hW_P2 hy) (hAg_P2 hxyA) with ⟨a', b', ha', hb', hprod⟩ | ⟨α, β, cc, hlin⟩
    · rw [Submodule.mem_sup] at hxyA
      rcases hxyA with ⟨f, hfA, s, hs, hsum⟩
      rw [Submodule.mem_span_singleton] at hs
      rcases hs with ⟨γ, rfl⟩
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_smul, add_zero] at hsum
        have hf_rk2 : f ∈ rk2Closure (certAmbientSubspace c) :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨hfA, a', b', ha', hb', hsum.trans hprod⟩)
        rw [← hsum]
        exact Submodule.mem_sup_left (hqs_le (hRk2Eq ▸ hf_rk2))
      · simp only [one_smul] at hsum
        have hf_eq : f = a' * b' + g := by
          rw [← hprod, ← hsum, add_assoc, f2fun_add_self, add_zero]
        obtain ⟨m, hm, aff, haff, hrep⟩ := (cert_mem_ambient_iff c hbLen f).mp hfA
        have halt := cert_altMat_of_rep c hbAlt haff hrep
        have hpar := hkill f a' b' m hm hfA ha' hb' hf_eq halt
        have hf_ker : f ∈ certKerLam c lam := (hmem_iff hm hfA halt).mpr hpar
        rw [← hsum]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hf_ker)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton g)))
    · rw [hlin]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hx) (Submodule.smul_mem _ β hy))
        (Submodule.smul_mem _ cc (Submodule.mem_sup_left (hqs_le (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))))
  cases hc1 : c.case1 with
  | univ lam =>
      rw [hc1] at hokCase1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hokCase1
      rcases hokCase1 with ⟨⟨⟨hlp, hlt⟩, hperp⟩, hcov⟩
      refine hbuild_W lam hlp hlt hperp fun f a' b' m hm _ ha' hb' hf_eq halt => ?_
      have hrk4 : HasAltRankLe 4 (altMat f) := by
        rw [hf_eq, altMat_add]; exact hasAltRankLe_add (hasAltRankLe_aff_mul_aff ha' hb') hrk_g
      have h6f := hcovM6_false hm halt hrk4
      have hbit := congrArg (fun n => n.testBit m) hcov
      have hm_ltN : m < 2 ^ c.r1 := hm
      rw [Nat.testBit_or, h6f, Bool.false_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
          decide_eq_true hm_ltN, xorList_bitTTs_testBit hm] at hbit
      cases hp : parityNat c.r1 (lam &&& m) false
      · rfl
      · rw [hp] at hbit; simp at hbit
  | ch1 lam0 rk4Out ch1Planes =>
      rw [hc1] at hokCase1
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, Nat.one_mul] at hokCase1
      rcases hokCase1 with ⟨⟨⟨⟨⟨hl0p, hl0lt⟩, hl0perp⟩, hcov⟩, hokRk4⟩, hokPlanes⟩
      let uN := vecToNat u_g; let vN := vecToNat v_g
      have huN_lt : uN < 2 ^ c.d := vecToNat_lt u_g
      have hvN_lt : vN < 2 ^ c.d := vecToNat_lt v_g
      let Sg := wedgePacked c.d uN vN
      have halt_g_Sg : altMat g = natToAltMat c.d Sg := by
        rw [halt_g, natToAltMat_wedgePacked hd huN_lt hvN_lt, natToVec_vecToNat, natToVec_vecToNat]
      let rk4Packed := rk4Out.map fun e => (e.1, xorList c.basisS e.1 0)
      let lookupSm (m : Nat) : Nat :=
        match rk4Packed.find? (fun p => p.1 == m) with | some p => p.2 | none => 0
      have hlookup : ∀ (m : Nat) (b4 cm : List Nat), (m, b4, cm) ∈ rk4Out → lookupSm m = xorList c.basisS m 0 := by
        intro m b4 cm hmem
        have hex : ∃ p ∈ rk4Packed, (p.1 == m) = true :=
          ⟨(m, xorList c.basisS m 0), List.mem_map.mpr ⟨(m, b4, cm), hmem, rfl⟩, by simp⟩
        unfold lookupSm
        match hfn : rk4Packed.find? (fun p => p.1 == m) with
        | none =>
            rcases hex with ⟨p, hp, hpb⟩
            exact absurd (List.find?_eq_none.mp hfn p hp) (by simp [hpb])
        | some p =>
            have hpm := List.mem_of_find?_eq_some hfn
            have hp1_b := List.find?_some hfn
            have hp1 : p.1 = m := beq_iff_eq.mp hp1_b
            rcases List.mem_map.mp hpm with ⟨e, _, he_eq⟩
            simp only [hfn]
            rw [← he_eq] at hp1 ⊢
            exact congrArg (fun x => xorList c.basisS x 0) hp1
      by_cases hmatch : ∃ e ∈ ch1Planes, wedgePacked c.d e.1 e.2.1 = Sg
      · rcases hmatch with ⟨⟨u0, v0, lamp, kl⟩, he_mem, hSg_eq⟩
        have hokP := List.all_eq_true.mp hokPlanes _ he_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hokP
        rcases hokP with ⟨⟨⟨⟨⟨_, _⟩, hlpp⟩, hlplt⟩, hlpperp⟩, hklAll⟩
        refine hbuild_W lamp hlpp hlplt hlpperp fun f a' b' m hm hfA ha' hb' hf_eq halt => ?_
        by_contra hpar_t
        have hpar : parityNat c.r1 (lamp &&& m) false = true := Bool.eq_true_of_not_eq_false hpar_t
        have hrk4 : HasAltRankLe 4 (altMat f) := by
          rw [hf_eq, altMat_add]; exact hasAltRankLe_add (hasAltRankLe_aff_mul_aff ha' hb') hrk_g
        have h6f := hcovM6_false hm halt hrk4
        have hqsf : (spanTT (c.rk2Basis.map (·.1))).testBit m = false := by
          by_contra hqt
          have hq := Bool.eq_true_of_not_eq_false hqt
          rw [spanTT_testBit] at hq
          rcases hq with ⟨idx, _, rfl⟩
          have hz : (if parityNat c.r1 (lamp &&& xorList (c.rk2Basis.map (·.1)) idx 0) false then (1 : ZMod 2) else 0) = 0 := by
            rw [parityNat_and_eq_dotProduct, natToVec_xorList, dotProduct_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [dotProduct_smul, ← parityNat_and_eq_dotProduct]
            have hok := List.all_eq_true.mp hlpperp _ (List.getElem_mem j.isLt)
            simp only [Bool.not_eq_true'] at hok; rw [hok]; simp
          rw [hpar] at hz; exact absurd hz (by decide)
        have hbit := congrArg (fun n => n.testBit m) hcov
        rw [Nat.testBit_or, Nat.testBit_or, h6f, hqsf, Bool.false_or, Bool.false_or,
            Nat.testBit_two_pow_sub_one, decide_eq_true hm, foldl_or_testBit] at hbit
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
        rcases hbit with ⟨⟨m1, b4, cm⟩, hm1_mem, htb⟩
        have hm1_eq : m1 = m := by
          simp only [Nat.testBit_two_pow, decide_eq_true_eq] at htb; exact htb
        subst m1
        have hkl := List.all_eq_true.mp hklAll (m, b4, cm) hm1_mem
        simp only [hpar, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hkl
        rcases hkl with ⟨⟨m', q⟩, _, ⟨hm'_eq, hqval⟩, hpf4⟩
        have hSm := hlookup m b4 cm hm1_mem
        have hmat_eq : natToAltMat c.d (lookupSm m ^^^ wedgePacked c.d u0 v0) = altMat (a' * b') := by
          rw [hSm, hSg_eq, natToAltMat_xor, ← halt, ← halt_g_Sg, hf_eq, altMat_add, add_assoc]
          ext i j; simp [z2_add_self]
        have hpf_z2 := pf4Packed_z2 (S := lookupSm m ^^^ wedgePacked c.d u0 v0) hqval
        rw [hpf4, hmat_eq] at hpf_z2; simp only [↓reduceIte] at hpf_z2
        have h4 := four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat (a' * b'))
          (by rw [← hpf_z2]; decide)
        have h2 := hasAltRankLe_aff_mul_aff ha' hb'
        unfold HasAltRankLe at h2; omega
      · refine hbuild_W lam0 hl0p hl0lt hl0perp fun f a' b' m hm hfA ha' hb' hf_eq halt => ?_
        by_contra hpar_t
        have hpar : parityNat c.r1 (lam0 &&& m) false = true := Bool.eq_true_of_not_eq_false hpar_t
        have hrk4 : HasAltRankLe 4 (altMat f) := by
          rw [hf_eq, altMat_add]; exact hasAltRankLe_add (hasAltRankLe_aff_mul_aff ha' hb') hrk_g
        have h6f := hcovM6_false hm halt hrk4
        have hqsf : (spanTT (c.rk2Basis.map (·.1))).testBit m = false := by
          by_contra hqt
          have hq := Bool.eq_true_of_not_eq_false hqt
          rw [spanTT_testBit] at hq
          rcases hq with ⟨idx, _, rfl⟩
          have hz : (if parityNat c.r1 (lam0 &&& xorList (c.rk2Basis.map (·.1)) idx 0) false then (1 : ZMod 2) else 0) = 0 := by
            rw [parityNat_and_eq_dotProduct, natToVec_xorList, dotProduct_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [dotProduct_smul, ← parityNat_and_eq_dotProduct]
            have hok := List.all_eq_true.mp hl0perp _ (List.getElem_mem j.isLt)
            simp only [Bool.not_eq_true'] at hok; rw [hok]; simp
          rw [hpar] at hz; exact absurd hz (by decide)
        have hbit := congrArg (fun n => n.testBit m) hcov
        rw [Nat.testBit_or, Nat.testBit_or, h6f, hqsf, Bool.false_or, Bool.false_or,
            Nat.testBit_two_pow_sub_one, decide_eq_true hm, foldl_or_testBit] at hbit
        simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
        rcases hbit with ⟨⟨m1, b4, cm⟩, hm1_mem, htb⟩
        have hm1_eq : m1 = m := by
          simp only [Nat.testBit_two_pow, decide_eq_true_eq] at htb; exact htb
        subst m1
        have h4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat f)) := by
          have hb4 := congrArg (fun n => n.testBit m) hm4Cov
          have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
          rw [Nat.testBit_or, hqsf, Bool.or_false, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow_sub_one, decide_eq_true hm_ltN, foldl_or_testBit] at hb4
          simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hb4
          rcases hb4 with ⟨q, hq_mem, hq_bit⟩
          have hpf := pf4TT_testBit hbLen (List.all_eq_true.mp hm4Valid q hq_mem) hm
          rw [hq_bit, ← halt] at hpf; simp only [↓reduceIte] at hpf
          exact four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat f) (by rw [← hpf]; decide)
        obtain ⟨ca', wa', rfl⟩ := affineSubspace_eq_const_add_linForm ha'
        obtain ⟨cb', wb', rfl⟩ := affineSubspace_eq_const_add_linForm hb'
        have halt_ab : altMat ((constFun ca' + linForm wa') * (constFun cb' + linForm wb')) = wedgeMat wa' wb' := by
          have hexp : (constFun ca' + linForm wa') * (constFun cb' + linForm wb') =
              linForm wa' * linForm wb' + (constFun (ca' * cb') + ca' • linForm wb' + cb' • linForm wa') := by
            funext x; simp [constFun]; ring
          rw [hexp, altMat_add, altMat_linForm_mul_linForm,
              altMat_eq_zero_of_affine (Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
                (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))),
              add_zero]
        have halt_f_sum : altMat f = wedgeMat u_g v_g + wedgeMat wa' wb' := by
          rw [hf_eq, altMat_add, halt_ab, halt_g, add_comm]
        obtain ⟨hu_ne0, hu_col, hv_col⟩ := mem_colSpace_of_eq_sum_two_wedges halt_f_sum h4
        have hv_ne0 : v_g ≠ 0 := fun hv0 => hgA (by
          rw [show u * v = (constFun ca + linForm u_g) * (constFun cb + linForm v_g) from hg_eq, hv0, linForm_zero, add_zero]
          exact Submodule.mem_sup_left (by
            have : (constFun ca + linForm u_g) * constFun cb = constFun (ca * cb) + cb • linForm u_g := by
              funext x; simp [constFun]; ring
            rw [this]; exact Submodule.add_mem _ (constFun_mem_affineSubspace _) (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))))
        have huv_ne : u_g ≠ v_g := fun huv => hgA (by
          have h0 : altMat g = 0 := by rw [halt_g, huv, wedgeMat_self]
          obtain ⟨a_aff, ha_aff, hrep⟩ := eq_quadFunOfAlt_add_affine hgP2
          rw [hrep, h0, quadFunOfAlt_zero, zero_add]; exact Submodule.mem_sup_left ha_aff)
        have hok4 := List.all_eq_true.mp hokRk4 (m, b4, cm) hm1_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok4
        rcases hok4 with ⟨⟨⟨⟨⟨_, _⟩, hb4_lt⟩, hcm_len⟩, hcols⟩, hsp_bst⟩
        have hb4_lt' : ∀ b ∈ b4, b < 2 ^ c.d := fun b hb => by
          have := List.all_eq_true.mp hb4_lt b hb; simpa [Nat.shiftLeft_eq] using this
        have hcol_le : colSpace (altMat f) ≤
            Submodule.span (ZMod 2) (Set.range fun j : Fin b4.length => natToVec c.d (b4[j.val]'j.isLt)) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          have hpair_cm : (j.val, cm[j.val]'(by omega)) ∈ (List.range c.d).zip cm :=
            List.mem_iff_getElem.mpr ⟨j.val, by simp [hcm_len, j.isLt], by simp⟩
          have hcol_eq : ((lookupSm m >>> (j.val <<< 4)) &&& ((1 <<< c.d) - 1)) = xorList b4 (cm[j.val]'(by omega)) 0 := by
            have := beq_iff_eq.mp (List.all_eq_true.mp hcols _ hpair_cm)
            simpa [lookupSm, rk4Packed, Nat.shiftLeft_eq] using this
          have hcol_vec : (fun i : Fin c.d => altMat f i j) =
              natToVec c.d (xorList b4 (cm[j.val]'(by omega)) 0) := by
            funext i
            rw [← hcol_eq, (altMat_isAltMat f).2 i j, halt, ← hlookup m b4 cm hm1_mem]
            simp only [natToAltMat, Matrix.of_apply, natToVec, matBit, Nat.testBit_and,
              Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
              i.isLt, decide_true, Bool.and_true]
          dsimp only; rw [SetLike.mem_coe, hcol_vec, natToVec_xorList]
          exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        have huN_pos : 0 < uN := by
          by_contra h0; apply hu_ne0
          rw [← natToVec_vecToNat u_g, show vecToNat u_g = 0 by omega, natToVec_zero]
        have hvN_pos : 0 < vN := by
          by_contra h0; apply hv_ne0
          rw [← natToVec_vecToNat v_g, show vecToNat v_g = 0 by omega, natToVec_zero]
        have huvN_ne : uN ≠ vN := fun h => huv_ne (by
          rw [← natToVec_vecToNat u_g, ← natToVec_vecToNat v_g]; exact congrArg (natToVec c.d) h)
        obtain ⟨x, y, hx_in, hy_in, hxpos, hxy, hyxor⟩ := triple_min_two huN_pos hvN_pos huvN_ne
        have hmem_sp : ∀ w, (w = uN ∨ w = vN ∨ w = uN ^^^ vN) → 0 < w → w ∈ (spanList b4 [0]).tail! := by
          intro w hw hwpos
          apply mem_tail_of_mem_spanList_ne_zero _ (by omega)
          rcases hw with rfl | rfl | rfl
          · exact mem_spanList_of_mem_span hb4_lt' (hcol_le hu_col)
          · exact mem_spanList_of_mem_span hb4_lt' (hcol_le hv_col)
          · have hvec : vecToNat (u_g + v_g) = uN ^^^ vN := by
              apply natToVec_inj (vecToNat_lt _) (Nat.xor_lt_two_pow huN_lt hvN_lt)
              rw [natToVec_vecToNat, natToVec_xor, natToVec_vecToNat, natToVec_vecToNat]
            rw [← hvec]
            exact mem_spanList_of_mem_span hb4_lt' (Submodule.add_mem _ (hcol_le hu_col) (hcol_le hv_col))
        have hx_sp := hmem_sp x hx_in hxpos
        have hy_sp := hmem_sp y hy_in (by omega)
        have hbst := List.all_eq_true.mp (List.all_eq_true.mp hsp_bst x hx_sp) y hy_sp
        simp only [hxy, hyxor, decide_true] at hbst
        have hmem_map := NatBST.mem_ofList hbst
        have hxy_lt : x < 2 ^ c.d ∧ y < 2 ^ c.d := by
          constructor
          · rcases hx_in with rfl | rfl | rfl <;> [exact huN_lt; exact hvN_lt; exact Nat.xor_lt_two_pow huN_lt hvN_lt]
          · rcases hy_in with rfl | rfl | rfl <;> [exact huN_lt; exact hvN_lt; exact Nat.xor_lt_two_pow huN_lt hvN_lt]
        have hwm_eq : wedgeMat (natToVec c.d x) (natToVec c.d y) = wedgeMat (natToVec c.d uN) (natToVec c.d vN) := by
          have hxy_ne : x ≠ y := by omega
          rcases hx_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
          · exact absurd rfl hxy_ne
          · rfl
          · rw [natToVec_xor, wedgeMat_add_right, wedgeMat_self, zero_add]
          · exact wedgeMat_symm _ _
          · exact absurd rfl hxy_ne
          · rw [natToVec_xor, wedgeMat_add_right, wedgeMat_self, add_zero, wedgeMat_symm]
          · rw [natToVec_xor, wedgeMat_add_left, wedgeMat_self, zero_add, wedgeMat_symm]
          · rw [natToVec_xor, wedgeMat_add_left, wedgeMat_self, add_zero]
          · exact absurd rfl hxy_ne
        have hwp_eq : wedgePacked c.d x y = Sg :=
          wedgePacked_eq_of_wedgeMat_eq hd hxy_lt.1 hxy_lt.2 huN_lt hvN_lt hwm_eq
        rw [hwp_eq, List.mem_map] at hmem_map
        rcases hmem_map with ⟨e, he_mem, he_eq⟩
        exact hmatch ⟨e, he_mem, he_eq⟩

private theorem certQtrapSpace_le_ambient (c : Tier1Cert) :
    certQtrapSpace c ≤ certAmbientSubspace c := by
  apply sup_le le_sup_left
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  dsimp only; rw [SetLike.mem_coe]
  have hqt_map : certQtP c = (c.rk2Basis.map (·.1) ++ c.qprimeBasis).map (fun x => xorList c.basisS x 0) := by
    simp [certQtP, certQstarP, certQprimeP, List.map_append]
  have hmem : (certQtP c)[j.val]'j.isLt ∈
      (c.rk2Basis.map (·.1) ++ c.qprimeBasis).map (fun x => xorList c.basisS x 0) :=
    hqt_map ▸ List.getElem_mem j.isLt
  rw [List.mem_map] at hmem
  rcases hmem with ⟨m, _, hm_eq⟩
  rw [← hm_eq]
  exact Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span c.basisS m)

private theorem cert_typeF_sealed (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hqtrapDualIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ ∀ H ∈ c.qtrapDual, parityNat c.r1 (H &&& m) false = false))
    (hQuadsF : c.quadsF.all (quadOrdered c.d) = true)
    (hTF : checkTFLoop c.qtrapDual
      ((spanVecs ((certQtP c).map fun Ss => c.quadsF.map fun q =>
        deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) c.basisS 1 0)
        [c.quadsF.map (fun _ => 0)]).tail!) c.typeFWits = true)
    {x₀ y₀ f g : F2Fun c.d} {γ : ZMod 2}
    (hx₀ : x₀ ∈ certQtrapSpace c) (hy₀ : y₀ ∈ certQtrapSpace c)
    (hfA : f ∈ certAmbientSubspace c) (hgNotP2 : g ∉ polySubspace c.d 2)
    (heq : (x₀ + g) * y₀ = f + γ • g) :
    f ∈ certQtrapSpace c := by
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  let h : F2Fun c.d := f + γ • x₀
  let z : F2Fun c.d := y₀ + (1 + γ) • (1 : F2Fun c.d)
  have hhA : h ∈ certAmbientSubspace c :=
    Submodule.add_mem _ hfA (Submodule.smul_mem _ γ (certQtrapSpace_le_ambient c hx₀))
  have hzT : z ∈ certQtrapSpace c :=
    Submodule.add_mem _ hy₀ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (one_mem_affineSubspace c.d)))
  have hprod0 : h * z = 0 := by
    funext p
    have hp := congrFun heq p
    simp only [h, z, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at hp ⊢
    rcases z2_eq_zero_or_one γ with rfl | rfl <;> rcases z2_eq_zero_or_one (y₀ p) with hy | hy
    · rw [hy, mul_zero, zero_mul, add_zero] at hp; rw [← hp, hy, zero_mul, add_zero, zero_mul]
    · rw [hy, add_zero, mul_one, z2_add_self, mul_zero]
    · rw [hy, z2_add_self, zero_mul, add_zero, mul_zero]
    · rw [hy, mul_one, one_mul] at hp
      have hfx : f p + x₀ p = 0 := by
        calc f p + x₀ p = f p + x₀ p + (g p + g p) := by rw [z2_add_self, add_zero]
          _ = (f p + g p) + (x₀ p + g p) := by ring
          _ = (x₀ p + g p) + (x₀ p + g p) := by rw [← hp]
          _ = 0 := z2_add_self _
      rw [one_mul, hfx, zero_mul]
  have hz_ne0 : z ≠ 0 := by
    intro hz0
    rcases z2_eq_zero_or_one γ with rfl | rfl
    · have hy1 : y₀ = 1 := by
        have := congrArg (· + (1 : F2Fun c.d)) hz0
        simpa [z, add_assoc, f2fun_add_self] using this
      rw [hy1, mul_one, zero_smul, add_zero] at heq
      have hg_eq : g = f + x₀ := by
        rw [← heq, add_comm x₀ g, add_assoc, f2fun_add_self, add_zero]
      exact hgNotP2 (hg_eq ▸ hA_le_P2 (Submodule.add_mem _ hfA (certQtrapSpace_le_ambient c hx₀)))
    · have hy0 : y₀ = 0 := by simpa [z, z2_add_self] using hz0
      rw [hy0, mul_zero, one_smul] at heq
      have hg_eq : g = f := by
        have := congrArg (· + f) heq
        simpa [add_comm f g, add_assoc, f2fun_add_self] using this.symm
      exact hgNotP2 (hg_eq ▸ hA_le_P2 hfA)
  suffices hhT : h ∈ certQtrapSpace c by
    have hf_eq : f = h + γ • x₀ := by simp only [h, add_assoc, f2fun_add_self, add_zero]
    exact hf_eq ▸ Submodule.add_mem _ hhT (Submodule.smul_mem _ γ hx₀)
  by_cases hz1 : z = 1
  · rw [hz1, mul_one] at hprod0; rw [hprod0]; exact Submodule.zero_mem _
  · by_cases hzAff : z ∈ affineSubspace c.d
    · obtain ⟨a, ha, hmul⟩ := eq_mul_of_mul_eq_zero_quad (hA_le_P2 hhA) hzAff hz_ne0 hz1 hprod0
      have hh_rk2 : h ∈ rk2Closure (certAmbientSubspace c) :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨hhA, z + 1, a,
          Submodule.add_mem _ hzAff (one_mem_affineSubspace c.d), ha, hmul⟩)
      exact hQstarLe (hRk2Eq ▸ hh_rk2)
    · rw [certQtrapSpace, mem_quadSpan_iff] at hzT
      rcases hzT with ⟨iz, hiz, az, haz, hz_rep⟩
      have hiz_pos : 0 < iz := by
        by_contra h0; have hiz0 : iz = 0 := by omega
        subst hiz0
        have hx0 : xorList (certQtP c) 0 0 = 0 := by cases certQtP c <;> rfl
        rw [hx0, natToAltMat_zero, quadFunOfAlt_zero, zero_add] at hz_rep
        exact hzAff (hz_rep ▸ haz)
      obtain ⟨m, hm, ah, hah, hh_rep⟩ := (cert_mem_ambient_iff c hbLen h).mp hhA
      have halt_h := cert_altMat_of_rep c hbAlt hah hh_rep
      rw [hqtrapDualIff hm hhA halt_h]
      let tFBasis : List (List Nat) := (certQtP c).map fun Ss => c.quadsF.map fun q =>
        deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) c.basisS 1 0
      let zeroRowF := c.quadsF.map (fun _ => 0)
      have hsp := spanVecs_spec c.quadsF.length tFBasis (fun r hr => by
        simp only [tFBasis, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp)
        0 [zeroRowF] rfl (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [zeroRowF])
      have hne_nil : spanVecs tFBasis [zeroRowF] ≠ [] := by
        intro hnil; have hlen := hsp.1; rw [hnil, List.length_nil] at hlen
        have := Nat.two_pow_pos (0 + tFBasis.length); omega
      obtain ⟨r0, tailF, hsp_cons⟩ := List.exists_cons_of_ne_nil hne_nil
      have htail_eq : (spanVecs tFBasis [zeroRowF]).tail! = tailF := by rw [hsp_cons]; rfl
      have hiz_t : iz - 1 < tailF.length := by
        have hlen := hsp.1
        rw [hsp_cons, List.length_cons, zero_add] at hlen
        have htlen : tFBasis.length = (certQtP c).length := by simp [tFBasis]
        rw [htlen] at hlen; omega
      have hrow_eq : tailF[iz - 1]'hiz_t = (spanVecs tFBasis [zeroRowF]).getD iz [] := by
        rw [hsp_cons, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : iz ≠ 0)
        simp [hk]
      have haz1 : az ∈ polySubspace c.d 1 := polySubspace_one_eq_affineSubspace c.d ▸ haz
      have hah1 : ah ∈ polySubspace c.d 1 := polySubspace_one_eq_affineSubspace c.d ▸ hah
      have hrow_ann : ∀ (qIdx : ℕ) (hqIdx : qIdx < (tailF[iz - 1]'hiz_t).length),
          dotProduct (natToVec c.r1 ((tailF[iz - 1]'hiz_t)[qIdx]'hqIdx)) (natToVec c.r1 m) = 0 := by
        intro qIdx hqIdx
        have hrow_len : (tailF[iz - 1]'hiz_t).length = c.quadsF.length := by
          have hmem : tailF[iz - 1]'hiz_t ∈ spanVecs tFBasis [zeroRowF] := by
            rw [hsp_cons]; exact List.mem_cons_of_mem _ (List.getElem_mem hiz_t)
          exact hsp.2.1 _ hmem
        have hq_lt : qIdx < c.quadsF.length := hrow_len ▸ hqIdx
        let q := c.quadsF[qIdx]'hq_lt
        have hq_ord := List.all_eq_true.mp hQuadsF q (List.getElem_mem hq_lt)
        simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hq_ord
        rcases hq_ord with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
        set a : Fin c.d := ⟨q &&& 15, by omega⟩
        set b : Fin c.d := ⟨(q >>> 4) &&& 15, by omega⟩
        set cc : Fin c.d := ⟨(q >>> 8) &&& 15, by omega⟩
        set e : Fin c.d := ⟨(q >>> 12) &&& 15, by omega⟩
        have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
          have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
          have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
          have h3 : a ≠ e := fun h => by have := congrArg Fin.val h; simp [a, e] at this; omega
          have h4 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
          have h5 : b ≠ e := fun h => by have := congrArg Fin.val h; simp [b, e] at this; omega
          have h6 : cc ≠ e := fun h => by have := congrArg Fin.val h; simp [cc, e] at this; omega
          simp [h1, h2, h3, h4, h5, h6]
        have hval_eq : (tailF[iz - 1]'hiz_t)[qIdx]'hqIdx =
            deg4RowBitmask (xorList (certQtP c) iz 0) a.val b.val cc.val e.val c.basisS 1 0 := by
          rw [← getD_eq_getElem_nat hqIdx, hrow_eq,
              hsp.2.2 iz (by simp [tFBasis]; exact hiz) qIdx hq_lt]
          simp only [Nat.pow_zero, Nat.mod_one, List.getD_cons_zero, Nat.shiftRight_zero]
          have hz0 : zeroRowF.getD qIdx 0 = 0 := by
            rw [getD_eq_getElem_nat (by simp [zeroRowF]; exact hq_lt)]; simp [zeroRowF]
          rw [hz0, Nat.zero_xor]
          have hmap_eq : tFBasis.map (·.getD qIdx 0) =
              (certQtP c).map (fun Ss => deg4RowBitmask Ss a.val b.val cc.val e.val c.basisS 1 0) := by
            simp only [tFBasis, List.map_map]
            refine List.map_congr_left fun Ss _ => ?_
            simp only [Function.comp_apply]
            rw [getD_eq_getElem_nat (by simp; exact hq_lt), List.getElem_map]
          rw [hmap_eq, deg4RowBitmask_xorList]
        rw [hval_eq, ← hbLen, deg4RowBitmask_dotProduct, deg4Packed_z2 (a := a) (b := b) (c := cc) (e := e) hab hbc hce]
        have hzero4 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (h * z) = 0 := by
          rw [hprod0, map_zero]
        rw [hh_rep, hz_rep, add_mul, mul_add, mul_add, map_add, map_add, map_add] at hzero4
        have h1 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
            (quadFunOfAlt (natToAltMat c.d (xorList c.basisS m 0)) * az) = 0 :=
          anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
            (polySubspace_mul_mem_of_le (quadFunOfAlt_mem_polySubspace _) haz1 (by omega : 2 + 1 ≤ 3))
        have h2 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
            (ah * quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) iz 0))) = 0 :=
          anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
            (polySubspace_mul_mem_of_le hah1 (quadFunOfAlt_mem_polySubspace _) (by omega : 1 + 2 ≤ 3))
        have h3 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (ah * az) = 0 :=
          anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
            (polySubspace_mul_mem_of_le hah1 haz1 (by omega : 1 + 1 ≤ 3))
        rw [h1, h2, h3, add_zero, add_zero, add_zero] at hzero4
        exact hzero4
      intro H hH
      have hTF' : checkTFLoop c.qtrapDual tailF c.typeFWits = true := htail_eq ▸ hTF
      obtain ⟨w, hw⟩ := checkTFLoop_sound c.qtrapDual tailF c.typeFWits hTF' (iz - 1) hiz_t H hH
      have hz : (if parityNat c.r1 (H &&& m) false then (1 : ZMod 2) else 0) = 0 := by
        rw [parityNat_and_eq_dotProduct, ← hw, natToVec_xorList, sum_dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [smul_dotProduct, hrow_ann j.val j.isLt, smul_zero]
      cases hp : parityNat c.r1 (H &&& m) false
      · rfl
      · rw [hp] at hz; exact absurd hz (by decide)

private theorem mem_mkK0Basis_iff (d : ℕ) :
    ∀ (rks : List (Nat × Nat × Nat)) (sh x : Nat),
      x ∈ mkK0Basis d rks sh ↔
      ∃ j : Fin rks.length,
        x = (rks[j.val]'j.isLt).2.1 <<< (sh + j.val * d) ∨
        x = (rks[j.val]'j.isLt).2.2 <<< (sh + j.val * d)
  | [], sh, x => by simp [mkK0Basis]
  | (c0, a0, b0) :: rest, sh, x => by
      simp only [mkK0Basis, List.mem_cons, mem_mkK0Basis_iff d rest (sh + d) x]
      constructor
      · rintro (rfl | rfl | ⟨j, hj⟩)
        · exact ⟨⟨0, by simp⟩, Or.inl (by simp)⟩
        · exact ⟨⟨0, by simp⟩, Or.inr (by simp)⟩
        · refine ⟨⟨j.val + 1, by simp [j.isLt]⟩, ?_⟩
          have hexp : sh + d + j.val * d = sh + (j.val + 1) * d := by rw [Nat.add_mul, one_mul]; omega
          simpa [hexp] using hj
      · rintro ⟨j, hj⟩
        cases h : j.val with
        | zero =>
            simp only [h, zero_mul, add_zero, List.getElem_cons_zero] at hj
            rcases hj with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        | succ j' =>
            have hj' : j' < rest.length := by have := j.isLt; simp [h] at this; omega
            have hexp : sh + (j' + 1) * d = sh + d + j' * d := by rw [Nat.add_mul, one_mul]; omega
            simp only [h, List.getElem_cons_succ, hexp] at hj
            exact Or.inr (Or.inr ⟨⟨j', hj'⟩, hj⟩)

private theorem unflattenVec_natToVec_shift {m d a : ℕ} (ha : a < 2 ^ d) (j₀ j : Fin m) :
    unflattenVec (m := m) (d := d) (natToVec (m * d) (a <<< (j₀.val * d))) j =
    if j = j₀ then natToVec d a else 0 := by
  funext i
  simp only [unflattenVec, natToVec, Nat.testBit_shiftLeft]
  by_cases hj : j = j₀
  · subst hj
    have hle : j.val * d ≤ j.val * d + i.val := by omega
    simp [hle, natToVec]
  · simp only [hj, ↓reduceIte, Pi.zero_apply]
    have hfalse : (decide (j₀.val * d ≤ j.val * d + i.val) && a.testBit (j.val * d + i.val - j₀.val * d)) = false := by
      by_cases hlt : j.val < j₀.val
      · have h1 : j.val * d + i.val < j₀.val * d := by
          have : (j.val + 1) * d ≤ j₀.val * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        rw [decide_eq_false (by omega)]; rfl
      · have hgt : j₀.val < j.val := by
          by_contra hle; exact hj (Fin.ext (by omega))
        have h1 : d ≤ j.val * d + i.val - j₀.val * d := by
          have : (j₀.val + 1) * d ≤ j.val * d := Nat.mul_le_mul_right d (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) h1)), Bool.and_false]
    simp [hfalse]

private theorem cert_ker0_sound (c : Tier1Cert) (hd_pos : 0 < c.d) (hd : c.d ≤ 16)
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hokCommon : (!c.hasCommon || match c.rk2Basis with
      | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
      | _ => false) = true)
    (hTri : c.triples3.all (tripleOrdered c.d) = true)
    (hokKer0 : (let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
      let k0BasisBase := mkK0Basis c.d c.rk2Basis 0
      let k0Basis := if c.hasCommon then
          match c.rk2Basis with
          | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< c.d)]
          | _ => k0BasisBase
        else k0BasisBase
      checkRrefDual (c.rk2Basis.length * c.d) k0Basis c.ker0Pivs c.ker0Dual c.ker0Frees c.ker0FCombs &&
      c.ker0Dual.length == c.ker0Wits.length &&
      (c.ker0Dual.zip c.ker0Wits).all fun (E, w) => xorList ker0Rows w 0 == E) = true)
    (hokAllLps : (let allLpsBST := NatBST.ofList c.allLps
      c.allLps.all (fun lp => 0 < lp && lp < (1 <<< c.d)) &&
      c.rk2Basis.all (fun (_, aj, bj) =>
        (aj == 0 || allLpsBST.mem aj) && (bj == 0 || allLpsBST.mem bj) &&
        ((aj ^^^ bj) == 0 || allLpsBST.mem (aj ^^^ bj))) &&
      (!c.hasCommon || match c.rk2Basis with
        | (_, a0, b0) :: (_, _, b1) :: _ =>
            (spanList [a0, b0, b1] [0]).tail!.all (fun v => v == 0 || allLpsBST.mem v)
        | _ => false)) = true)
    (M : Fin c.rk2Basis.length → (Fin c.d → ZMod 2))
    (hP2 : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) ∈ polySubspace c.d 2) :
    (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) ∈ certQtrapSpace c ∧
    ∀ j : Fin c.rk2Basis.length, M j = 0 ∨ vecToNat (M j) ∈ c.allLps := by
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  have hrk2_lt : ∀ j : Fin c.rk2Basis.length,
      (c.rk2Basis[j.val]'j.isLt).2.1 < 2 ^ c.d ∧ (c.rk2Basis[j.val]'j.isLt).2.2 < 2 ^ c.d := by
    intro j
    have hpair : (c.rk2Basis[j.val]'j.isLt, (certQstarP c)[j.val]'(by rw [hqlen]; exact j.isLt)) ∈
        c.rk2Basis.zip (certQstarP c) :=
      List.mem_iff_getElem.mpr ⟨j.val, by simp [hqlen, j.isLt], by simp⟩
    have hok := List.all_eq_true.mp hokRk2 _ hpair
    rcases hrel : c.rk2Basis[j.val]'j.isLt with ⟨cj, aj, bj⟩
    rw [hrel] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
    exact ⟨hok.1.1.2, hok.1.2⟩
  dsimp only at hokKer0 hokAllLps
  simp only [Bool.and_eq_true, beq_iff_eq] at hokKer0 hokAllLps
  rcases hokKer0 with ⟨⟨hRref, hDualLen⟩, hDualWits⟩
  rcases hokAllLps with ⟨⟨_, hRk2Lps⟩, hComLps⟩
  let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
  let k0BasisBase := mkK0Basis c.d c.rk2Basis 0
  let k0Basis := if c.hasCommon then
      match c.rk2Basis with
      | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< c.d)]
      | _ => k0BasisBase
    else k0BasisBase
  have hrow_ann : ∀ r ∈ ker0Rows, dotProduct (natToVec (c.rk2Basis.length * c.d) r) (flattenVec hd_pos M) = 0 := by
    intro r hr
    rw [List.mem_map] at hr
    rcases hr with ⟨tri, htri_mem, rfl⟩
    have htri := List.all_eq_true.mp hTri tri htri_mem
    have htri' := htri
    simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri'
    rcases htri' with ⟨⟨hab, hbc⟩, hcd⟩
    set a : Fin c.d := ⟨tri &&& 15, by omega⟩
    set b : Fin c.d := ⟨(tri >>> 4) &&& 15, by omega⟩
    set cc : Fin c.d := ⟨(tri >>> 8) &&& 15, by omega⟩
    have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
      have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
      have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
      have h3 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
      simp [h1, h2, h3]
    have hdot := packKer0Row_dotProduct (d := c.d) (tri := tri) hd_pos htri (certQstarP c)
      (fun j => M (finCongr hqlen j))
    have hcast : dotProduct (natToVec (c.rk2Basis.length * c.d) (packKer0Row c.d tri (certQstarP c) 0 0))
        (flattenVec hd_pos M) =
        dotProduct (natToVec ((certQstarP c).length * c.d) (packKer0Row c.d tri (certQstarP c) 0 0))
          (flattenVec hd_pos (fun j => M (finCongr hqlen j))) := by
      simp only [dotProduct]
      rw [← Equiv.sum_comp (finCongr (by rw [hqlen] : (certQstarP c).length * c.d = c.rk2Basis.length * c.d))]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp [natToVec, flattenVec]
    rw [hcast, hdot, ← Equiv.sum_comp (finCongr hqlen).symm]
    have hzero3 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
        (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hP2
    rw [map_sum] at hzero3
    rw [← hzero3]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [finCongr_symm_apply]
    rw [d3RowPacked_dotProduct htri, certQTilde_j_eq c j, add_mul, map_add]
    have hll : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
        (linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by simp [certQstarDiags]))) * linForm (M j)) = 0 :=
      anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
        (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega : 1 + 1 ≤ 2))
    rw [hll, add_zero]; rfl
  have hAnnDual : ∀ E ∈ c.ker0Dual, dotProduct (natToVec (c.rk2Basis.length * c.d) E) (flattenVec hd_pos M) = 0 := by
    intro E hE
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hE
    have hpair : (c.ker0Dual[idx], c.ker0Wits[idx]'(by omega)) ∈ c.ker0Dual.zip c.ker0Wits :=
      List.mem_iff_getElem.mpr ⟨idx, by simp [← hDualLen, hidx], by simp⟩
    have heq := beq_iff_eq.mp (List.all_eq_true.mp hDualWits _ hpair)
    dsimp only at heq
    rw [← heq, natToVec_xorList, sum_dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_dotProduct, hrow_ann _ (List.getElem_mem k.isLt), smul_zero]
  have hmem_k0 : flattenVec hd_pos M ∈
      Submodule.span (ZMod 2) (Set.range fun idx : Fin k0Basis.length =>
        natToVec (c.rk2Basis.length * c.d) (k0Basis[idx.val]'idx.isLt)) :=
    checkRrefDual_sound hRref hAnnDual
  let sliceSpace : Fin c.rk2Basis.length → Submodule (ZMod 2) (Fin c.d → ZMod 2) := fun j =>
    if c.hasCommon = true ∧ j.val < 2 then
      match c.rk2Basis with
      | (_, a0, b0) :: (_, _, b1) :: _ =>
          Submodule.span (ZMod 2) (Set.range fun k : Fin 3 => natToVec c.d ([a0, b0, b1][k.val]'k.isLt))
      | _ => ⊥
    else
      Submodule.span (ZMod 2) (Set.range fun k : Fin 2 =>
        natToVec c.d ([(c.rk2Basis[j.val]'j.isLt).2.1, (c.rk2Basis[j.val]'j.isLt).2.2][k.val]'k.isLt))
  have hslice_base : ∀ (j₀ : Fin c.rk2Basis.length) (x : Nat),
      (x = (c.rk2Basis[j₀.val]'j₀.isLt).2.1 ∨ x = (c.rk2Basis[j₀.val]'j₀.isLt).2.2) →
      natToVec c.d x ∈ sliceSpace j₀ := by
    intro j₀ x hx
    dsimp only [sliceSpace]
    split_ifs with hcj
    · rcases hcj with ⟨hcom, hj2⟩
      rw [hcom] at hokCommon; simp only [Bool.not_true, Bool.false_or] at hokCommon
      match hrk : c.rk2Basis with
      | (_, a0, b0) :: (_, a1, b1) :: rest =>
          rw [hrk] at hokCommon
          have ha_eq : a0 = a1 := beq_iff_eq.mp hokCommon
          have h01 : j₀.val = 0 ∨ j₀.val = 1 := by omega
          rcases h01 with h0 | h1
          · simp only [hrk, h0, List.getElem_cons_zero] at hx
            rcases hx with rfl | rfl
            · exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
            · exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
          · simp only [hrk, h1, List.getElem_cons_succ, List.getElem_cons_zero] at hx
            rcases hx with rfl | rfl
            · rw [← ha_eq]; exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
            · exact Submodule.subset_span ⟨⟨2, by omega⟩, rfl⟩
      | [] => rw [hrk] at hokCommon; simp at hokCommon
      | [_] => rw [hrk] at hokCommon; simp at hokCommon
    · rcases hx with rfl | rfl
      · exact Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
  have hind : ∀ v ∈ Submodule.span (ZMod 2) (Set.range fun idx : Fin k0Basis.length =>
        natToVec (c.rk2Basis.length * c.d) (k0Basis[idx.val]'idx.isLt)),
      (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec v j)) ∈ certQtrapSpace c ∧
      ∀ j : Fin c.rk2Basis.length, unflattenVec v j ∈ sliceSpace j := by
    intro v hv
    refine Submodule.span_induction
      (p := fun w _ =>
        (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec w j)) ∈ certQtrapSpace c ∧
        ∀ j : Fin c.rk2Basis.length, unflattenVec w j ∈ sliceSpace j) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨idx, rfl⟩
      have hmem_k : k0Basis[idx.val]'idx.isLt ∈ k0Basis := List.getElem_mem idx.isLt
      have hbase_ok : ∀ b ∈ k0BasisBase,
          (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
            linForm (unflattenVec (natToVec (c.rk2Basis.length * c.d) b) j)) ∈ certQtrapSpace c ∧
          ∀ j : Fin c.rk2Basis.length, unflattenVec (natToVec (c.rk2Basis.length * c.d) b) j ∈ sliceSpace j := by
        intro b hb
        rw [mem_mkK0Basis_iff] at hb
        rcases hb with ⟨j₀, rfl | rfl⟩
        · have hxlt : (c.rk2Basis[j₀.val]'j₀.isLt).2.1 < 2 ^ c.d := (hrk2_lt j₀).1
          have hunf : ∀ j, unflattenVec (natToVec (c.rk2Basis.length * c.d)
              ((c.rk2Basis[j₀.val]'j₀.isLt).2.1 <<< (0 + j₀.val * c.d))) j =
              if j = j₀ then natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.1 else 0 := fun j => by
            simpa only [zero_add] using unflattenVec_natToVec_shift (m := c.rk2Basis.length) hxlt j₀ j
          constructor
          · simp_rw [hunf]
            rw [Finset.sum_eq_single j₀]
            · simp only [↓reduceIte]
              rw [certQTilde_two_pow_rk2 c hd hokRk2 j₀]
              have hsq : (linForm (natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.1) *
                  linForm (natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.2)) *
                  linForm (natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.1) =
                  certQTilde c (1 <<< j₀.val) := by
                rw [certQTilde_two_pow_rk2 c hd hokRk2 j₀, mul_right_comm, f2fun_mul_self]
              rw [hsq]; exact certQTilde_mem_qtrap c _
            · intro j _ hjj; simp [hjj, linForm_zero]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · intro j; rw [hunf j]; split_ifs with hj
            · subst hj; exact hslice_base j _ (Or.inl rfl)
            · exact Submodule.zero_mem _
        · have hxlt : (c.rk2Basis[j₀.val]'j₀.isLt).2.2 < 2 ^ c.d := (hrk2_lt j₀).2
          have hunf : ∀ j, unflattenVec (natToVec (c.rk2Basis.length * c.d)
              ((c.rk2Basis[j₀.val]'j₀.isLt).2.2 <<< (0 + j₀.val * c.d))) j =
              if j = j₀ then natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.2 else 0 := fun j => by
            simpa only [zero_add] using unflattenVec_natToVec_shift (m := c.rk2Basis.length) hxlt j₀ j
          constructor
          · simp_rw [hunf]
            rw [Finset.sum_eq_single j₀]
            · simp only [↓reduceIte]
              have hsq : certQTilde c (1 <<< j₀.val) *
                  linForm (natToVec c.d (c.rk2Basis[j₀.val]'j₀.isLt).2.2) =
                  certQTilde c (1 <<< j₀.val) := by
                rw [certQTilde_two_pow_rk2 c hd hokRk2 j₀, mul_assoc, f2fun_mul_self]
              rw [hsq]; exact certQTilde_mem_qtrap c _
            · intro j _ hjj; simp [hjj, linForm_zero]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · intro j; rw [hunf j]; split_ifs with hj
            · subst hj; exact hslice_base j _ (Or.inr rfl)
            · exact Submodule.zero_mem _
      by_cases hcom : c.hasCommon = true
      · rw [hcom] at hokCommon; simp only [Bool.not_true, Bool.false_or] at hokCommon
        have hrk_ex : ∃ c0 a0 b0 c1 a1 b1 rest, c.rk2Basis = (c0, a0, b0) :: (c1, a1, b1) :: rest := by
          cases hrk : c.rk2Basis with
          | nil => rw [hrk] at hokCommon; simp at hokCommon
          | cons x xs =>
              cases xs with
              | nil => rw [hrk] at hokCommon; simp at hokCommon
              | cons y rest => exact ⟨x.1, x.2.1, x.2.2, y.1, y.2.1, y.2.2, rest, rfl⟩
        rcases hrk_ex with ⟨c0, a0, b0, c1, a1, b1, rest, hrk⟩
        have hk0_eq : k0Basis = k0BasisBase ++ [b1 ||| (b0 <<< c.d)] := by
          simp only [k0Basis, hcom, ↓reduceIte, hrk]
        have hmem_k' : k0Basis[idx.val]'idx.isLt ∈ k0BasisBase ++ [b1 ||| (b0 <<< c.d)] := hk0_eq ▸ hmem_k
        rw [List.mem_append, List.mem_singleton] at hmem_k'
        rcases hmem_k' with hmem_b | hmem_e
        · exact hbase_ok _ hmem_b
        · dsimp only
          rw [hmem_e]
          rw [hrk] at hokCommon
          have ha_eq : a0 = a1 := beq_iff_eq.mp hokCommon
          have hlen2 : 2 ≤ c.rk2Basis.length := by simp [hrk]
          have hb0_lt : b0 < 2 ^ c.d := by
            have := (hrk2_lt ⟨0, by omega⟩).2; simpa [hrk] using this
          have hb1_lt : b1 < 2 ^ c.d := by
            have := (hrk2_lt ⟨1, by omega⟩).2; simpa [hrk] using this
          have hor_eq : b1 ||| (b0 <<< c.d) = (b1 <<< (0 * c.d)) ^^^ (b0 <<< (1 * c.d)) := by
            apply Nat.eq_of_testBit_eq; intro k
            simp only [Nat.testBit_or, Nat.testBit_xor, zero_mul, Nat.shiftLeft_zero, one_mul, Nat.testBit_shiftLeft]
            by_cases hkd : k < c.d
            · rw [decide_eq_false (by omega)]; simp
            · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
              simp
          have hunf : ∀ j : Fin c.rk2Basis.length,
              unflattenVec (natToVec (c.rk2Basis.length * c.d) (b1 ||| (b0 <<< c.d))) j =
              (if j = ⟨0, by omega⟩ then natToVec c.d b1 else 0) +
              (if j = ⟨1, by omega⟩ then natToVec c.d b0 else 0) := fun j => by
            rw [hor_eq, natToVec_xor]
            change unflattenVec (natToVec (c.rk2Basis.length * c.d) (b1 <<< (0 * c.d))) j +
                   unflattenVec (natToVec (c.rk2Basis.length * c.d) (b0 <<< (1 * c.d))) j = _
            rw [unflattenVec_natToVec_shift (m := c.rk2Basis.length) hb1_lt ⟨0, by omega⟩ j,
                unflattenVec_natToVec_shift (m := c.rk2Basis.length) hb0_lt ⟨1, by omega⟩ j]
          constructor
          · simp_rw [hunf, linForm_add, mul_add, Finset.sum_add_distrib]
            have h0 : (∑ j : Fin c.rk2Basis.length,
                certQTilde c (1 <<< j.val) * linForm (if j = ⟨0, by omega⟩ then natToVec c.d b1 else 0)) =
                certQTilde c (1 <<< 0) * linForm (natToVec c.d b1) := by
              rw [Finset.sum_eq_single ⟨0, by omega⟩]
              · simp
              · intro j _ hne; simp [hne, linForm_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            have h1 : (∑ j : Fin c.rk2Basis.length,
                certQTilde c (1 <<< j.val) * linForm (if j = ⟨1, by omega⟩ then natToVec c.d b0 else 0)) =
                certQTilde c (1 <<< 1) * linForm (natToVec c.d b0) := by
              rw [Finset.sum_eq_single ⟨1, by omega⟩]
              · simp
              · intro j _ hne; simp [hne, linForm_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h0, h1, certQTilde_two_pow_rk2 c hd hokRk2 ⟨0, by omega⟩,
                certQTilde_two_pow_rk2 c hd hokRk2 ⟨1, by omega⟩]
            have heq0 : (c.rk2Basis[0]'(by omega)).2.1 = a0 ∧ (c.rk2Basis[0]'(by omega)).2.2 = b0 := by simp [hrk]
            have heq1 : (c.rk2Basis[1]'(by omega)).2.1 = a0 ∧ (c.rk2Basis[1]'(by omega)).2.2 = b1 := by simp [hrk, ha_eq]
            rw [heq0.1, heq0.2, heq1.1, heq1.2]
            have hzero : linForm (natToVec c.d a0) * linForm (natToVec c.d b0) * linForm (natToVec c.d b1) +
                linForm (natToVec c.d a0) * linForm (natToVec c.d b1) * linForm (natToVec c.d b0) = 0 := by
              have : linForm (natToVec c.d a0) * linForm (natToVec c.d b1) * linForm (natToVec c.d b0) =
                  linForm (natToVec c.d a0) * linForm (natToVec c.d b0) * linForm (natToVec c.d b1) := by ring
              rw [this, f2fun_add_self]
            rw [hzero]; exact Submodule.zero_mem _
          · intro j; rw [hunf j]
            by_cases hj0 : j = ⟨0, by omega⟩
            · subst hj0
              have hne : (⟨0, by omega⟩ : Fin c.rk2Basis.length) ≠ ⟨1, by omega⟩ := by intro h; simp at h
              simp only [↓reduceIte, hne, add_zero, sliceSpace, hcom, true_and, hrk]
              exact Submodule.subset_span ⟨⟨2, by omega⟩, rfl⟩
            · by_cases hj1 : j = ⟨1, by omega⟩
              · subst hj1
                simp only [hj0, ↓reduceIte, zero_add, sliceSpace, hcom, true_and, hrk]
                exact Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
              · simp only [hj0, hj1, ↓reduceIte, add_zero]; exact Submodule.zero_mem _
      · have hcom_f : c.hasCommon = false := Bool.eq_false_iff.mpr hcom
        have hk0_eq : k0Basis = k0BasisBase := by simp [k0Basis, hcom_f]
        exact hbase_ok _ (hk0_eq ▸ hmem_k)
    · refine ⟨?_, fun j => Submodule.zero_mem _⟩
      have h0 : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
          linForm (unflattenVec (0 : Fin (c.rk2Basis.length * c.d) → ZMod 2) j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have : unflattenVec (0 : Fin (c.rk2Basis.length * c.d) → ZMod 2) j = 0 := rfl
          rw [this, linForm_zero, mul_zero]
      rw [h0]; exact Submodule.zero_mem _
    · rintro w₁ w₂ _ _ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
      have hunf_add : ∀ j, unflattenVec (w₁ + w₂) j = unflattenVec w₁ j + unflattenVec w₂ j := fun j => rfl
      refine ⟨?_, fun j => by rw [hunf_add]; exact Submodule.add_mem _ (h1b j) (h2b j)⟩
      have hsum_add : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec (w₁ + w₂) j)) =
          (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec w₁ j)) +
          (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec w₂ j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hunf_add, linForm_add, mul_add]
      rw [hsum_add]; exact Submodule.add_mem _ h1a h2a
    · rintro r w _ ⟨ha, hb⟩
      have hunf_smul : ∀ j, unflattenVec (r • w) j = r • unflattenVec w j := fun j => rfl
      refine ⟨?_, fun j => by rw [hunf_smul]; exact Submodule.smul_mem _ r (hb j)⟩
      have hsum_smul : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec (r • w) j)) =
          r • (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (unflattenVec w j)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hunf_smul, linForm_smul, mul_smul_comm]
      rw [hsum_smul]; exact Submodule.smul_mem _ r ha
  obtain ⟨hsum_qt, hslice⟩ := hind _ hmem_k0
  rw [unflattenVec_flattenVec] at hsum_qt
  refine ⟨hsum_qt, fun j => ?_⟩
  have hmj : M j ∈ sliceSpace j := by simpa [unflattenVec_flattenVec] using hslice j
  by_cases h0 : M j = 0
  · exact Or.inl h0
  · right
    have hvne : vecToNat (M j) ≠ 0 := fun hv0 => h0 (by rw [← natToVec_vecToNat (M j), hv0, natToVec_zero])
    dsimp only [sliceSpace] at hmj
    split_ifs at hmj with hcj
    · rcases hcj with ⟨hcom, hj2⟩
      rw [hcom] at hComLps; simp only [Bool.not_true, Bool.false_or] at hComLps
      match hrk : c.rk2Basis with
      | (_, a0, b0) :: (_, a1, b1) :: rest =>
          rw [hrk] at hmj hComLps
          have hlen2 : 2 ≤ c.rk2Basis.length := by simp [hrk]
          have ha0_lt : a0 < 2 ^ c.d := by have := (hrk2_lt ⟨0, by omega⟩).1; simpa [hrk] using this
          have hb0_lt : b0 < 2 ^ c.d := by have := (hrk2_lt ⟨0, by omega⟩).2; simpa [hrk] using this
          have hb1_lt : b1 < 2 ^ c.d := by have := (hrk2_lt ⟨1, by omega⟩).2; simpa [hrk] using this
          have hlt3 : ∀ b ∈ [a0, b0, b1], b < 2 ^ c.d := by
            intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl <;> assumption
          have hmem_sp := mem_tail_of_mem_spanList_ne_zero (mem_spanList_of_mem_span hlt3 hmj) hvne
          have hok := List.all_eq_true.mp hComLps _ hmem_sp
          simp only [Bool.or_eq_true, beq_iff_eq, hvne, false_or] at hok
          exact NatBST.mem_ofList hok
      | [] => rw [hrk] at hComLps; simp at hComLps
      | [_] => rw [hrk] at hComLps; simp at hComLps
    · have hlt2 : ∀ b ∈ [(c.rk2Basis[j.val]'j.isLt).2.1, (c.rk2Basis[j.val]'j.isLt).2.2], b < 2 ^ c.d := by
        intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact (hrk2_lt j).1
        · exact (hrk2_lt j).2
      have hmem_sp := mem_tail_of_mem_spanList_ne_zero (mem_spanList_of_mem_span hlt2 hmj) hvne
      have hok := List.all_eq_true.mp hRk2Lps _ (List.getElem_mem j.isLt)
      rcases hrel : c.rk2Basis[j.val]'j.isLt with ⟨cj, aj, bj⟩
      rw [hrel] at hok hmem_sp
      dsimp only at hmem_sp
      have hsp_eq : (spanList [aj, bj] [0]).tail! = [aj, bj, aj ^^^ bj] := by
        simp [spanList, Nat.xor_comm]
      rw [hsp_eq, List.mem_cons, List.mem_cons, List.mem_singleton] at hmem_sp
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      rcases hmem_sp with h | h | h
      · rw [h] at hvne ⊢
        rcases hok.1.1 with h0 | h1
        · exact absurd h0 hvne
        · exact NatBST.mem_ofList h1
      · rw [h] at hvne ⊢
        rcases hok.1.2 with h0 | h1
        · exact absurd h0 hvne
        · exact NatBST.mem_ofList h1
      · rw [h] at hvne ⊢
        rcases hok.2 with h0 | h1
        · exact absurd h0 hvne
        · exact NatBST.mem_ofList h1

private theorem cert_kill_rk2 (c : Tier1Cert)
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    {h : F2Fun c.d} (hhA : h ∈ certAmbientSubspace c)
    {u v : Fin c.d → ZMod 2} (halt : altMat h = wedgeMat u v) :
    h ∈ certQtrapSpace c := by
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  obtain ⟨a, ha, hrep⟩ := eq_quadFunOfAlt_add_affine (hA_le_P2 hhA)
  have huv_eq : linForm u * linForm v = quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v) :=
    linForm_mul_linForm_eq u v
  have hlin_mem : linForm u * linForm v ∈ certAmbientSubspace c := by
    have heq : linForm u * linForm v = h + (a + linForm (hadamardVec u v)) := by
      rw [hrep, halt, huv_eq]
      calc quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v)
          = quadFunOfAlt (wedgeMat u v) + (a + a) + linForm (hadamardVec u v) := by rw [f2fun_add_self, add_zero]
        _ = (quadFunOfAlt (wedgeMat u v) + a) + (a + linForm (hadamardVec u v)) := by ring
    rw [heq]
    exact Submodule.add_mem _ hhA (Submodule.mem_sup_left (Submodule.add_mem _ ha (linForm_mem_affineSubspace _)))
  have hrk2 : linForm u * linForm v ∈ rk2Closure (certAmbientSubspace c) :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨hlin_mem, linForm u, linForm v,
      linForm_mem_affineSubspace u, linForm_mem_affineSubspace v, rfl⟩)
  have hqt : linForm u * linForm v ∈ certQtrapSpace c := hQstarLe (hRk2Eq ▸ hrk2)
  have hh_eq : h = linForm u * linForm v + (a + linForm (hadamardVec u v)) := by
    rw [hrep, halt, huv_eq]
    calc quadFunOfAlt (wedgeMat u v) + a
        = quadFunOfAlt (wedgeMat u v) + (linForm (hadamardVec u v) + linForm (hadamardVec u v)) + a := by
            rw [f2fun_add_self, add_zero]
      _ = (quadFunOfAlt (wedgeMat u v) + linForm (hadamardVec u v)) + (a + linForm (hadamardVec u v)) := by ring
  rw [hh_eq]
  exact Submodule.add_mem _ hqt (Submodule.mem_sup_left (Submodule.add_mem _ ha (linForm_mem_affineSubspace _)))

private theorem cert_kill_rk4_allLps (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (_hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true))
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hRk4Cov : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) |||
        c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0) = (1 <<< (1 <<< c.r1)) - 1)
    (hRk4Wits : c.rk4OutTrap.all (fun (m, ws) =>
      let Sm := xorList c.basisS m 0
      m < (1 <<< c.r1) && ws.length == c.allLps.length &&
      (c.allLps.zip ws).all fun (lp, w) =>
        w < (1 <<< c.d) &&
        parityNat c.d (lp &&& w) false &&
        (List.range c.d).all fun i =>
          !parityNat c.d (((Sm >>> (i <<< 4)) &&& ((1 <<< c.d) - 1)) &&& w) false) = true)
    (hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true)
    {h : F2Fun c.d} (hhA : h ∈ certAmbientSubspace c)
    {lp : ℕ} (hlp : lp ∈ c.allLps) {v1 v2 v3 : Fin c.d → ZMod 2}
    (halt : altMat h = wedgeMat (natToVec c.d lp) v1 + wedgeMat v2 v3) :
    h ∈ certQtrapSpace c := by
  by_contra hnot
  obtain ⟨m, hm, a, ha, hrep⟩ := (cert_mem_ambient_iff c hbLen h).mp hhA
  have halt_m := cert_altMat_of_rep c hbAlt ha hrep
  have hqt_f : (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = false := by
    by_contra ht
    exact hnot ((hQtrapIff hm hhA halt_m).mpr (Bool.eq_true_of_not_eq_false ht))
  have hqs_f : (spanTT (c.rk2Basis.map (·.1))).testBit m = false := by
    by_contra ht
    have hqt := hQstarTTLe m hm (Bool.eq_true_of_not_eq_false ht)
    rw [hqt_f] at hqt; contradiction
  have hrk4 : HasAltRankLe 4 (altMat h) := by
    rw [halt]; exact hasAltRankLe_add (hasAltRankLe_wedgeMat _ _) (hasAltRankLe_wedgeMat _ _)
  have h6f : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0).testBit m = false := by
    by_contra h6t
    have h6 := Bool.eq_true_of_not_eq_false h6t
    rw [foldl_or_testBit] at h6
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at h6
    rcases h6 with ⟨q, hq_mem, hq_bit⟩
    have hpf := pf6TT_testBit hbLen (List.all_eq_true.mp hm6Valid q hq_mem) hm
    rw [hq_bit, ← halt_m] at hpf; simp only [↓reduceIte] at hpf
    have h6r := six_le_finrank_colSpace_of_pfaff6_ne_zero (altMat_isAltMat h) (by rw [← hpf]; decide)
    unfold HasAltRankLe at hrk4; omega
  have h4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat h)) := by
    have hb4 := congrArg (fun n => n.testBit m) hm4Cov
    have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
    rw [Nat.testBit_or, hqs_f, Bool.or_false, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow_sub_one, decide_eq_true hm_ltN, foldl_or_testBit] at hb4
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hb4
    rcases hb4 with ⟨q, hq_mem, hq_bit⟩
    have hpf := pf4TT_testBit hbLen (List.all_eq_true.mp hm4Valid q hq_mem) hm
    rw [hq_bit, ← halt_m] at hpf; simp only [↓reduceIte] at hpf
    exact four_le_finrank_colSpace_of_pfaff4_ne_zero (altMat_isAltMat h) (by rw [← hpf]; decide)
  have hbit := congrArg (fun n => n.testBit m) hRk4Cov
  have hm_ltN : m < 1 <<< c.r1 := by simpa [Nat.shiftLeft_eq] using hm
  rw [Nat.testBit_or, Nat.testBit_or, h6f, hqt_f, Bool.false_or, Bool.false_or,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hm_ltN,
      foldl_or_testBit] at hbit
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hbit
  rcases hbit with ⟨⟨m1, ws⟩, hm1_mem, htb⟩
  have hm1_eq : m1 = m := by
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at htb; exact htb
  subst m1
  have hok := List.all_eq_true.mp hRk4Wits (m, ws) hm1_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨_, hws_len⟩, hlp_all⟩
  obtain ⟨idx, hidx, hlp_eq⟩ := List.mem_iff_getElem.mp hlp
  have hpair : (lp, ws[idx]'(by omega)) ∈ c.allLps.zip ws :=
    List.mem_iff_getElem.mpr ⟨idx, by simp [hws_len, hidx], by simp [hlp_eq]⟩
  have hok_w := List.all_eq_true.mp hlp_all _ hpair
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_w
  rcases hok_w with ⟨⟨_, hpar1⟩, hrows0⟩
  set w := ws[idx]'(by omega)
  have hcol_mem : natToVec c.d lp ∈ colSpace (altMat h) :=
    (mem_colSpace_of_eq_sum_two_wedges halt h4).2.1
  have hSm_w : altMat h *ᵥ natToVec c.d w = 0 := by
    funext i
    simp only [Matrix.mulVec, Pi.zero_apply]
    have hrow := List.all_eq_true.mp hrows0 i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.not_eq_true'] at hrow
    have hrow_vec : (fun j : Fin c.d => altMat h i j) =
        natToVec c.d (((xorList c.basisS m 0 >>> (i.val <<< 4)) &&& ((1 <<< c.d) - 1))) := by
      funext j
      rw [halt_m]
      simp only [natToAltMat, Matrix.of_apply, natToVec, matBit, Nat.testBit_and,
        Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
        j.isLt, decide_true, Bool.and_true]
    change dotProduct (fun j => altMat h i j) (natToVec c.d w) = 0
    rw [hrow_vec, ← parityNat_and_eq_dotProduct, hrow]; rfl
  have hdot0 := dotProduct_eq_zero_of_mem_colSpace (altMat_isAltMat h) hcol_mem hSm_w
  rw [← parityNat_and_eq_dotProduct, hpar1] at hdot0
  exact absurd hdot0 (by decide)

private theorem cert_kill_two_wedges_of_allLps_or_zero (c : Tier1Cert)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true))
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hRk4Cov : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) |||
        c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0) = (1 <<< (1 <<< c.r1)) - 1)
    (hRk4Wits : c.rk4OutTrap.all (fun (m, ws) =>
      let Sm := xorList c.basisS m 0
      m < (1 <<< c.r1) && ws.length == c.allLps.length &&
      (c.allLps.zip ws).all fun (lp, w) =>
        w < (1 <<< c.d) &&
        parityNat c.d (lp &&& w) false &&
        (List.range c.d).all fun i =>
          !parityNat c.d (((Sm >>> (i <<< 4)) &&& ((1 <<< c.d) - 1)) &&& w) false) = true)
    (hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true)
    {h : F2Fun c.d} (hhA : h ∈ certAmbientSubspace c)
    {u1 v1 u2 v2 : Fin c.d → ZMod 2}
    (halt : altMat h = wedgeMat u1 v1 + wedgeMat u2 v2)
    (hlp : u1 = 0 ∨ vecToNat u1 ∈ c.allLps) :
    h ∈ certQtrapSpace c := by
  rcases hlp with rfl | hmem
  · have h0 : wedgeMat (0 : Fin c.d → ZMod 2) v1 = 0 := by ext i j; simp [wedgeMat]
    rw [h0, zero_add] at halt
    exact cert_kill_rk2 c hRk2Eq hQstarLe hhA halt
  · rw [← natToVec_vecToNat u1] at halt
    exact cert_kill_rk4_allLps c hbLen hbAlt hQstarLe hQtrapIff hm4Valid hm4Cov hm6Valid hRk4Cov
      hRk4Wits hQstarTTLe hhA hmem halt

private theorem wedgeMat_sum_rewrite {d : ℕ} (u1 v1 u2 v2 : Fin d → ZMod 2) :
    wedgeMat u1 v1 + wedgeMat u2 v2 = wedgeMat (u1 + u2) v1 + wedgeMat u2 (v1 + v2) := by
  rw [wedgeMat_add_left, wedgeMat_add_right]
  ext i j
  simp only [Matrix.add_apply]
  calc wedgeMat u1 v1 i j + wedgeMat u2 v2 i j
      = wedgeMat u1 v1 i j + (wedgeMat u2 v1 i j + wedgeMat u2 v1 i j) + wedgeMat u2 v2 i j := by
          rw [z2_add_self, add_zero]
    _ = (wedgeMat u1 v1 i j + wedgeMat u2 v1 i j) + (wedgeMat u2 v1 i j + wedgeMat u2 v2 i j) := by ring

private theorem cert_qp_reduce_and_kill (c : Tier1Cert) (hd_pos : 0 < c.d) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hokCommon : (!c.hasCommon || match c.rk2Basis with
      | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
      | _ => false) = true)
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true))
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hTri : c.triples3.all (tripleOrdered c.d) = true)
    (hokKer0 : (let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
      let k0BasisBase := mkK0Basis c.d c.rk2Basis 0
      let k0Basis := if c.hasCommon then
          match c.rk2Basis with
          | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< c.d)]
          | _ => k0BasisBase
        else k0BasisBase
      checkRrefDual (c.rk2Basis.length * c.d) k0Basis c.ker0Pivs c.ker0Dual c.ker0Frees c.ker0FCombs &&
      c.ker0Dual.length == c.ker0Wits.length &&
      (c.ker0Dual.zip c.ker0Wits).all fun (E, w) => xorList ker0Rows w 0 == E) = true)
    (hokAllLps : (let allLpsBST := NatBST.ofList c.allLps
      c.allLps.all (fun lp => 0 < lp && lp < (1 <<< c.d)) &&
      c.rk2Basis.all (fun (_, aj, bj) =>
        (aj == 0 || allLpsBST.mem aj) && (bj == 0 || allLpsBST.mem bj) &&
        ((aj ^^^ bj) == 0 || allLpsBST.mem (aj ^^^ bj))) &&
      (!c.hasCommon || match c.rk2Basis with
        | (_, a0, b0) :: (_, _, b1) :: _ =>
            (spanList [a0, b0, b1] [0]).tail!.all (fun v => v == 0 || allLpsBST.mem v)
        | _ => false)) = true)
    (hQpLoop : checkQpLoop c.d c.rk2Basis.length (1 <<< c.d) (1 <<< (certQtP c).length) ((1 <<< c.d) - 1)
      (c.rk2Basis.length * c.d)
      (c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0)
      c.triples3 (certQtP c) ((certQstarP c).zip (certQstarDiags c)) (NatBST.ofList c.allLps)
      (spanList (certQprimeP c) [0]).tail! c.qpEntries = true)
    (hRk4Cov : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) |||
        c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0) = (1 <<< (1 <<< c.r1)) - 1)
    (hRk4Wits : c.rk4OutTrap.all (fun (m, ws) =>
      let Sm := xorList c.basisS m 0
      m < (1 <<< c.r1) && ws.length == c.allLps.length &&
      (c.allLps.zip ws).all fun (lp, w) =>
        w < (1 <<< c.d) &&
        parityNat c.d (lp &&& w) false &&
        (List.range c.d).all fun i =>
          !parityNat c.d (((Sm >>> (i <<< 4)) &&& ((1 <<< c.d) - 1)) &&& w) false) = true)
    (hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true)
    {qpIdx : ℕ} (hqp_pos : 0 < qpIdx) (hqp_lt : qpIdx < 2 ^ c.qprimeBasis.length)
    (l1 l2 w1 w2 : Fin c.d → ZMod 2) (M : Fin c.rk2Basis.length → (Fin c.d → ZMod 2))
    {h : F2Fun c.d} (hhA : h ∈ certAmbientSubspace c)
    (heq : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1 +
      ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j) =
      h + linForm l1 * linForm l2 + linForm w1 * linForm w2) :
    h ∈ certQtrapSpace c := by
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  by_cases hl1_0 : l1 = 0
  · subst hl1_0
    simp only [linForm_zero, mul_zero, zero_mul, zero_add, add_zero] at heq
    have hP2 : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) ∈ polySubspace c.d 2 := by
      rw [heq]
      exact Submodule.add_mem _ (hA_le_P2 hhA)
        (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
    obtain ⟨hv, _⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps M hP2
    set v := ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)
    have hhvA : h + v ∈ certAmbientSubspace c := Submodule.add_mem _ hhA (certQtrapSpace_le_ambient c hv)
    have hhv_eq : h + v = linForm w1 * linForm w2 := by
      rw [heq, ← add_assoc, f2fun_add_self, zero_add]
    have hhvT : h + v ∈ certQtrapSpace c :=
      cert_kill_rk2 c hRk2Eq hQstarLe hhvA (by rw [hhv_eq, altMat_linForm_mul_linForm])
    have hh_eq : h = (h + v) + v := by rw [add_assoc, f2fun_add_self, add_zero]
    exact hh_eq ▸ Submodule.add_mem _ hhvT hv
  · have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
    have hqplen : (certQprimeP c).length = c.qprimeBasis.length := by simp [certQprimeP]
    have hsp_len : (spanList (certQprimeP c) [0]).length = 2 ^ c.qprimeBasis.length := by
      rw [spanList_length, hqplen]
    have hsp_ne : spanList (certQprimeP c) [0] ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hsp_len; have := Nat.two_pow_pos c.qprimeBasis.length; omega
    obtain ⟨s0, tailQp, hsp_cons⟩ := List.exists_cons_of_ne_nil hsp_ne
    have htail_eq : (spanList (certQprimeP c) [0]).tail! = tailQp := by rw [hsp_cons]; rfl
    have hqp_t : qpIdx - 1 < tailQp.length := by
      rw [hsp_cons, List.length_cons] at hsp_len; omega
    set Sqp := xorList (certQprimeP c) qpIdx 0
    have hSqp_get : tailQp[qpIdx - 1]'hqp_t = Sqp := by
      have hget := spanList_getElem (certQprimeP c) qpIdx (by rw [hqplen]; exact hqp_lt)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : qpIdx ≠ 0)
      simpa [hsp_cons, Sqp] using hget
    rw [htail_eq] at hQpLoop
    obtain ⟨⟨uBasis, uPivs, uDual, uFrees, uFCombs, uWits, redWits⟩,
        huBasisLt, huRref, huLen, huWits, hredAll⟩ :=
      checkQpLoop_sound _ _ _ _ _ _ _ _ _ _ _ tailQp c.qpEntries hQpLoop (qpIdx - 1) hqp_t
    dsimp only at huBasisLt huRref huLen huWits hredAll
    rw [hSqp_get] at huWits hredAll
    have hP2_lhs : quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 +
        ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j) ∈ polySubspace c.d 2 := by
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hhA)
        (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega)))
        (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
    let shQp := c.rk2Basis.length * c.d
    let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
    let combRows := (ker0Rows.zip c.triples3).map fun (kr, tri) => kr ||| (d3RowPacked Sqp tri <<< shQp)
    let vBig : Fin (shQp + c.d) → ZMod 2 := fun idx =>
      if hlt : idx.val < shQp then flattenVec hd_pos M ⟨idx.val, hlt⟩ else l1 ⟨idx.val - shQp, by omega⟩
    have hcomb_ann : ∀ r ∈ combRows, dotProduct (natToVec (shQp + c.d) r) vBig = 0 := by
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨⟨kr, tri⟩, hpair, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpair
      have hidx_t : idx < c.triples3.length := by simp [ker0Rows] at hidx; exact hidx
      simp only [ker0Rows, List.getElem_zip, List.getElem_map, Prod.mk.injEq] at hget
      rcases hget with ⟨hkr_eq, htri_eq⟩
      subst hkr_eq; subst htri_eq
      set tri := c.triples3[idx]'hidx_t
      have htri := List.all_eq_true.mp hTri tri (List.getElem_mem hidx_t)
      have htri' := htri
      simp only [tripleOrdered, Bool.and_eq_true, decide_eq_true_eq] at htri'
      rcases htri' with ⟨⟨hab, hbc⟩, hcd⟩
      set a : Fin c.d := ⟨tri &&& 15, by omega⟩
      set b : Fin c.d := ⟨(tri >>> 4) &&& 15, by omega⟩
      set cc : Fin c.d := ⟨(tri >>> 8) &&& 15, by omega⟩
      have hcard : ({a, b, cc} : Finset (Fin c.d)).card = 3 := by
        have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
        have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
        have h3 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
        simp [h1, h2, h3]
      have hkr_lt : packKer0Row c.d tri (certQstarP c) 0 0 < 2 ^ shQp := by
        have := packKer0Row_lt htri (certQstarP c) 0 0 (by positivity)
        simpa [shQp, hqlen] using this
      have hsplit : dotProduct (natToVec (shQp + c.d)
            (packKer0Row c.d tri (certQstarP c) 0 0 ||| (d3RowPacked Sqp tri <<< shQp))) vBig =
          dotProduct (natToVec shQp (packKer0Row c.d tri (certQstarP c) 0 0)) (flattenVec hd_pos M) +
          dotProduct (natToVec c.d (d3RowPacked Sqp tri)) l1 := by
        simp only [dotProduct]
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [vBig, Fin.val_castAdd, i.isLt, ↓reduceDIte, natToVec, Nat.testBit_or,
            Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ shQp ≤ i.val), Bool.false_and, Bool.or_false]
          rfl
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hnot' : ¬ shQp + i.val < shQp := by omega
          have hkr_f : (packKer0Row c.d tri (certQstarP c) 0 0).testBit (shQp + i.val) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hkr_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          simp only [vBig, Fin.val_natAdd, hnot', ↓reduceDIte, natToVec, Nat.testBit_or, hkr_f,
            Bool.false_or, Nat.testBit_shiftLeft, decide_eq_true (by omega : shQp ≤ shQp + i.val),
            Nat.add_sub_cancel_left, Bool.true_and]
      rw [hsplit]
      have hdot := packKer0Row_dotProduct (d := c.d) (tri := tri) hd_pos htri (certQstarP c)
        (fun j => M (finCongr hqlen j))
      have hcast : dotProduct (natToVec shQp (packKer0Row c.d tri (certQstarP c) 0 0)) (flattenVec hd_pos M) =
          dotProduct (natToVec ((certQstarP c).length * c.d) (packKer0Row c.d tri (certQstarP c) 0 0))
            (flattenVec hd_pos (fun j => M (finCongr hqlen j))) := by
        simp only [dotProduct]
        rw [← Equiv.sum_comp (finCongr (by rw [hqlen] : (certQstarP c).length * c.d = shQp))]
        refine Finset.sum_congr rfl fun idx _ => ?_
        simp [natToVec, flattenVec]
      rw [hcast, hdot, ← Equiv.sum_comp (finCongr hqlen).symm, d3RowPacked_dotProduct htri]
      have hzero3 : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
          (quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 +
            ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) = 0 :=
        anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) hP2_lhs
      rw [map_add, map_sum, add_comm] at hzero3
      rw [← hzero3]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [finCongr_symm_apply]
      rw [d3RowPacked_dotProduct htri, certQTilde_j_eq c j, add_mul, map_add]
      have hll : anfCoeffAt ({a, b, cc} : Finset (Fin c.d))
          (linForm (natToVec c.d ((certQstarDiags c)[j.val]'(by simp [certQstarDiags]))) * linForm (M j)) = 0 :=
        anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
          (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega : 1 + 1 ≤ 2))
      rw [hll, add_zero]; rfl
    have hAnnU : ∀ u ∈ uDual, dotProduct (natToVec c.d u) l1 = 0 := by
      intro u hu
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
      have hpair : (uDual[idx], uWits[idx]'(by omega)) ∈ uDual.zip uWits :=
        List.mem_iff_getElem.mpr ⟨idx, by simp [← huLen, hidx], by simp⟩
      have heq_u := beq_iff_eq.mp (List.all_eq_true.mp huWits _ hpair)
      have h0 : dotProduct (natToVec (shQp + c.d) (uDual[idx] <<< shQp)) vBig = 0 := by
        rw [← heq_u, natToVec_xorList, sum_dotProduct]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [smul_dotProduct, hcomb_ann _ (List.getElem_mem k.isLt), smul_zero]
      rw [← h0]; simp only [dotProduct]; rw [Fin.sum_univ_add]
      have hleft0 : (∑ i : Fin shQp, natToVec (shQp + c.d) (uDual[idx] <<< shQp) (Fin.castAdd c.d i) *
          vBig (Fin.castAdd c.d i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [natToVec, Nat.testBit_shiftLeft, decide_eq_false (by omega : ¬ shQp ≤ i.val)]
      rw [hleft0, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [vBig, natToVec, Nat.testBit_shiftLeft]
    have hl1_mem : l1 ∈ Submodule.span (ZMod 2) (Set.range fun j : Fin uBasis.length => natToVec c.d (uBasis[j.val]'j.isLt)) :=
      checkRrefDual_sound huRref hAnnU
    have huBasisLt' : ∀ b ∈ uBasis, b < 2 ^ c.d := fun b hb => by
      have := List.all_eq_true.mp huBasisLt b hb; simpa [Nat.shiftLeft_eq] using this
    set lp := vecToNat l1
    have hlp_ne0 : lp ≠ 0 := fun h0 => hl1_0 (by rw [← natToVec_vecToNat l1, show vecToNat l1 = 0 from h0, natToVec_zero])
    have hlp_sp : lp ∈ (spanList uBasis [0]).tail! :=
      mem_tail_of_mem_spanList_ne_zero (mem_spanList_of_mem_span huBasisLt' hl1_mem) hlp_ne0
    have hred_ok := List.all_eq_true.mp hredAll lp hlp_sp
    simp only [beq_iff_eq, hlp_ne0, ↓reduceIte, Bool.and_eq_true] at hred_ok
    rcases hred_ok with ⟨hlp_bst, hfind⟩
    have hlp_allLps : lp ∈ c.allLps := NatBST.mem_ofList hlp_bst
    match hfn : redWits.find? (fun rw => rw.1 == lp) with
    | none => rw [hfn] at hfind; simp at hfind
    | some (lp', qtRed, wRed, mRed) =>
        rw [hfn] at hfind
        have hlp'_b := List.find?_some hfn
        have hlp'_eq : lp' = lp := beq_iff_eq.mp hlp'_b
        subst hlp'_eq
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfind
        rcases hfind with ⟨⟨⟨⟨_, hwRed_lt⟩, hmRed_len⟩, hmRed_lt⟩, ⟨hDeg3, hDeg2⟩⟩
        have hmRed_lt' : ∀ m ∈ mRed, m < 2 ^ c.d := fun m hm => by
          have := List.all_eq_true.mp hmRed_lt m hm; simpa [Nat.shiftLeft_eq] using this
        have hSqp_alt : IsAltMat (natToAltMat c.d Sqp) := by
          have hqp_alt : ∀ S ∈ certQprimeP c, IsAltMat (natToAltMat c.d S) := by
            intro S hS; simp only [certQprimeP, List.mem_map] at hS
            rcases hS with ⟨m, _, rfl⟩; exact isAltMat_xorList hbAlt m
          exact isAltMat_xorList hqp_alt qpIdx
        obtain ⟨a_red, ha_red, hred_eq⟩ : ∃ a_red ∈ affineSubspace c.d,
            quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 =
            (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
              linForm (natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt)))) +
            certQTilde c qtRed + linForm l1 * linForm (natToVec c.d wRed) + a_red := by
          refine ⟨_, poly4_red_sound c hd hbAlt hokRk2 Sqp lp qtRed wRed mRed hSqp_alt
            (vecToNat_lt l1) (by simpa [Nat.shiftLeft_eq] using hwRed_lt) hmRed_len hmRed_lt' hDeg3 (beq_iff_eq.mpr hDeg2), ?_⟩
          have hlp_vec : natToVec c.d lp = l1 := natToVec_vecToNat l1
          rw [hlp_vec]
          set R := (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
            linForm (natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt)))) +
            certQTilde c qtRed + linForm l1 * linForm (natToVec c.d wRed)
          have hRR : R + R = 0 := f2fun_add_self R
          calc quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1
              = quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 + (R + R) := by rw [hRR, add_zero]
            _ = _ := by simp only [R]; ring
        let M' : Fin c.rk2Basis.length → (Fin c.d → ZMod 2) := fun j =>
          M j + natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt))
        have hsum_eq : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M' j)) =
            (h + certQTilde c qtRed + a_red) + linForm l1 * linForm (l2 + natToVec c.d wRed) +
            linForm w1 * linForm w2 := by
          have hexp : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M' j)) =
              (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)) +
              (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
                linForm (natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt)))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [M', linForm_add, mul_add]
          set S1 := ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M j)
          set S2 := ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
              linForm (natToVec c.d (mRed[j.val]'(by rw [hmRed_len]; exact j.isLt)))
          set X := certQTilde c qtRed + linForm l1 * linForm (natToVec c.d wRed) + a_red
          have h1 : S2 + X + S1 = h + linForm l1 * linForm l2 + linForm w1 * linForm w2 := by
            have h1' : quadFunOfAlt (natToAltMat c.d Sqp) * linForm l1 + S1 =
                h + linForm l1 * linForm l2 + linForm w1 * linForm w2 := heq
            rw [hred_eq] at h1'
            simpa only [S2, X, add_assoc] using h1'
          rw [hexp, linForm_add, mul_add]
          have hXX : X + X = 0 := f2fun_add_self X
          calc S1 + S2 = (S1 + S2) + (X + X) := by rw [hXX, add_zero]
            _ = (S2 + X + S1) + X := by ring
            _ = (h + linForm l1 * linForm l2 + linForm w1 * linForm w2) + X := by rw [h1]
            _ = (h + certQTilde c qtRed + a_red) + (linForm l1 * linForm l2 + linForm l1 * linForm (natToVec c.d wRed)) +
                linForm w1 * linForm w2 := by simp only [X]; ring
        have hP2' : (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M' j)) ∈ polySubspace c.d 2 := by
          rw [hsum_eq]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hhA) (certQTilde_mem_polySubspace c qtRed))
              (polySubspace_mono (by omega : 1 ≤ 2) (polySubspace_one_eq_affineSubspace c.d ▸ ha_red))
          · exact polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega : 1 + 1 ≤ 2)
          · exact polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega : 1 + 1 ≤ 2)
        obtain ⟨hv0, _⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps M' hP2'
        set v0 := ∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) * linForm (M' j)
        set h' := h + certQTilde c qtRed + a_red + v0
        have hh'A : h' ∈ certAmbientSubspace c :=
          Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hhA
            (certQtrapSpace_le_ambient c (certQTilde_mem_qtrap c qtRed)))
            (Submodule.mem_sup_left ha_red)) (certQtrapSpace_le_ambient c hv0)
        have hh'_eq : h' = linForm l1 * linForm (l2 + natToVec c.d wRed) + linForm w1 * linForm w2 := by
          have h1 : v0 = (h + certQTilde c qtRed + a_red) + linForm l1 * linForm (l2 + natToVec c.d wRed) +
              linForm w1 * linForm w2 := hsum_eq
          simp only [h', h1]
          set Y := h + certQTilde c qtRed + a_red
          have hYY : Y + Y = 0 := f2fun_add_self Y
          calc Y + (Y + linForm l1 * linForm (l2 + natToVec c.d wRed) + linForm w1 * linForm w2)
              = (Y + Y) + (linForm l1 * linForm (l2 + natToVec c.d wRed) + linForm w1 * linForm w2) := by ring
            _ = _ := by rw [hYY, zero_add]
        have hh'T : h' ∈ certQtrapSpace c := by
          apply cert_kill_rk4_allLps c hbLen hbAlt hQstarLe hQtrapIff hm4Valid hm4Cov hm6Valid
            hRk4Cov hRk4Wits hQstarTTLe hh'A hlp_allLps
          rw [hh'_eq, altMat_add, altMat_linForm_mul_linForm, altMat_linForm_mul_linForm, natToVec_vecToNat l1]
        have hback : h = h' + certQTilde c qtRed + a_red + v0 := by
          simp only [h']
          have h1 := f2fun_add_self (certQTilde c qtRed)
          have h2 := f2fun_add_self a_red
          have h3 := f2fun_add_self v0
          calc h = h + (certQTilde c qtRed + certQTilde c qtRed) + (a_red + a_red) + (v0 + v0) := by
                rw [h1, h2, h3, add_zero, add_zero, add_zero]
            _ = _ := by ring
        rw [hback]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hh'T
          (certQTilde_mem_qtrap c qtRed)) (Submodule.mem_sup_left ha_red)) hv0

private theorem cert_allQTT_sig4Bits (c : Tier1Cert)
    (_hQuadsL : c.quadsL.all (quadOrdered c.d) = true) :
    let kDim := (certQtP c).length
    let bitTTsK := (List.range kDim).map (bitTT kDim)
    let basisQTT : List (List Nat) := (certQtP c).map fun Ss =>
      c.quadsL.map fun q =>
        xorList bitTTsK (deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0) 0
    let zeroQTT := c.quadsL.map (fun _ => 0)
    let allQTT := spanVecs basisQTT [zeroQTT]
    allQTT.length = 2 ^ kDim ∧
    (∀ r ∈ allQTT, r.length = c.quadsL.length) ∧
    (∀ x1 x2 (hx1 : x1 < 2 ^ kDim), x2 < 2 ^ kDim →
      ((allQTT[x1]'(by rw [show allQTT.length = 2 ^ kDim from (spanVecs_spec c.quadsL.length basisQTT (by intro r hr; simp only [basisQTT, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp) 0 [zeroQTT] rfl (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp [zeroQTT])).1.trans (by simp [basisQTT, kDim])]; exact hx1)).map (·.testBit x2)) =
      c.quadsL.map fun q =>
        deg4Packed (xorList (certQtP c) x1 0) (xorList (certQtP c) x2 0)
          (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)) := by
  intro kDim bitTTsK basisQTT zeroQTT allQTT
  have hsp := spanVecs_spec c.quadsL.length basisQTT
    (fun r hr => by simp only [basisQTT, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp)
    0 [zeroQTT] rfl (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [zeroQTT])
  have hblen : basisQTT.length = kDim := by simp [basisQTT, kDim]
  have halen : allQTT.length = 2 ^ kDim := by simpa [hblen] using hsp.1
  refine ⟨halen, hsp.2.1, fun x1 x2 hx1 hx2 => ?_⟩
  have hrlen : (allQTT[x1]'(by rw [halen]; exact hx1)).length = c.quadsL.length :=
    hsp.2.1 _ (List.getElem_mem _)
  apply List.ext_getElem (by simp [hrlen])
  intro qIdx h1 h2
  have hq : qIdx < c.quadsL.length := by simpa using h2
  simp only [List.getElem_map]
  have hget : (allQTT[x1]'(by rw [halen]; exact hx1))[qIdx]'(by rw [hrlen]; exact hq) =
      (allQTT.getD x1 []).getD qIdx 0 := by
    have hx1' : allQTT.getD x1 [] = allQTT[x1]'(by rw [halen]; exact hx1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [halen]; exact hx1)]; rfl
    rw [hx1', getD_eq_getElem_nat (by rw [hrlen]; exact hq)]
  rw [hget, hsp.2.2 x1 (by rw [zero_add, hblen]; exact hx1) qIdx hq]
  simp only [Nat.pow_zero, Nat.mod_one, List.getD_cons_zero, Nat.shiftRight_zero]
  have hz0 : zeroQTT.getD qIdx 0 = 0 := by
    rw [getD_eq_getElem_nat (by simp [zeroQTT]; exact hq)]; simp [zeroQTT]
  rw [hz0, Nat.zero_xor]
  set q := c.quadsL[qIdx]'hq
  have hmap_eq : basisQTT.map (·.getD qIdx 0) =
      ((certQtP c).map fun Ss =>
        deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0).map
      (fun m => xorList bitTTsK m 0) := by
    simp only [basisQTT, List.map_map]
    refine List.map_congr_left fun Ss _ => ?_
    simp only [Function.comp_apply]
    rw [getD_eq_getElem_nat (by simp; exact hq), List.getElem_map]
  have hxor_map : xorList (basisQTT.map (·.getD qIdx 0)) x1 0 =
      xorList bitTTsK (xorList ((certQtP c).map fun Ss =>
        deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0) x1 0) 0 := by
    rw [hmap_eq, xorList_xorList_map]
    have h0 : xorList bitTTsK 0 0 = 0 := by cases bitTTsK <;> rfl
    rw [h0, Nat.zero_xor]
  rw [hxor_map, deg4RowBitmask_xorList, xorList_bitTTs_testBit hx2]
  have hz : (if parityNat kDim (deg4RowBitmask (xorList (certQtP c) x1 0)
        (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0 &&& x2) false
        then (1 : ZMod 2) else 0) =
      (if deg4Packed (xorList (certQtP c) x1 0) (xorList (certQtP c) x2 0)
        (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)
        then (1 : ZMod 2) else 0) := by
    rw [parityNat_and_eq_dotProduct, deg4RowBitmask_dotProduct, deg4Packed_comm]
  cases a : parityNat kDim (deg4RowBitmask (xorList (certQtP c) x1 0)
      (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0 &&& x2) false <;>
    cases b : deg4Packed (xorList (certQtP c) x1 0) (xorList (certQtP c) x2 0)
      (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) <;>
    simp only [a, b, Bool.false_eq_true, ↓reduceIte] at hz ⊢
  · exact absurd hz (by decide)
  · exact absurd hz (by decide)

private theorem isValidQstarColl_sound {hasCommon : Bool} {p1 p2 : Nat × Nat}
    (hp1_ne : p1.1 ≠ p1.2) (hp2_ne : p2.1 ≠ p2.2) (hp1_pos : 0 < p1.1 ∧ 0 < p1.2) (_hp2_pos : 0 < p2.1 ∧ 0 < p2.2)
    (h : isValidQstarColl hasCommon p1 p2 = true) :
    hasCommon = true ∧
    ∃ r1 r2 r3 r4,
      1 ≤ r1 ∧ r1 ≤ 3 ∧ 1 ≤ r4 ∧ r4 ≤ 3 ∧ r1 ≠ r4 ∧
      (r1 = p1.1 ∨ r1 = p1.2 ∨ r1 = p1.1 ^^^ p1.2) ∧
      (r2 = p1.1 ∨ r2 = p1.2 ∨ r2 = p1.1 ^^^ p1.2) ∧ r1 ≠ r2 ∧
      (r1 = p2.1 ∨ r1 = p2.2 ∨ r1 = p2.1 ^^^ p2.2) ∧
      (r3 = p2.1 ∨ r3 = p2.2 ∨ r3 = p2.1 ^^^ p2.2) ∧ r1 ≠ r3 ∧
      r3 = r2 ^^^ r4 := by
  unfold isValidQstarColl at h
  cases hc : hasCommon
  · simp [hc] at h
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    refine ⟨rfl, ?_⟩
    have haux : ∀ (r1 r2 : Nat),
        (r1 = p1.1 ∨ r1 = p1.2 ∨ r1 = p1.1 ^^^ p1.2) →
        (r2 = p1.1 ∨ r2 = p1.2 ∨ r2 = p1.1 ^^^ p1.2) →
        r1 ≠ r2 →
        ((1 ≤ r1 ∧ r1 ≤ 3) ∧ ((r1 = p2.1 ∨ r1 = p2.2) ∨ r1 = p2.1 ^^^ p2.2)) ∧
        ((1 ≤ r2 ^^^ (if p2.1 = r1 then p2.2 else p2.1) ∧ r2 ^^^ (if p2.1 = r1 then p2.2 else p2.1) ≤ 3) ∧
        r2 ^^^ (if p2.1 = r1 then p2.2 else p2.1) ≠ r1) →
        ∃ r1' r2' r3 r4,
          1 ≤ r1' ∧ r1' ≤ 3 ∧ 1 ≤ r4 ∧ r4 ≤ 3 ∧ r1' ≠ r4 ∧
          (r1' = p1.1 ∨ r1' = p1.2 ∨ r1' = p1.1 ^^^ p1.2) ∧
          (r2' = p1.1 ∨ r2' = p1.2 ∨ r2' = p1.1 ^^^ p1.2) ∧ r1' ≠ r2' ∧
          (r1' = p2.1 ∨ r1' = p2.2 ∨ r1' = p2.1 ^^^ p2.2) ∧
          (r3 = p2.1 ∨ r3 = p2.2 ∨ r3 = p2.1 ^^^ p2.2) ∧ r1' ≠ r3 ∧
          r3 = r2' ^^^ r4 := by
      intro r1 r2 hr1 hr2 hr12 ⟨⟨⟨h1a, h1b⟩, hinB⟩, ⟨⟨h4a, h4b⟩, h4ne⟩⟩
      set r3 := if p2.1 = r1 then p2.2 else p2.1
      set r4 := r2 ^^^ r3
      have hr3_in : r3 = p2.1 ∨ r3 = p2.2 ∨ r3 = p2.1 ^^^ p2.2 := by
        dsimp only [r3]; split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      have hr13 : r1 ≠ r3 := by
        dsimp only [r3]; split_ifs with hpeq
        · rw [← hpeq]; exact hp2_ne
        · exact Ne.symm hpeq
      have hinB' : r1 = p2.1 ∨ r1 = p2.2 ∨ r1 = p2.1 ^^^ p2.2 := by
        rcases hinB with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      exact ⟨r1, r2, r3, r4, h1a, h1b, h4a, h4b, Ne.symm h4ne, hr1, hr2, hr12, hinB', hr3_in, hr13,
        (nat_xor_cancel_left r2 r3).symm⟩
    have h13 : p1.1 ^^^ p1.2 ≠ p1.1 := fun h => by
      have : p1.2 = 0 := by rw [← nat_xor_cancel_left p1.1 p1.2, h, Nat.xor_self]
      omega
    rcases h with (h1 | h2) | h3
    · exact haux p1.1 p1.2 (Or.inl rfl) (Or.inr (Or.inl rfl)) hp1_ne h1
    · exact haux p1.2 p1.1 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Ne.symm hp1_ne) h2
    · exact haux (p1.1 ^^^ p1.2) p1.1 (Or.inr (Or.inr rfl)) (Or.inl rfl) h13 h3

private theorem cert_mem_qstar_qtilde (c : Tier1Cert) {u : F2Fun c.d} (hu : u ∈ certQstarSpace c) :
    ∃ idx < 2 ^ c.rk2Basis.length, ∃ (cu : ZMod 2) (lu : Fin c.d → ZMod 2),
      u = certQTilde c idx + linForm lu + constFun cu := by
  rw [certQstarSpace, mem_quadSpan_iff] at hu
  rcases hu with ⟨idx, hidx, a, ha, rfl⟩
  have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
  rw [hqlen] at hidx
  obtain ⟨cu, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  let dvec := natToVec c.d (xorList (certQstarDiags c) (idx &&& ((1 <<< c.rk2Basis.length) - 1)) 0)
  have hsh0 : idx >>> (certQstarP c).length = 0 := by
    rw [hqlen, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hidx
  have hqt : xorList (certQtP c) idx 0 = xorList (certQstarP c) idx 0 := by
    rw [certQtP, xorList_append, hsh0]
    have h0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
    rw [h0, Nat.xor_zero]
  refine ⟨idx, hidx, cu, w + dvec, ?_⟩
  unfold certQTilde
  rw [hqt, linForm_add]
  have hdself : linForm dvec + linForm dvec = 0 := f2fun_add_self _
  calc quadFunOfAlt (natToAltMat c.d (xorList (certQstarP c) idx 0)) + (constFun cu + linForm w)
      = quadFunOfAlt (natToAltMat c.d (xorList (certQstarP c) idx 0)) +
          (linForm dvec + linForm dvec) + (constFun cu + linForm w) := by rw [hdself, add_zero]
    _ = (quadFunOfAlt (natToAltMat c.d (xorList (certQstarP c) idx 0)) + linForm dvec) +
          (linForm w + linForm dvec) + constFun cu := by ring

private theorem cert_mem_qtrap_qtilde (c : Tier1Cert) {x : F2Fun c.d} (hx : x ∈ certQtrapSpace c) :
    ∃ idx < 2 ^ (certQtP c).length, ∃ (cx : ZMod 2) (lx : Fin c.d → ZMod 2),
      x = certQTilde c idx + linForm lx + constFun cx := by
  rw [certQtrapSpace, mem_quadSpan_iff] at hx
  rcases hx with ⟨idx, hidx, a, ha, rfl⟩
  obtain ⟨cx, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  let dvec := natToVec c.d (xorList (certQstarDiags c) (idx &&& ((1 <<< c.rk2Basis.length) - 1)) 0)
  refine ⟨idx, hidx, cx, w + dvec, ?_⟩
  unfold certQTilde
  rw [linForm_add]
  have hdself : linForm dvec + linForm dvec = 0 := f2fun_add_self _
  calc quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) idx 0)) + (constFun cx + linForm w)
      = quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) idx 0)) +
          (linForm dvec + linForm dvec) + (constFun cx + linForm w) := by rw [hdself, add_zero]
    _ = (quadFunOfAlt (natToAltMat c.d (xorList (certQtP c) idx 0)) + linForm dvec) +
          (linForm w + linForm dvec) + constFun cx := by ring

private theorem mul_strip_const_mod_qtrap (c : Tier1Cert) (p1 p2 : Nat)
    (c1 c2 : ZMod 2) (l1 l2 : Fin c.d → ZMod 2) :
    ∃ v ∈ certQtrapSpace c,
      (certQTilde c p1 + linForm l1 + constFun c1) * (certQTilde c p2 + linForm l2 + constFun c2) =
      (certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2) + v := by
  have hm1 : certQTilde c p1 + linForm l1 ∈ certQtrapSpace c :=
    Submodule.add_mem _ (certQTilde_mem_qtrap c p1) (Submodule.mem_sup_left (linForm_mem_affineSubspace l1))
  have hm2 : certQTilde c p2 + linForm l2 ∈ certQtrapSpace c :=
    Submodule.add_mem _ (certQTilde_mem_qtrap c p2) (Submodule.mem_sup_left (linForm_mem_affineSubspace l2))
  refine ⟨c1 • (certQTilde c p2 + linForm l2) + c2 • (certQTilde c p1 + linForm l1) + constFun (c1 * c2),
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hm2) (Submodule.smul_mem _ _ hm1))
      (Submodule.mem_sup_left (constFun_mem_affineSubspace _)), ?_⟩
  funext x; simp [constFun]; ring

private theorem certQTilde_lt_qstar_sum (c : Tier1Cert) {idx : Nat} (hidx : idx < 2 ^ c.rk2Basis.length) :
    certQTilde c idx = ∑ j : Fin c.rk2Basis.length, if idx.testBit j.val then certQTilde c (1 <<< j.val) else 0 := by
  rw [certQTilde_split]
  have hsh0 : idx >>> c.rk2Basis.length = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hidx
  have hx0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
  rw [hsh0, hx0, natToAltMat_zero, quadFunOfAlt_zero, add_zero]

set_option maxHeartbeats 600000 in
private theorem cert_typeL_sealed (c : Tier1Cert) (hd_pos : 0 < c.d) (hd : c.d ≤ 16)
    (hbLen : c.basisS.length = c.r1)
    (hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (hokRk2 : (c.rk2Basis.zip (certQstarP c)).all (fun ((cj, aj, bj), Sj) =>
      cj < (1 <<< c.r1) && aj < (1 <<< c.d) && bj < (1 <<< c.d) && Sj == wedgePacked c.d aj bj) = true)
    (hokCommon : (!c.hasCommon || match c.rk2Basis with
      | (_, a0, _) :: (_, a1, _) :: _ => a0 == a1
      | _ => false) = true)
    (hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c)
    (hQstarLe : certQstarSpace c ≤ certQtrapSpace c)
    (hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true))
    (hm4Valid : c.m4.all (quadValid c.d) = true)
    (hm4Cov : (c.m4.foldl (fun acc q => acc ||| pf4TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1))) = (1 <<< (1 <<< c.r1)) - 1)
    (hm6Valid : c.m6.all (hexValid c.d) = true)
    (hTri : c.triples3.all (tripleOrdered c.d) = true)
    (hokKer0 : (let ker0Rows := c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0
      let k0BasisBase := mkK0Basis c.d c.rk2Basis 0
      let k0Basis := if c.hasCommon then
          match c.rk2Basis with
          | (_, _, b0) :: (_, _, b1) :: _ => k0BasisBase ++ [b1 ||| (b0 <<< c.d)]
          | _ => k0BasisBase
        else k0BasisBase
      checkRrefDual (c.rk2Basis.length * c.d) k0Basis c.ker0Pivs c.ker0Dual c.ker0Frees c.ker0FCombs &&
      c.ker0Dual.length == c.ker0Wits.length &&
      (c.ker0Dual.zip c.ker0Wits).all fun (E, w) => xorList ker0Rows w 0 == E) = true)
    (hokAllLps : (let allLpsBST := NatBST.ofList c.allLps
      c.allLps.all (fun lp => 0 < lp && lp < (1 <<< c.d)) &&
      c.rk2Basis.all (fun (_, aj, bj) =>
        (aj == 0 || allLpsBST.mem aj) && (bj == 0 || allLpsBST.mem bj) &&
        ((aj ^^^ bj) == 0 || allLpsBST.mem (aj ^^^ bj))) &&
      (!c.hasCommon || match c.rk2Basis with
        | (_, a0, b0) :: (_, _, b1) :: _ =>
            (spanList [a0, b0, b1] [0]).tail!.all (fun v => v == 0 || allLpsBST.mem v)
        | _ => false)) = true)
    (hQpLoop : checkQpLoop c.d c.rk2Basis.length (1 <<< c.d) (1 <<< (certQtP c).length) ((1 <<< c.d) - 1)
      (c.rk2Basis.length * c.d)
      (c.triples3.map fun tri => packKer0Row c.d tri (certQstarP c) 0 0)
      c.triples3 (certQtP c) ((certQstarP c).zip (certQstarDiags c)) (NatBST.ofList c.allLps)
      (spanList (certQprimeP c) [0]).tail! c.qpEntries = true)
    (hQuadsL : c.quadsL.all (quadOrdered c.d) = true)
    (hokP7 : (let kDim := (certQtP c).length
      let mDim := c.rk2Basis.length
      let limM := 1 <<< mDim; let limK := 1 <<< kDim
      let bitTTsK := (List.range kDim).map (bitTT kDim)
      let allOnesK := (1 <<< limK) - 1
      let basisQTT : List (List Nat) := (certQtP c).map fun Ss =>
        c.quadsL.map fun q =>
          xorList bitTTsK (deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0) 0
      let zeroQTT := c.quadsL.map (fun _ => 0)
      let allQTT := spanVecs basisQTT [zeroQTT]
      let zeroBits := c.quadsL.map (fun _ => false)
      match buildTrieA c.hasCommon limM 0 allQTT (SigTrie.empty.insert zeroBits (0, 0)) with
      | none => false
      | some trieA =>
          if !trieA.validQstar c.hasCommon then false else
          let pairHit (a1 a2 x y : Nat) : Bool :=
            c.pairWits.any fun (pa1, pa2, pb1, pb2, _, _, _, _) =>
              pa1 == a1 && pa2 == a2 && pb1 == x && pb2 == y
          let maskOutQstar := allOnesK ^^^ ((1 <<< limM) - 1)
          scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit 0 allQTT) = true)
    (hokPairWits : (let limM := 1 <<< c.rk2Basis.length
      let limK := 1 <<< (certQtP c).length
      let limD := 1 <<< c.d; let maskD := limD - 1; let maskM := limM - 1
      c.pairWits.all fun (a1, a2, b1, b2, r1p, r2p, qtc, Ms) =>
        let inB (z : Nat) : Bool := z == b1 || z == b2 || z == (b1 ^^^ b2)
        a1 < limM && a2 < limM &&
        0 < r1p && r1p < limM && limM <= r2p && r2p < limK &&
        r1p != r2p && inB r1p && inB r2p &&
        qtc < limK && Ms.length == c.rk2Basis.length && Ms.all (· < limD) &&
        let SA1 := xorList (certQtP c) a1 0; let dA1 := xorList (certQstarDiags c) (a1 &&& maskM) 0
        let SA2 := xorList (certQtP c) a2 0; let dA2 := xorList (certQstarDiags c) (a2 &&& maskM) 0
        let SR1 := xorList (certQtP c) r1p 0; let dR1 := xorList (certQstarDiags c) (r1p &&& maskM) 0
        let SR2 := xorList (certQtP c) r2p 0; let dR2 := xorList (certQstarDiags c) (r2p &&& maskM) 0
        let Sqt := xorList (certQtP c) qtc 0
        let mPairs := (((certQstarP c).zip (certQstarDiags c)).zip Ms).filter (fun (_, mj) => mj != 0)
        let hasA := a1 != 0
        let okDeg4 := allTriplesBound c.d fun a b cc =>
          let wR := row4QQ maskD SR1 SR2 a b cc
          let wA := if hasA then row4QQ maskD SA1 SA2 a b cc else 0
          ((wR ^^^ wA) >>> (cc + 1)) == 0
        let okDeg3 := allPairsBound c.d fun a b =>
          let wR := row3QQ maskD SR1 SR2 a b ^^^ row3QL maskD SR1 dR2 a b ^^^ row3QL maskD SR2 dR1 a b
          let wA := if hasA then row3QQ maskD SA1 SA2 a b ^^^ row3QL maskD SA1 dA2 a b ^^^ row3QL maskD SA2 dA1 a b else 0
          let w3 := mPairs.foldl (fun acc ((Sj, _), mj) => acc ^^^ row3QL maskD Sj mj a b) (wR ^^^ wA)
          (w3 >>> (b + 1)) == 0
        let d2R := (SR1 &&& SR2) ^^^ deg2QLMat c.d maskD SR1 dR2 ^^^ deg2QLMat c.d maskD SR2 dR1 ^^^ wedgePacked c.d dR1 dR2
        let d2A := if hasA then (SA1 &&& SA2) ^^^ deg2QLMat c.d maskD SA1 dA2 ^^^ deg2QLMat c.d maskD SA2 dA1 ^^^ wedgePacked c.d dA1 dA2 else 0
        let d2Tot := mPairs.foldl (fun acc ((Sj, dj), mj) =>
          acc ^^^ deg2QLMat c.d maskD Sj mj ^^^ wedgePacked c.d mj dj) (d2R ^^^ d2A ^^^ Sqt)
        okDeg4 && okDeg3 && d2Tot == 0) = true)
    (hRk4Cov : (c.m6.foldl (fun acc q => acc ||| pf6TT (mkEdgeTT c.d c.basisS ((List.range c.r1).map (bitTT c.r1))) q) 0 |||
        spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis) |||
        c.rk4OutTrap.foldl (fun acc e => acc ||| (1 <<< e.1)) 0) = (1 <<< (1 <<< c.r1)) - 1)
    (hRk4Wits : c.rk4OutTrap.all (fun (m, ws) =>
      let Sm := xorList c.basisS m 0
      m < (1 <<< c.r1) && ws.length == c.allLps.length &&
      (c.allLps.zip ws).all fun (lp, w) =>
        w < (1 <<< c.d) &&
        parityNat c.d (lp &&& w) false &&
        (List.range c.d).all fun i =>
          !parityNat c.d (((Sm >>> (i <<< 4)) &&& ((1 <<< c.d) - 1)) &&& w) false) = true)
    (hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true)
    {u v x₀ y₀ f : F2Fun c.d} {γ : ZMod 2}
    (hu : u ∈ certQstarSpace c) (hv : v ∈ certQstarSpace c)
    (hgNotP2 : u * v ∉ polySubspace c.d 2)
    (hx₀ : x₀ ∈ certQtrapSpace c) (hy₀ : y₀ ∈ certQtrapSpace c)
    (hfA : f ∈ certAmbientSubspace c)
    (heq : x₀ * y₀ = f + γ • (u * v)) :
    f ∈ certQtrapSpace c := by
  have hA_le_P2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  set mDim := c.rk2Basis.length
  set kDim := (certQtP c).length
  have hm_le_k : mDim ≤ kDim := by simp [kDim, certQtP, certQstarP, mDim]
  have hlimM_le : 2 ^ mDim ≤ 2 ^ kDim := Nat.pow_le_pow_right (by omega) hm_le_k
  -- Extract canonical `certQTilde` + linear representations & normalize both planes mod `certQtrapSpace`.
  obtain ⟨uIdx, huIdx, cu, lu, rfl⟩ := cert_mem_qstar_qtilde c hu
  obtain ⟨vIdx, hvIdx, cv, lv, rfl⟩ := cert_mem_qstar_qtilde c hv
  obtain ⟨vg0, hvg0, hmul_uv⟩ := mul_strip_const_mod_qtrap c uIdx vIdx cu cv lu lv
  obtain ⟨a1, a2, la1, la2, vg1, ha1_lt, ha2_lt, ha_norm, hvg1, hnorm_uv⟩ :=
    plane_normalize_mod_qtrap c (lim := 2 ^ mDim) (k := mDim) rfl uIdx vIdx huIdx hvIdx lu lv
  obtain ⟨xIdx, hxIdx, cx, lx, rfl⟩ := cert_mem_qtrap_qtilde c hx₀
  obtain ⟨yIdx, hyIdx, cy, ly, rfl⟩ := cert_mem_qtrap_qtilde c hy₀
  obtain ⟨vx0, hvx0, hmul_xy⟩ := mul_strip_const_mod_qtrap c xIdx yIdx cx cy lx ly
  obtain ⟨x1, x2, lx1, lx2, vx1, hx1_lt, hx2_lt, hx_norm, hvx1, hnorm_xy⟩ :=
    plane_normalize_mod_qtrap c (lim := 2 ^ kDim) (k := kDim) rfl xIdx yIdx hxIdx hyIdx lx ly
  set Aprod := (certQTilde c a1 + linForm la1) * (certQTilde c a2 + linForm la2)
  set Xprod := (certQTilde c x1 + linForm lx1) * (certQTilde c x2 + linForm lx2)
  set vShift := vx0 + vx1 + γ • (vg0 + vg1)
  have hvShift : vShift ∈ certQtrapSpace c :=
    Submodule.add_mem _ (Submodule.add_mem _ hvx0 hvx1) (Submodule.smul_mem _ γ (Submodule.add_mem _ hvg0 hvg1))
  set f' := f + vShift
  have hf'A : f' ∈ certAmbientSubspace c := Submodule.add_mem _ hfA (certQtrapSpace_le_ambient c hvShift)
  suffices hf'T : f' ∈ certQtrapSpace c by
    have hf_eq : f = f' + vShift := by simp only [f', add_assoc, f2fun_add_self, add_zero]
    exact hf_eq ▸ Submodule.add_mem _ hf'T hvShift
  have hmain : Xprod = f' + γ • Aprod := by
    have h1 : Xprod + (vx0 + vx1) = f + γ • (Aprod + (vg0 + vg1)) := by
      have hL : Xprod + (vx0 + vx1) = (certQTilde c xIdx + linForm lx + constFun cx) *
          (certQTilde c yIdx + linForm ly + constFun cy) := by
        rw [hmul_xy, hnorm_xy]; ring
      have hR : Aprod + (vg0 + vg1) = (certQTilde c uIdx + linForm lu + constFun cu) *
          (certQTilde c vIdx + linForm lv + constFun cv) := by
        rw [hmul_uv, hnorm_uv]; ring
      rw [hL, hR]; exact heq
    have h2 := congrArg (· + (vx0 + vx1)) h1
    simp only [smul_add, f', vShift] at h2 ⊢
    have hself := f2fun_add_self (vx0 + vx1)
    calc Xprod = Xprod + ((vx0 + vx1) + (vx0 + vx1)) := by rw [hself, add_zero]
      _ = (Xprod + (vx0 + vx1)) + (vx0 + vx1) := by ring
      _ = (f + (γ • Aprod + (γ • vg0 + γ • vg1))) + (vx0 + vx1) := h2
      _ = (f + (vx0 + vx1 + (γ • vg0 + γ • vg1))) + γ • Aprod := by ring
  -- Unpack `allQTT`, `trieA`, `validQstar`, and `scanTrieX`.
  let bitTTsK := (List.range kDim).map (bitTT kDim)
  let limM := 1 <<< mDim; let limK := 1 <<< kDim
  let allOnesK := (1 <<< limK) - 1
  let basisQTT : List (List Nat) := (certQtP c).map fun Ss =>
    c.quadsL.map fun q =>
      xorList bitTTsK (deg4RowBitmask Ss (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15) (certQtP c) 1 0) 0
  let zeroQTT := c.quadsL.map (fun _ => 0)
  let allQTT := spanVecs basisQTT [zeroQTT]
  let zeroBits := c.quadsL.map (fun _ => false)
  obtain ⟨haLen, haRowLen, haSig⟩ := cert_allQTT_sig4Bits c hQuadsL
  have hlimM_eq : limM = 2 ^ mDim := by simp [limM, Nat.shiftLeft_eq]
  have hlimK_eq : limK = 2 ^ kDim := by simp [limK, Nat.shiftLeft_eq]
  dsimp only at hokP7
  change (match buildTrieA c.hasCommon limM 0 allQTT (SigTrie.empty.insert zeroBits (0, 0)) with
    | none => false
    | some trieA =>
        if !trieA.validQstar c.hasCommon then false else
        let pairHit (a1 a2 x y : Nat) : Bool :=
          c.pairWits.any fun (pa1, pa2, pb1, pb2, _, _, _, _) =>
            pa1 == a1 && pa2 == a2 && pb1 == x && pb2 == y
        let maskOutQstar := allOnesK ^^^ ((1 <<< limM) - 1)
        scanTrieX kDim limK allOnesK maskOutQstar trieA pairHit 0 allQTT) = true at hokP7
  match htrie : buildTrieA c.hasCommon limM 0 allQTT (SigTrie.empty.insert zeroBits (0, 0)) with
  | none => rw [htrie] at hokP7; simp at hokP7
  | some trieA =>
      rw [htrie] at hokP7
      by_cases hvq : trieA.validQstar c.hasCommon = true
      · simp only [hvq, Bool.not_true] at hokP7
        have hinit_depth : (SigTrie.empty.insert zeroBits (0, 0)).HasDepth c.quadsL.length := by
          have hzlen : zeroBits.length = c.quadsL.length := by simp [zeroBits]
          rw [← hzlen]
          exact SigTrie.insert_hasDepth zeroBits (0, 0) .empty (SigTrie.hasDepth_empty _)
        obtain ⟨htrieDepth, htrieMono, htrieA⟩ :=
          buildTrieA_sound c.hasCommon limM c.quadsL.length 0 allQTT _ trieA haRowLen hinit_depth htrie
        have h00_mem : (0, 0) ∈ trieA.lookup zeroBits :=
          htrieMono zeroBits (0, 0) (SigTrie.mem_lookup_insert_self zeroBits (0, 0) .empty (SigTrie.hasDepth_empty _))
        -- Helper: `sig4 p1 p2` computes the deg4 signature of `certQTilde c p1 * certQTilde c p2` on `c.quadsL`.
        let sig4 (p1 p2 : Nat) : List Bool :=
          c.quadsL.map fun q =>
            deg4Packed (xorList (certQtP c) p1 0) (xorList (certQtP c) p2 0)
              (q &&& 15) ((q >>> 4) &&& 15) ((q >>> 8) &&& 15) ((q >>> 12) &&& 15)
        have hsig_eq_allQTT : ∀ p1 p2 (hp1 : p1 < 2 ^ kDim), p2 < 2 ^ kDim →
            (allQTT[p1]'(by rw [haLen]; exact hp1)).map (·.testBit p2) = sig4 p1 p2 :=
          fun p1 p2 hp1 hp2 => haSig p1 p2 hp1 hp2
        have hsig_all_false_iff : ∀ bs : List Bool, bs.length = c.quadsL.length →
            (bs.all (· == false) = true ↔ bs = zeroBits) := by
          intro bs hlen
          constructor
          · intro hall
            apply List.ext_getElem (by simp [zeroBits, hlen])
            intro i h1 h2
            have hi := List.all_eq_true.mp hall _ (List.getElem_mem h1)
            simpa [zeroBits] using hi
          · rintro rfl; simp [zeroBits]
        -- Helper: `deg4` of `(certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2)` matches `sig4 p1 p2`.
        have hdeg4_prod : ∀ p1 p2 (l1 l2 : Fin c.d → ZMod 2) qIdx (hq : qIdx < c.quadsL.length),
            let q := c.quadsL[qIdx]'hq
            have hord := List.all_eq_true.mp hQuadsL q (List.getElem_mem hq)
            let a : Fin c.d := ⟨q &&& 15, by simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord; omega⟩
            let b : Fin c.d := ⟨(q >>> 4) &&& 15, by simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord; omega⟩
            let cc : Fin c.d := ⟨(q >>> 8) &&& 15, by simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord; omega⟩
            let e : Fin c.d := ⟨(q >>> 12) &&& 15, by simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord; omega⟩
            anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) ((certQTilde c p1 + linForm l1) * (certQTilde c p2 + linForm l2)) =
            if (sig4 p1 p2)[qIdx]'(by simp [sig4, hq]) then 1 else 0 := by
          intro p1 p2 l1 l2 qIdx hq q hord a b cc e
          have hord' := hord
          simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord'
          rcases hord' with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
          have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
            have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
            have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
            have h3 : a ≠ e := fun h => by have := congrArg Fin.val h; simp [a, e] at this; omega
            have h4 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
            have h5 : b ≠ e := fun h => by have := congrArg Fin.val h; simp [b, e] at this; omega
            have h6 : cc ≠ e := fun h => by have := congrArg Fin.val h; simp [cc, e] at this; omega
            simp [h1, h2, h3, h4, h5, h6]
          rw [add_mul, mul_add, mul_add, map_add, map_add, map_add]
          have h1 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (certQTilde c p1 * linForm l2) = 0 :=
            anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
              (polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c p1) (linForm_mem_polySubspace_one l2) (by omega : 2 + 1 ≤ 3))
          have h2 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (linForm l1 * certQTilde c p2) = 0 :=
            anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
              (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one l1) (certQTilde_mem_polySubspace c p2) (by omega : 1 + 2 ≤ 3))
          have h3 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d)) (linForm l1 * linForm l2) = 0 :=
            anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
              (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one l1) (linForm_mem_polySubspace_one l2) (by omega : 1 + 1 ≤ 3))
          rw [h1, h2, h3, add_zero, add_zero, add_zero,
              anfCoeffAt_certQTilde_mul_deg4 c p1 p2 (show a.val < b.val from hab) (show b.val < cc.val from hbc) (show cc.val < e.val from hce),
              row4QQ_testBit (show b.val < c.d by omega) (show cc.val < c.d by omega) (show e.val < c.d by omega)]
          simp [sig4, a, b, cc, e, q]
        have hsig_match : sig4 x1 x2 = if γ = 1 then sig4 a1 a2 else zeroBits := by
          apply List.ext_getElem (by split_ifs <;> simp [sig4, zeroBits])
          intro qIdx h1 h2
          have hq : qIdx < c.quadsL.length := by simpa [sig4] using h1
          set q := c.quadsL[qIdx]'hq
          have hord := List.all_eq_true.mp hQuadsL q (List.getElem_mem hq)
          have hord' := hord
          simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord'
          rcases hord' with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
          set a : Fin c.d := ⟨q &&& 15, by omega⟩
          set b : Fin c.d := ⟨(q >>> 4) &&& 15, by omega⟩
          set cc : Fin c.d := ⟨(q >>> 8) &&& 15, by omega⟩
          set e : Fin c.d := ⟨(q >>> 12) &&& 15, by omega⟩
          have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
            have h1 : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
            have h2 : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
            have h3 : a ≠ e := fun h => by have := congrArg Fin.val h; simp [a, e] at this; omega
            have h4 : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
            have h5 : b ≠ e := fun h => by have := congrArg Fin.val h; simp [b, e] at this; omega
            have h6 : cc ≠ e := fun h => by have := congrArg Fin.val h; simp [cc, e] at this; omega
            simp [h1, h2, h3, h4, h5, h6]
          have hcoef := congrArg (anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))) hmain
          rw [map_add, map_smul, anfCoeffAt_eq_zero_of_mem_polySubspace (by omega) (hA_le_P2 hf'A), zero_add,
              hdeg4_prod x1 x2 lx1 lx2 qIdx hq, hdeg4_prod a1 a2 la1 la2 qIdx hq] at hcoef
          rcases z2_eq_zero_or_one γ with rfl | rfl
          · simp only [zero_smul] at hcoef
            have hne01 : (0 : ZMod 2) ≠ 1 := by decide
            simp only [hne01, ↓reduceIte, zeroBits, List.getElem_map]
            cases hb : (sig4 x1 x2)[qIdx]'h1
            · rfl
            · rw [hb] at hcoef; exact absurd hcoef (by decide)
          · simp only [one_smul, ↓reduceIte] at hcoef ⊢
            cases hx_b : (sig4 x1 x2)[qIdx]'h1 <;> cases ha_b : (sig4 a1 a2)[qIdx]'(by simp [sig4, hq])
            · rfl
            · rw [hx_b, ha_b] at hcoef; exact absurd hcoef (by decide)
            · rw [hx_b, ha_b] at hcoef; exact absurd hcoef (by decide)
            · rfl
        have hsig_zero_left : ∀ p2, sig4 0 p2 = zeroBits := fun p2 => by
          apply List.ext_getElem (by simp [sig4, zeroBits])
          intro i h1 h2
          have hx0 : xorList (certQtP c) 0 0 = 0 := by cases certQtP c <;> rfl
          simp [sig4, zeroBits, hx0, deg4Packed_zero_left]
        -- Helper to kill a `deg_3` equation `∑ j, certQTilde c (1 <<< j) * linForm (M j) = h + linForm u1 * linForm v1 + linForm u2 * linForm v2`
        -- whenever `M j0` is one of `u1`, `u2`, `u1 + u2`, or `v1 + v2`.
        have hkill_ker0_two : ∀ (M : Fin mDim → (Fin c.d → ZMod 2)) (h : F2Fun c.d)
            (u1 v1 u2 v2 : Fin c.d → ZMod 2),
            h ∈ certAmbientSubspace c →
            (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (M j)) =
              h + linForm u1 * linForm v1 + linForm u2 * linForm v2 →
            (∃ j : Fin mDim, M j = u1 ∨ M j = u2 ∨ M j = u1 + u2 ∨ M j = v1 + v2) →
            h ∈ certQtrapSpace c := by
          intro M h u1 v1 u2 v2 hhA hsum ⟨j0, hj0⟩
          have hP2 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (M j)) ∈ polySubspace c.d 2 := by
            rw [hsum]
            exact Submodule.add_mem _ (Submodule.add_mem _ (hA_le_P2 hhA)
              (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega)))
              (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
          obtain ⟨hv, hMlps⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps M hP2
          set v0 := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (M j)
          have hhvA : h + v0 ∈ certAmbientSubspace c := Submodule.add_mem _ hhA (certQtrapSpace_le_ambient c hv)
          have hhv_eq : h + v0 = linForm u1 * linForm v1 + linForm u2 * linForm v2 := by
            simp only [v0, hsum]
            have hhh : h + h = 0 := f2fun_add_self h
            calc h + (h + linForm u1 * linForm v1 + linForm u2 * linForm v2)
                = (h + h) + (linForm u1 * linForm v1 + linForm u2 * linForm v2) := by ring
              _ = _ := by rw [hhh, zero_add]
          have halt : altMat (h + v0) = wedgeMat u1 v1 + wedgeMat u2 v2 := by
            rw [hhv_eq, altMat_add, altMat_linForm_mul_linForm, altMat_linForm_mul_linForm]
          have hhvT : h + v0 ∈ certQtrapSpace c := by
            have hmj := hMlps j0
            rcases hj0 with he | he | he | he
            · rw [he] at hmj
              exact cert_kill_two_wedges_of_allLps_or_zero c hbLen hbAlt hRk2Eq hQstarLe hQtrapIff
                hm4Valid hm4Cov hm6Valid hRk4Cov hRk4Wits hQstarTTLe hhvA halt hmj
            · rw [he] at hmj
              rw [add_comm (wedgeMat u1 v1)] at halt
              exact cert_kill_two_wedges_of_allLps_or_zero c hbLen hbAlt hRk2Eq hQstarLe hQtrapIff
                hm4Valid hm4Cov hm6Valid hRk4Cov hRk4Wits hQstarTTLe hhvA halt hmj
            · rw [he] at hmj
              rw [wedgeMat_sum_rewrite] at halt
              exact cert_kill_two_wedges_of_allLps_or_zero c hbLen hbAlt hRk2Eq hQstarLe hQtrapIff
                hm4Valid hm4Cov hm6Valid hRk4Cov hRk4Wits hQstarTTLe hhvA halt hmj
            · rw [he] at hmj
              have halt2 : altMat (h + v0) = wedgeMat (v1 + v2) u1 + wedgeMat v2 (u1 + u2) := by
                rw [halt, wedgeMat_symm u1 v1, wedgeMat_symm u2 v2, wedgeMat_sum_rewrite]
              exact cert_kill_two_wedges_of_allLps_or_zero c hbLen hbAlt hRk2Eq hQstarLe hQtrapIff
                hm4Valid hm4Cov hm6Valid hRk4Cov hRk4Wits hQstarTTLe hhvA halt2 hmj
          have hh_eq : h = (h + v0) + v0 := by rw [add_assoc, f2fun_add_self, add_zero]
          exact hh_eq ▸ Submodule.add_mem _ hhvT hv
        -- Helper: when `sig4 a1 a2 = zeroBits`, `Aprod` expands into `∑ j, Q_j * M_A j + la1 * la2` with an index `jA`
        -- where `M_A jA = la1`!
        have hA_deg3_of_sig0 : sig4 a1 a2 = zeroBits →
            ∃ (MA : Fin mDim → (Fin c.d → ZMod 2)) (jA : Fin mDim),
              MA jA = la1 ∧
              Aprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) + linForm la1 * linForm la2 := by
          intro hsigA0
          rcases ha_norm with ⟨ha1_0, ha2_pos_imp⟩ | ⟨ha1_pos, ha12, ha2xor⟩
          · subst ha1_0
            have ha2_ne0 : a2 ≠ 0 := by
              intro ha2_0; subst ha2_0
              apply hgNotP2
              have hA0 : Aprod = linForm la1 * linForm la2 := by simp [Aprod, certQTilde_zero]
              have hg_eq : (certQTilde c uIdx + linForm lu + constFun cu) *
                  (certQTilde c vIdx + linForm lv + constFun cv) = Aprod + (vg0 + vg1) := by
                rw [hmul_uv, hnorm_uv]; ring
              rw [hg_eq, hA0]
              exact Submodule.add_mem _
                (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
                (hA_le_P2 (certQtrapSpace_le_ambient c (Submodule.add_mem _ hvg0 hvg1)))
            have hbit_ex : ∃ j : Fin mDim, a2.testBit j.val = true := by
              by_contra hnone; push Not at hnone; apply ha2_ne0
              apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit]
              by_cases hk : k < mDim
              · exact Bool.eq_false_iff.mpr (hnone ⟨k, hk⟩)
              · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ha2_lt (Nat.pow_le_pow_right (by omega) (by omega)))
            rcases hbit_ex with ⟨jA, hjA⟩
            refine ⟨fun j => if a2.testBit j.val then la1 else 0, jA, by simp [hjA], ?_⟩
            simp only [Aprod, certQTilde_zero, zero_add, mul_add, certQTilde_lt_qstar_sum c ha2_lt,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp [linForm_zero, mul_comm]
          · have hres := htrieA a1 a2 (by omega) ha1_pos (by rw [hlimM_eq]; exact ha1_lt)
              (by rw [haLen]; exact lt_of_lt_of_le ha1_lt hlimM_le) ha12 (by rw [hlimM_eq]; exact ha2_lt) ha2xor
            simp only [Nat.sub_zero] at hres
            rw [hsig_eq_allQTT a1 a2 (lt_of_lt_of_le ha1_lt hlimM_le) (lt_of_lt_of_le ha2_lt hlimM_le),
                hsigA0] at hres
            have hzf : zeroBits.all (· == false) = true := by simp [zeroBits]
            rcases hres with ⟨_, hcom, rfl, rfl⟩ | ⟨hbad, _⟩
            · obtain ⟨hlen2, h12, _⟩ := certQTilde_common_mul c hd hokRk2 hcom hokCommon
              set b1 := (c.rk2Basis[1]'(by omega)).2.2
              let MA : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                if j.val = 0 then natToVec c.d b1 + la2 else if j.val = 1 then la1 else 0
              refine ⟨MA, ⟨1, by omega⟩, by simp [MA], ?_⟩
              have hsum : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) =
                  certQTilde c 1 * linForm (natToVec c.d b1 + la2) + certQTilde c 2 * linForm la1 := by
                have hsplit : ∀ j : Fin mDim,
                    certQTilde c (1 <<< j.val) * linForm (MA j) =
                    (if j = ⟨0, by omega⟩ then certQTilde c 1 * linForm (natToVec c.d b1 + la2) else 0) +
                    (if j = ⟨1, by omega⟩ then certQTilde c 2 * linForm la1 else 0) := fun j => by
                  by_cases h0 : j = ⟨0, by omega⟩
                  · subst h0; have hne : (⟨0, by omega⟩ : Fin mDim) ≠ ⟨1, by omega⟩ := by intro h; simp at h
                    simp [MA, hne]
                  · by_cases h1 : j = ⟨1, by omega⟩
                    · subst h1; simp [MA, h0]
                    · have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
                      have hv1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
                      simp [MA, hv0, hv1, h0, h1, linForm_zero]
                simp_rw [hsplit, Finset.sum_add_distrib]
                rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h),
                    Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
                simp
              rw [hsum, linForm_add, mul_add, ← h12]
              simp only [Aprod]; ring
            · rw [hzf] at hbad; exact absurd hbad (by decide)
        -- Helper: split `certQTilde c idx * linForm l` into `qp` + `qstar` parts.
        -- Now case-split on the 3 main branches of `(x1, x2)`!
        rcases hx_norm with ⟨hx1_0, _⟩ | ⟨hx1_pos, hx12, hx2xor⟩
        · -- BRANCH 1: `x1 = 0`, so `Xprod = linForm lx1 * (certQTilde c x2 + linForm lx2)`.
          subst hx1_0
          have hsigX0 : sig4 0 x2 = zeroBits := hsig_zero_left x2
          rw [hsigX0] at hsig_match
          set qpIdx := x2 >>> mDim
          have hqp_lt : qpIdx < 2 ^ c.qprimeBasis.length := by
            have hk_eq : kDim = mDim + c.qprimeBasis.length := by simp [kDim, certQtP, certQstarP, certQprimeP, mDim]
            rw [show qpIdx = x2 >>> mDim from rfl, Nat.shiftRight_eq_div_pow,
                Nat.div_lt_iff_lt_mul (Nat.two_pow_pos mDim), ← Nat.pow_add, add_comm, ← hk_eq]
            exact hx2_lt
          have hX_exp : Xprod = quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
              (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) +
              linForm lx1 * linForm lx2 := by
            simp only [Xprod, certQTilde_zero, zero_add, mul_add, certQTilde_split c x2]
            have hsum_eq : linForm lx1 * (∑ j : Fin mDim, if x2.testBit j.val then certQTilde c (1 <<< j.val) else 0) =
                ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [linForm_zero, mul_comm]
            rw [hsum_eq, mul_comm (linForm lx1) (quadFunOfAlt _)]
            simp only [qpIdx]; ring
          rcases z2_eq_zero_or_one γ with rfl | rfl
          · -- Subcase 1a: `γ = 0`.
            simp only [zero_smul, add_zero] at hmain
            by_cases hqp0 : qpIdx = 0
            · have hx0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
              rw [hqp0, hx0, natToAltMat_zero, quadFunOfAlt_zero, zero_mul, zero_add] at hX_exp
              let Mx : Fin mDim → (Fin c.d → ZMod 2) := fun j => if x2.testBit j.val then lx1 else 0
              have hsum_eq : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) =
                  f' + linForm lx1 * linForm lx2 := by
                have h1 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                    linForm lx1 * linForm lx2 = f' := hX_exp.symm.trans hmain
                have h2 := congrArg (· + linForm lx1 * linForm lx2) h1
                simpa only [add_assoc, f2fun_add_self, add_zero] using h2
              have hP2 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) ∈ polySubspace c.d 2 := by
                rw [hsum_eq]; exact Submodule.add_mem _ (hA_le_P2 hf'A)
                  (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
              obtain ⟨hv0, _⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps Mx hP2
              set v0 := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)
              have hfvA : f' + v0 ∈ certAmbientSubspace c := Submodule.add_mem _ hf'A (certQtrapSpace_le_ambient c hv0)
              have hfv_eq : f' + v0 = linForm lx1 * linForm lx2 := by
                rw [show v0 = f' + linForm lx1 * linForm lx2 from hsum_eq, ← add_assoc, f2fun_add_self, zero_add]
              have hfvT := cert_kill_rk2 c hRk2Eq hQstarLe hfvA (by rw [hfv_eq, altMat_linForm_mul_linForm])
              exact (show f' = (f' + v0) + v0 by rw [add_assoc, f2fun_add_self, add_zero]) ▸ Submodule.add_mem _ hfvT hv0
            · have heq_qp : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                  (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) =
                  f' + linForm lx1 * linForm lx2 + linForm 0 * linForm 0 := by
                have h1 : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                    (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) +
                    linForm lx1 * linForm lx2 = f' := hX_exp.symm.trans hmain
                have h2 := congrArg (· + linForm lx1 * linForm lx2) h1
                simpa only [linForm_zero, mul_zero, add_zero, add_assoc, f2fun_add_self] using h2
              exact cert_qp_reduce_and_kill c hd_pos hd hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
                hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hRk4Cov hRk4Wits hQstarTTLe
                (Nat.pos_of_ne_zero hqp0) hqp_lt lx1 lx2 0 0 _ hf'A heq_qp
          · -- Subcase 1b: `γ = 1`.
            simp only [one_smul, ↓reduceIte] at hmain hsig_match
            obtain ⟨MA, jA, hMAjA, hA_exp⟩ := hA_deg3_of_sig0 hsig_match.symm
            let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j => (if x2.testBit j.val then lx1 else 0) + MA j
            have hsum_tot : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
              have h1 := hX_exp.symm.trans (hmain.trans (congrArg (f' + ·) hA_exp))
              have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                  (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) +
                  (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by simp only [Mtot, linForm_add, mul_add]
              rw [hsplit]
              have hadd := congrArg (· + ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) +
                  linForm lx1 * linForm lx2)) h1
              set SA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)
              set Lx := linForm lx1 * linForm lx2
              have hSA : SA + SA = 0 := f2fun_add_self SA
              have hLx : Lx + Lx = 0 := f2fun_add_self Lx
              calc quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                    ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) + SA)
                  = (quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm lx1 +
                      (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (if x2.testBit j.val then lx1 else 0)) + Lx) +
                    (SA + Lx) := by
                      calc _ = _ + (Lx + Lx) := by rw [hLx, add_zero]
                        _ = _ := by ring
                _ = (f' + (SA + linForm la1 * linForm la2)) + (SA + Lx) := hadd
                _ = (SA + SA) + (f' + Lx + linForm la1 * linForm la2) := by ring
                _ = f' + Lx + linForm la1 * linForm la2 := by rw [hSA, zero_add]
            by_cases hqp0 : qpIdx = 0
            · have hx0 : xorList (certQprimeP c) 0 0 = 0 := by cases certQprimeP c <;> rfl
              rw [hqp0, hx0, natToAltMat_zero, quadFunOfAlt_zero, zero_mul, zero_add] at hsum_tot
              refine hkill_ker0_two Mtot f' lx1 lx2 la1 la2 hf'A hsum_tot ⟨jA, ?_⟩
              simp only [Mtot, hMAjA]
              cases x2.testBit jA.val
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr (Or.inl rfl))
            · exact cert_qp_reduce_and_kill c hd_pos hd hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
                hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hRk4Cov hRk4Wits hQstarTTLe
                (Nat.pos_of_ne_zero hqp0) hqp_lt lx1 lx2 la1 la2 Mtot hf'A hsum_tot
        · -- `0 < x1 < x2 < x1 ^^^ x2 < 2 ^ kDim`: split on `x2 < 2 ^ mDim` (Branch 2) vs `2 ^ mDim ≤ x2` (Branch 3)!
          by_cases hx2_M : x2 < 2 ^ mDim
          · -- BRANCH 2: `x1, x2 < 2 ^ mDim` (both in `Q*`).
            have hx1_M : x1 < 2 ^ mDim := by omega
            have hresX := htrieA x1 x2 (by omega) hx1_pos (by rw [hlimM_eq]; exact hx1_M)
              (by rw [haLen]; omega) hx12 (by rw [hlimM_eq]; exact hx2_M) hx2xor
            simp only [Nat.sub_zero] at hresX
            rw [hsig_eq_allQTT x1 x2 hx1_lt hx2_lt] at hresX
            rcases hresX with ⟨hsigX_allf, hcom, rfl, rfl⟩ | ⟨hsigX_ne0, hx_in_trie⟩
            · -- Subcase 2a: `sig4 1 2 = zeroBits` and `hasCommon = true`.
              have hsigX0 : sig4 1 2 = zeroBits := (hsig_all_false_iff _ (by simp [sig4])).mp hsigX_allf
              rw [hsigX0] at hsig_match
              obtain ⟨hlen2, h12, _⟩ := certQTilde_common_mul c hd hokRk2 hcom hokCommon
              set b1 := (c.rk2Basis[1]'(by omega)).2.2
              let Mx : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                if j.val = 0 then natToVec c.d b1 + lx2 else if j.val = 1 then lx1 else 0
              have hX_exp : Xprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                  linForm lx1 * linForm lx2 := by
                have hsum : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) =
                    certQTilde c 1 * linForm (natToVec c.d b1 + lx2) + certQTilde c 2 * linForm lx1 := by
                  have hsplit : ∀ j : Fin mDim,
                      certQTilde c (1 <<< j.val) * linForm (Mx j) =
                      (if j = ⟨0, by omega⟩ then certQTilde c 1 * linForm (natToVec c.d b1 + lx2) else 0) +
                      (if j = ⟨1, by omega⟩ then certQTilde c 2 * linForm lx1 else 0) := fun j => by
                    by_cases h0 : j = ⟨0, by omega⟩
                    · subst h0; have hne : (⟨0, by omega⟩ : Fin mDim) ≠ ⟨1, by omega⟩ := by intro h; simp at h
                      simp [Mx, hne]
                    · by_cases h1 : j = ⟨1, by omega⟩
                      · subst h1; simp [Mx, h0]
                      · have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
                        have hv1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
                        simp [Mx, hv0, hv1, h0, h1, linForm_zero]
                  simp_rw [hsplit, Finset.sum_add_distrib]
                  rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h),
                      Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
                  simp
                rw [hsum, linForm_add, mul_add, ← h12]
                simp only [Xprod]; ring
              rcases z2_eq_zero_or_one γ with rfl | rfl
              · simp only [zero_smul, add_zero] at hmain
                have hsum_eq : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) =
                    f' + linForm lx1 * linForm lx2 := by
                  have h1 := hX_exp.symm.trans hmain
                  have h2 := congrArg (· + linForm lx1 * linForm lx2) h1
                  simpa only [add_assoc, f2fun_add_self, add_zero] using h2
                have hP2 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) ∈ polySubspace c.d 2 := by
                  rw [hsum_eq]; exact Submodule.add_mem _ (hA_le_P2 hf'A)
                    (polySubspace_mul_mem_of_le (linForm_mem_polySubspace_one _) (linForm_mem_polySubspace_one _) (by omega))
                obtain ⟨hv0, _⟩ := cert_ker0_sound c hd_pos hd hokRk2 hokCommon hTri hokKer0 hokAllLps Mx hP2
                set v0 := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)
                have hfvA : f' + v0 ∈ certAmbientSubspace c := Submodule.add_mem _ hf'A (certQtrapSpace_le_ambient c hv0)
                have hfv_eq : f' + v0 = linForm lx1 * linForm lx2 := by
                  rw [show v0 = f' + linForm lx1 * linForm lx2 from hsum_eq, ← add_assoc, f2fun_add_self, zero_add]
                have hfvT := cert_kill_rk2 c hRk2Eq hQstarLe hfvA (by rw [hfv_eq, altMat_linForm_mul_linForm])
                exact (show f' = (f' + v0) + v0 by rw [add_assoc, f2fun_add_self, add_zero]) ▸ Submodule.add_mem _ hfvT hv0
              · simp only [one_smul, ↓reduceIte] at hmain hsig_match
                obtain ⟨MA, jA, hMAjA, hA_exp⟩ := hA_deg3_of_sig0 hsig_match.symm
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j => Mx j + MA j
                have hsum_tot : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                  have h1 := hX_exp.symm.trans (hmain.trans (congrArg (f' + ·) hA_exp))
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                      (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => by simp only [Mtot, linForm_add, mul_add]
                  rw [hsplit]
                  have hadd := congrArg (· + ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) +
                      linForm lx1 * linForm lx2)) h1
                  set SA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)
                  set Lx := linForm lx1 * linForm lx2
                  have hSA : SA + SA = 0 := f2fun_add_self SA
                  have hLx : Lx + Lx = 0 := f2fun_add_self Lx
                  calc (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + SA
                      = ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + Lx) + (SA + Lx) := by
                          calc _ = _ + (Lx + Lx) := by rw [hLx, add_zero]
                            _ = _ := by ring
                    _ = (f' + (SA + linForm la1 * linForm la2)) + (SA + Lx) := hadd
                    _ = (SA + SA) + (f' + Lx + linForm la1 * linForm la2) := by ring
                    _ = f' + Lx + linForm la1 * linForm la2 := by rw [hSA, zero_add]
                -- Check `j = 1`! Notice `MA ⟨1, _⟩` is EITHER `la1` or `0` (Wait: inspect `a1 = 0` vs `a1 = 1, a2 = 2` directly!).
                -- Actually let's check both possibilities for `a1, a2` cleanly!
                rcases ha_norm with ⟨ha1_0, _⟩ | ⟨ha1_pos, ha12, ha2xor⟩
                · subst ha1_0
                  let MA0 : Fin mDim → (Fin c.d → ZMod 2) := fun j => if a2.testBit j.val then la1 else 0
                  have hA0 : Aprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA0 j)) + linForm la1 * linForm la2 := by
                    simp only [Aprod, certQTilde_zero, zero_add, mul_add, certQTilde_lt_qstar_sum c ha2_lt, Finset.mul_sum]
                    congr 1
                    refine Finset.sum_congr rfl fun j _ => by dsimp only [MA0]; split_ifs <;> simp [linForm_zero, mul_comm]
                  let Mtot0 : Fin mDim → (Fin c.d → ZMod 2) := fun j => Mx j + MA0 j
                  have hsum0 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot0 j)) =
                      f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                    have h1 := hX_exp.symm.trans (hmain.trans (congrArg (f' + ·) hA0))
                    have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot0 j)) =
                        (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                        (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA0 j)) := by
                      rw [← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun j _ => by simp only [Mtot0, linForm_add, mul_add]
                    rw [hsplit]
                    have hadd := congrArg (· + ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA0 j)) +
                        linForm lx1 * linForm lx2)) h1
                    set SA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA0 j)
                    set Lx := linForm lx1 * linForm lx2
                    have hSA : SA + SA = 0 := f2fun_add_self SA
                    have hLx : Lx + Lx = 0 := f2fun_add_self Lx
                    calc (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + SA
                        = ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + Lx) + (SA + Lx) := by
                            calc _ = _ + (Lx + Lx) := by rw [hLx, add_zero]
                              _ = _ := by ring
                      _ = (f' + (SA + linForm la1 * linForm la2)) + (SA + Lx) := hadd
                      _ = (SA + SA) + (f' + Lx + linForm la1 * linForm la2) := by ring
                      _ = f' + Lx + linForm la1 * linForm la2 := by rw [hSA, zero_add]
                  refine hkill_ker0_two Mtot0 f' lx1 lx2 la1 la2 hf'A hsum0 ⟨⟨1, by omega⟩, ?_⟩
                  simp only [Mtot0, Mx, MA0]
                  cases a2.testBit 1
                  · exact Or.inl (by simp)
                  · exact Or.inr (Or.inr (Or.inl (by simp)))
                · have hresA := htrieA a1 a2 (by omega) ha1_pos (by rw [hlimM_eq]; exact ha1_lt)
                    (by rw [haLen]; exact lt_of_lt_of_le ha1_lt hlimM_le) ha12 (by rw [hlimM_eq]; exact ha2_lt) ha2xor
                  simp only [Nat.sub_zero] at hresA
                  rw [hsig_eq_allQTT a1 a2 (lt_of_lt_of_le ha1_lt hlimM_le) (lt_of_lt_of_le ha2_lt hlimM_le),
                      ← hsig_match] at hresA
                  have hzf : zeroBits.all (· == false) = true := by simp [zeroBits]
                  rcases hresA with ⟨_, _, rfl, rfl⟩ | ⟨hbad, _⟩
                  · let MA1 : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                      if j.val = 0 then natToVec c.d b1 + la2 else if j.val = 1 then la1 else 0
                    have hA1 : Aprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)) + linForm la1 * linForm la2 := by
                      have hsum : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)) =
                          certQTilde c 1 * linForm (natToVec c.d b1 + la2) + certQTilde c 2 * linForm la1 := by
                        have hsplit : ∀ j : Fin mDim,
                            certQTilde c (1 <<< j.val) * linForm (MA1 j) =
                            (if j = ⟨0, by omega⟩ then certQTilde c 1 * linForm (natToVec c.d b1 + la2) else 0) +
                            (if j = ⟨1, by omega⟩ then certQTilde c 2 * linForm la1 else 0) := fun j => by
                          by_cases h0 : j = ⟨0, by omega⟩
                          · subst h0; have hne : (⟨0, by omega⟩ : Fin mDim) ≠ ⟨1, by omega⟩ := by intro h; simp at h
                            simp [MA1, hne]
                          · by_cases h1 : j = ⟨1, by omega⟩
                            · subst h1; simp [MA1, h0]
                            · have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
                              have hv1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
                              simp [MA1, hv0, hv1, h0, h1, linForm_zero]
                        simp_rw [hsplit, Finset.sum_add_distrib]
                        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h),
                            Finset.sum_eq_single ⟨1, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
                        simp
                      rw [hsum, linForm_add, mul_add, ← h12]; simp only [Aprod]; ring
                    let Mtot1 : Fin mDim → (Fin c.d → ZMod 2) := fun j => Mx j + MA1 j
                    have hsum1 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot1 j)) =
                        f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                      have h1 := hX_exp.symm.trans (hmain.trans (congrArg (f' + ·) hA1))
                      have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot1 j)) =
                          (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) +
                          (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)) := by
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun j _ => by simp only [Mtot1, linForm_add, mul_add]
                      rw [hsplit]
                      have hadd := congrArg (· + ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)) +
                          linForm lx1 * linForm lx2)) h1
                      set SA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA1 j)
                      set Lx := linForm lx1 * linForm lx2
                      have hSA : SA + SA = 0 := f2fun_add_self SA
                      have hLx : Lx + Lx = 0 := f2fun_add_self Lx
                      calc (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + SA
                          = ((∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mx j)) + Lx) + (SA + Lx) := by
                              calc _ = _ + (Lx + Lx) := by rw [hLx, add_zero]
                                _ = _ := by ring
                        _ = (f' + (SA + linForm la1 * linForm la2)) + (SA + Lx) := hadd
                        _ = (SA + SA) + (f' + Lx + linForm la1 * linForm la2) := by ring
                        _ = f' + Lx + linForm la1 * linForm la2 := by rw [hSA, zero_add]
                    refine hkill_ker0_two Mtot1 f' lx1 lx2 la1 la2 hf'A hsum1 ⟨⟨1, by omega⟩, ?_⟩
                    exact Or.inr (Or.inr (Or.inl (by simp [Mtot1, Mx, MA1])))
                  · rw [hzf] at hbad; exact absurd hbad (by decide)
            · -- Subcase 2b: `sig4 x1 x2 ≠ zeroBits`.
              have hsigX_ne_z : sig4 x1 x2 ≠ zeroBits := fun h => by
                rw [h] at hsigX_ne0; simp [zeroBits] at hsigX_ne0
              have hγ1 : γ = 1 := by
                rcases z2_eq_zero_or_one γ with rfl | rfl
                · have hne01 : (0 : ZMod 2) ≠ 1 := by decide
                  simp only [hne01, ↓reduceIte] at hsig_match
                  exact absurd hsig_match hsigX_ne_z
                · rfl
              subst hγ1
              simp only [one_smul, ↓reduceIte] at hmain hsig_match
              have ha_nz : 0 < a1 ∧ a1 < a2 ∧ a2 < a1 ^^^ a2 := by
                rcases ha_norm with ⟨rfl, _⟩ | h
                · rw [hsig_zero_left] at hsig_match; exact absurd hsig_match hsigX_ne_z
                · exact h
              have hresA := htrieA a1 a2 (by omega) ha_nz.1 (by rw [hlimM_eq]; exact ha1_lt)
                (by rw [haLen]; exact lt_of_lt_of_le ha1_lt hlimM_le) ha_nz.2.1 (by rw [hlimM_eq]; exact ha2_lt) ha_nz.2.2
              simp only [Nat.sub_zero] at hresA
              rw [hsig_eq_allQTT a1 a2 (lt_of_lt_of_le ha1_lt hlimM_le) (lt_of_lt_of_le ha2_lt hlimM_le),
                  ← hsig_match] at hresA
              have ha_in_trie : (a1, a2) ∈ trieA.lookup (sig4 x1 x2) := by
                rcases hresA with ⟨hbad, _⟩ | ⟨_, hmem⟩
                · rw [hsigX_ne0] at hbad; exact absurd hbad (by decide)
                · exact hmem
              by_cases hsame : (x1, x2) = (a1, a2)
              · -- Sub-subcase 2b-i: `(x1, x2) = (a1, a2)`.
                simp only [Prod.mk.injEq] at hsame
                rcases hsame with ⟨rfl, rfl⟩
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                  (if x1.testBit j.val then lx2 + la2 else 0) + (if x2.testBit j.val then lx1 + la1 else 0)
                have hsum_tot : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                  have hexp : Xprod + Aprod =
                      certQTilde c x1 * linForm (lx2 + la2) + certQTilde c x2 * linForm (lx1 + la1) +
                      linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by
                    simp only [Xprod, Aprod, linForm_add]
                    have hq12 := f2fun_add_self (certQTilde c x1 * certQTilde c x2)
                    calc (certQTilde c x1 + linForm lx1) * (certQTilde c x2 + linForm lx2) +
                          (certQTilde c x1 + linForm la1) * (certQTilde c x2 + linForm la2)
                        = (certQTilde c x1 * certQTilde c x2 + certQTilde c x1 * certQTilde c x2) +
                          certQTilde c x1 * (linForm lx2 + linForm la2) +
                          certQTilde c x2 * (linForm lx1 + linForm la1) +
                          linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by ring
                      _ = _ := by rw [hq12, zero_add]
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      certQTilde c x1 * linForm (lx2 + la2) + certQTilde c x2 * linForm (lx1 + la1) := by
                    rw [certQTilde_lt_qstar_sum c hx1_M, certQTilde_lt_qstar_sum c hx2_M,
                        Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [Mtot, linForm_add, mul_add]
                    congr 1
                    · by_cases h : x1.testBit j.val = true <;> simp [h, linForm_zero, linForm_add, mul_add]
                    · by_cases h : x2.testBit j.val = true <;> simp [h, linForm_zero, linForm_add, mul_add]
                  rw [hsplit]
                  have h1 : Xprod + Aprod = f' := by
                    rw [hmain, add_assoc, f2fun_add_self, add_zero]
                  rw [hexp] at h1
                  have h2 := congrArg (· + (linForm lx1 * linForm lx2 + linForm la1 * linForm la2)) h1
                  set L := linForm lx1 * linForm lx2 + linForm la1 * linForm la2
                  have hLL : L + L = 0 := f2fun_add_self L
                  calc certQTilde c x1 * linForm (lx2 + la2) + certQTilde c x2 * linForm (lx1 + la1)
                      = (certQTilde c x1 * linForm (lx2 + la2) + certQTilde c x2 * linForm (lx1 + la1) +
                          linForm lx1 * linForm lx2 + linForm la1 * linForm la2) + L := by
                          calc _ = _ + (L + L) := by rw [hLL, add_zero]
                            _ = _ := by simp only [L]; ring
                    _ = f' + L := h2
                    _ = f' + linForm lx1 * linForm lx2 + linForm la1 * linForm la2 := by simp only [L]; ring
                have hdiff_bit : ∃ j : Fin mDim, x1.testBit j.val ≠ x2.testBit j.val := by
                  by_contra hall; push Not at hall
                  have heq_x : x1 = x2 := by
                    apply Nat.eq_of_testBit_eq; intro k
                    by_cases hk : k < mDim
                    · exact hall ⟨k, hk⟩
                    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx1_M (Nat.pow_le_pow_right (by omega) (by omega))),
                          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx2_M (Nat.pow_le_pow_right (by omega) (by omega)))]
                  omega
                rcases hdiff_bit with ⟨j0, hj0⟩
                refine hkill_ker0_two Mtot f' lx1 lx2 la1 la2 hf'A hsum_tot ⟨j0, ?_⟩
                simp only [Mtot]
                cases h1 : x1.testBit j0.val <;> cases h2 : x2.testBit j0.val
                · exact absurd (h1.trans h2.symm) hj0
                · exact Or.inr (Or.inr (Or.inl (by simp)))
                · exact Or.inr (Or.inr (Or.inr (by simp)))
                · exact absurd (h1.trans h2.symm) hj0
              · -- Sub-subcase 2b-ii: `(x1, x2) ≠ (a1, a2)`, valid `hasCommon` collision!
                have hcoll := SigTrie.validQstar_sound hvq (sig4 x1 x2) hx_in_trie ha_in_trie hsame
                have hex_r : c.hasCommon = true ∧
                    ∃ r1 r2 r3 r4,
                      1 ≤ r1 ∧ r1 ≤ 3 ∧ 1 ≤ r4 ∧ r4 ≤ 3 ∧ r1 ≠ r4 ∧
                      (r1 = a1 ∨ r1 = a2 ∨ r1 = a1 ^^^ a2) ∧
                      (r2 = a1 ∨ r2 = a2 ∨ r2 = a1 ^^^ a2) ∧ r1 ≠ r2 ∧
                      (r1 = x1 ∨ r1 = x2 ∨ r1 = x1 ^^^ x2) ∧
                      (r3 = x1 ∨ r3 = x2 ∨ r3 = x1 ^^^ x2) ∧ r1 ≠ r3 ∧
                      r3 = r2 ^^^ r4 := by
                  rcases hcoll with h1 | h2
                  · obtain ⟨hcom, r1, r3, r2, r4, h1a, h1b, h4a, h4b, h14, h1x, h3x, h13, h1a', h2a', h12, h2eq⟩ :=
                      isValidQstarColl_sound (by omega) (by omega) ⟨hx1_pos, by omega⟩ ⟨ha_nz.1, by omega⟩ h1
                    exact ⟨hcom, r1, r2, r3, r4, h1a, h1b, h4a, h4b, h14, h1a', h2a', h12, h1x, h3x, h13,
                      by rw [h2eq, nat_xor_cancel_right]⟩
                  · exact isValidQstarColl_sound (by omega) (by omega) ⟨ha_nz.1, by omega⟩ ⟨hx1_pos, by omega⟩ h2
                rcases hex_r with ⟨hcom, r1, r2, r3, r4, hr1a, hr1b, hr4a, hr4b, hr14,
                  hr1_A, hr2_A, hr12, hr1_X, hr3_X, hr13, hr3_eq⟩
                obtain ⟨hlen2, h12_mul, hr14_mul⟩ := certQTilde_common_mul c hd hokRk2 hcom hokCommon
                set b1 := (c.rk2Basis[1]'(by omega)).2.2
                obtain ⟨vc, hvc, hmul_r14⟩ := hr14_mul r1 r4 hr1a hr1b hr4a hr4b hr14
                obtain ⟨lA1, lA2, vA, hvA, hA_ch⟩ := plane_change_mod_qtrap c a1 a2 r1 r2 hr12 hr1_A hr2_A la1 la2
                obtain ⟨lX1, lX2, vX, hvX, hX_ch⟩ := plane_change_mod_qtrap c x1 x2 r1 r3 hr13 hr1_X hr3_X lx1 lx2
                have hr1_lt : r1 < 2 ^ mDim := by
                  rcases hr1_A with rfl | rfl | rfl
                  · exact ha1_lt
                  · exact ha2_lt
                  · exact Nat.xor_lt_two_pow ha1_lt ha2_lt
                have hr2_lt : r2 < 2 ^ mDim := by
                  rcases hr2_A with rfl | rfl | rfl
                  · exact ha1_lt
                  · exact ha2_lt
                  · exact Nat.xor_lt_two_pow ha1_lt ha2_lt
                have hr4_lt : r4 < 2 ^ mDim := by
                  have h4le : 4 ≤ 2 ^ mDim := by
                    calc 4 = 2 ^ 2 := by norm_num
                      _ ≤ 2 ^ mDim := Nat.pow_le_pow_right (by omega) hlen2
                  omega
                have hr2_ge4 : 4 ≤ r2 := by
                  by_contra hlt4
                  -- `r1, r2 ∈ {1, 2, 3}` and `r1 ≠ r2`, so `{r1, r2, r1 ^^^ r2} = {1, 2, 3}`, forcing `(a1, a2) = (1, 2)`!
                  have hr2_pos : 0 < r2 := by
                    rcases hr2_A with rfl | rfl | rfl
                    · exact ha_nz.1
                    · omega
                    · have : a1 ≠ a2 := by omega
                      by_contra h0; exact this (nat_xor_eq_zero_iff.mp (by omega))
                  have ha_in3 : a1 < 4 ∧ a2 < 4 := by
                    have hsub : ∀ z, (z = a1 ∨ z = a2 ∨ z = a1 ^^^ a2) → z = r1 ∨ z = r2 ∨ z = r1 ^^^ r2 := by
                      intro z hz
                      rcases hr1_A with rfl | rfl | rfl <;> rcases hr2_A with rfl | rfl | rfl <;>
                        rcases hz with rfl | rfl | rfl <;>
                        first | exact absurd rfl hr12 | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
                          exact Or.inr (Or.inr rfl) |
                          (right; right; simp [Nat.xor_comm, nat_xor_cancel_left])
                    have hr12_lt : r1 ^^^ r2 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)
                    constructor
                    · rcases hsub a1 (Or.inl rfl) with rfl | rfl | rfl <;> omega
                    · rcases hsub a2 (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> omega
                  have ha12_eq : a1 = 1 ∧ a2 = 2 := by
                    have h1 : a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
                    have h2 : a2 = 1 ∨ a2 = 2 ∨ a2 = 3 := by omega
                    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
                      subst h1 <;> subst h2 <;> simp at ha_nz ⊢
                  rw [ha12_eq.1, ha12_eq.2] at hsig_match
                  -- Now `sig4 1 2 = zeroBits`, contradicting `hsigX_ne_z`!
                  apply hsigX_ne_z
                  rw [hsig_match]
                  apply List.ext_getElem (by simp [sig4, zeroBits])
                  intro qIdx h1 h2
                  have hq : qIdx < c.quadsL.length := by simpa [sig4] using h1
                  have hdeg4 := hdeg4_prod 1 2 0 0 qIdx hq
                  simp only [linForm_zero, add_zero, h12_mul] at hdeg4
                  set q := c.quadsL[qIdx]'hq
                  have hord := List.all_eq_true.mp hQuadsL q (List.getElem_mem hq)
                  have hord' := hord
                  simp only [quadOrdered, Bool.and_eq_true, decide_eq_true_eq] at hord'
                  rcases hord' with ⟨⟨⟨hab, hbc⟩, hce⟩, hed⟩
                  set a : Fin c.d := ⟨q &&& 15, by omega⟩
                  set b : Fin c.d := ⟨(q >>> 4) &&& 15, by omega⟩
                  set cc : Fin c.d := ⟨(q >>> 8) &&& 15, by omega⟩
                  set e : Fin c.d := ⟨(q >>> 12) &&& 15, by omega⟩
                  have hcard : ({a, b, cc, e} : Finset (Fin c.d)).card = 4 := by
                    have h1' : a ≠ b := fun h => by have := congrArg Fin.val h; simp [a, b] at this; omega
                    have h2' : a ≠ cc := fun h => by have := congrArg Fin.val h; simp [a, cc] at this; omega
                    have h3' : a ≠ e := fun h => by have := congrArg Fin.val h; simp [a, e] at this; omega
                    have h4' : b ≠ cc := fun h => by have := congrArg Fin.val h; simp [b, cc] at this; omega
                    have h5' : b ≠ e := fun h => by have := congrArg Fin.val h; simp [b, e] at this; omega
                    have h6' : cc ≠ e := fun h => by have := congrArg Fin.val h; simp [cc, e] at this; omega
                    simp [h1', h2', h3', h4', h5', h6']
                  have h0 : anfCoeffAt ({a, b, cc, e} : Finset (Fin c.d))
                      (certQTilde c 1 * linForm (natToVec c.d b1)) = 0 :=
                    anfCoeffAt_eq_zero_of_mem_polySubspace (by omega)
                      (polySubspace_mul_mem_of_le (certQTilde_mem_polySubspace c 1) (linForm_mem_polySubspace_one _) (by omega : 2 + 1 ≤ 3))
                  rw [h0] at hdeg4
                  simp only [zeroBits, List.getElem_map]
                  cases hb : (sig4 1 2)[qIdx]'h1
                  · rfl
                  · rw [hb] at hdeg4; exact absurd hdeg4 (by decide)
                -- Now `4 ≤ r2 < 2 ^ mDim`, so `r2` has a set bit `j2 ≥ 2`!
                have hj2_ex : ∃ j2 : Fin mDim, 2 ≤ j2.val ∧ r2.testBit j2.val = true := by
                  by_contra hnone; push Not at hnone
                  have hlt4 : r2 < 4 := by
                    have hmod : r2 % 4 = r2 := by
                      apply Nat.eq_of_testBit_eq; intro k
                      change (r2 % 2 ^ 2).testBit k = r2.testBit k
                      rw [Nat.testBit_mod_two_pow]
                      by_cases hk2 : k < 2
                      · simp [hk2]
                      · simp only [hk2, decide_false, Bool.false_and]
                        by_cases hkm : k < mDim
                        · exact (Bool.eq_false_iff.mpr (hnone ⟨k, hkm⟩ (show 2 ≤ k by omega))).symm
                        · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hr2_lt (Nat.pow_le_pow_right (by omega) (by omega)))).symm
                    have := Nat.mod_lt r2 (by omega : 0 < 4); omega
                  omega
                rcases hj2_ex with ⟨j2, hj2_ge, hj2_bit⟩
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                  (if j.val = 0 then natToVec c.d b1 else 0) +
                  (if r1.testBit j.val then lX2 + lA2 else 0) +
                  (if r2.testBit j.val then lX1 + lA1 else 0) +
                  (if r4.testBit j.val then lX1 else 0)
                set h' := f' + vX + vA + vc
                have hh'A : h' ∈ certAmbientSubspace c :=
                  Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hf'A
                    (certQtrapSpace_le_ambient c hvX)) (certQtrapSpace_le_ambient c hvA))
                    (certQtrapSpace_le_ambient c hvc)
                have hsum_tot : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    h' + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2 := by
                  have h1 : (certQTilde c r1 + linForm lX1) * (certQTilde c r3 + linForm lX2) +
                      (certQTilde c r1 + linForm lA1) * (certQTilde c r2 + linForm lA2) = f' + vX + vA := by
                    have hxa : Xprod + Aprod = f' := by rw [hmain, add_assoc, f2fun_add_self, add_zero]
                    dsimp only [Xprod, Aprod] at hxa
                    rw [hX_ch, hA_ch] at hxa
                    have h2 := congrArg (· + (vX + vA)) hxa
                    have hvx_s := f2fun_add_self vX; have hva_s := f2fun_add_self vA
                    calc _ = (_ + vX + (_ + vA)) + (vX + vA) := by
                          calc _ = _ + (vX + vX) + (vA + vA) := by rw [hvx_s, hva_s, add_zero, add_zero]
                            _ = _ := by ring
                      _ = f' + (vX + vA) := h2
                      _ = f' + vX + vA := by ring
                  rw [hr3_eq, certQTilde_xor] at h1
                  have h2 : certQTilde c r1 * certQTilde c r4 +
                      certQTilde c r1 * linForm (lX2 + lA2) +
                      certQTilde c r2 * linForm (lX1 + lA1) +
                      certQTilde c r4 * linForm lX1 +
                      linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2 = f' + vX + vA := by
                    rw [← h1, linForm_add, linForm_add]
                    have hq12 := f2fun_add_self (certQTilde c r1 * certQTilde c r2)
                    calc _ = (certQTilde c r1 * certQTilde c r2 + certQTilde c r1 * certQTilde c r2) + _ := by
                          rw [hq12, zero_add]
                      _ = _ := by ring
                  rw [hmul_r14] at h2
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      certQTilde c 1 * linForm (natToVec c.d b1) +
                      certQTilde c r1 * linForm (lX2 + lA2) +
                      certQTilde c r2 * linForm (lX1 + lA1) +
                      certQTilde c r4 * linForm lX1 := by
                    have hterm0 : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) *
                        linForm (if j.val = 0 then natToVec c.d b1 else 0)) =
                        certQTilde c 1 * linForm (natToVec c.d b1) := by
                      rw [Finset.sum_eq_single ⟨0, by omega⟩]
                      · simp
                      · intro j _ hj; have hv : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [hv, linForm_zero]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    rw [← hterm0, certQTilde_lt_qstar_sum c hr1_lt, certQTilde_lt_qstar_sum c hr2_lt,
                        certQTilde_lt_qstar_sum c hr4_lt,
                        Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
                        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [Mtot, linForm_add, mul_add]
                    congr 1
                    · congr 1
                      · congr 1
                        · by_cases h : r1.testBit j.val = true <;> simp [h, linForm_zero, linForm_add, mul_add]
                      · by_cases h : r2.testBit j.val = true <;> simp [h, linForm_zero, linForm_add, mul_add]
                    · by_cases h : r4.testBit j.val = true <;> simp [h, linForm_zero]
                  rw [hsplit]
                  have h3 := congrArg (· + (vc + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2)) h2
                  set Z := vc + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2
                  have hZZ : Z + Z = 0 := f2fun_add_self Z
                  calc certQTilde c 1 * linForm (natToVec c.d b1) + certQTilde c r1 * linForm (lX2 + lA2) +
                        certQTilde c r2 * linForm (lX1 + lA1) + certQTilde c r4 * linForm lX1
                      = (certQTilde c 1 * linForm (natToVec c.d b1) + vc +
                          certQTilde c r1 * linForm (lX2 + lA2) + certQTilde c r2 * linForm (lX1 + lA1) +
                          certQTilde c r4 * linForm lX1 + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2) + Z := by
                          calc _ = _ + (Z + Z) := by rw [hZZ, add_zero]
                            _ = _ := by simp only [Z]; ring
                    _ = (f' + vX + vA) + Z := h3
                    _ = h' + linForm lX1 * linForm lX2 + linForm lA1 * linForm lA2 := by simp only [h', Z]; ring
                have hh'T : h' ∈ certQtrapSpace c := by
                  refine hkill_ker0_two Mtot h' lX1 lX2 lA1 lA2 hh'A hsum_tot ⟨j2, ?_⟩
                  have hj2_ne0 : j2.val ≠ 0 := by omega
                  have hr1_f : r1.testBit j2.val = false :=
                    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show r1 < 2 ^ 2 by omega) (Nat.pow_le_pow_right (by omega) hj2_ge))
                  have hr4_f : r4.testBit j2.val = false :=
                    Nat.testBit_lt_two_pow (lt_of_lt_of_le (show r4 < 2 ^ 2 by omega) (Nat.pow_le_pow_right (by omega) hj2_ge))
                  exact Or.inr (Or.inr (Or.inl (by simp [Mtot, hj2_ne0, hr1_f, hj2_bit, hr4_f])))
                have hf'_eq : f' = h' + vX + vA + vc := by
                  simp only [h']
                  have h1 := f2fun_add_self vX; have h2 := f2fun_add_self vA; have h3 := f2fun_add_self vc
                  calc f' = f' + (vX + vX) + (vA + vA) + (vc + vc) := by rw [h1, h2, h3, add_zero, add_zero, add_zero]
                    _ = _ := by ring
                rw [hf'_eq]
                exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hh'T hvX) hvA) hvc
          · -- BRANCH 3: `0 < x1 < x2 < x1 ^^^ x2 < 2 ^ kDim` AND `2 ^ mDim ≤ x2` (`pairWits`!).
            have hx2_geM : limM ≤ x2 := by rw [hlimM_eq]; omega
            let pairHit (pa1 pa2 px py : Nat) : Bool :=
              c.pairWits.any fun (qa1, qa2, qb1, qb2, _, _, _, _) =>
                qa1 == pa1 && qa2 == pa2 && qb1 == px && qb2 == py
            have hscan := scanTrieX_sound kDim limM limK allOnesK (allOnesK ^^^ ((1 <<< limM) - 1))
              trieA pairHit rfl rfl rfl 0 allQTT
              (fun r hr => by rw [haRowLen r hr]; exact htrieDepth)
              hokP7 x1 x2 (by omega) hx1_pos hx12 (by rw [hlimK_eq]; exact hx2_lt) hx2_geM hx2xor
              (by rw [haLen]; omega)
            simp only [Nat.sub_zero] at hscan
            rw [hsig_eq_allQTT x1 x2 hx1_lt hx2_lt] at hscan
            -- Determine `(pa1, pa2) ∈ trieA.lookup (sig4 x1 x2)` and `γ • Aprod` decomposition!
            have hex_hit : ∃ (pa1 pa2 : Nat),
                pairHit pa1 pa2 x1 x2 = true ∧
                ((pa1 = 0 ∧ ∃ (MA : Fin mDim → (Fin c.d → ZMod 2)) (w1 w2 : Fin c.d → ZMod 2),
                    γ • Aprod = (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) +
                      linForm w1 * linForm w2) ∨
                 (pa1 ≠ 0 ∧ γ = 1 ∧ pa1 = a1 ∧ pa2 = a2)) := by
              by_cases hsig0 : sig4 x1 x2 = zeroBits
              · refine ⟨0, 0, hscan (0, 0) (hsig0 ▸ h00_mem), Or.inl ⟨rfl, ?_⟩⟩
                rcases z2_eq_zero_or_one γ with rfl | rfl
                · exact ⟨fun _ => 0, 0, 0, by simp [linForm_zero]⟩
                · simp only [one_smul, ↓reduceIte] at hsig_match ⊢
                  obtain ⟨MA, _, _, hA_exp⟩ := hA_deg3_of_sig0 (hsig_match.symm.trans hsig0)
                  exact ⟨MA, la1, la2, hA_exp⟩
              · have hγ1 : γ = 1 := by
                  rcases z2_eq_zero_or_one γ with rfl | rfl
                  · have hne01 : (0 : ZMod 2) ≠ 1 := by decide
                    simp only [hne01, ↓reduceIte] at hsig_match
                    exact absurd hsig_match hsig0
                  · rfl
                subst hγ1
                simp only [↓reduceIte] at hsig_match
                have ha_nz : 0 < a1 ∧ a1 < a2 ∧ a2 < a1 ^^^ a2 := by
                  rcases ha_norm with ⟨rfl, _⟩ | h
                  · rw [hsig_zero_left] at hsig_match; exact absurd hsig_match hsig0
                  · exact h
                have hresA := htrieA a1 a2 (by omega) ha_nz.1 (by rw [hlimM_eq]; exact ha1_lt)
                  (by rw [haLen]; exact lt_of_lt_of_le ha1_lt hlimM_le) ha_nz.2.1 (by rw [hlimM_eq]; exact ha2_lt) ha_nz.2.2
                simp only [Nat.sub_zero] at hresA
                rw [hsig_eq_allQTT a1 a2 (lt_of_lt_of_le ha1_lt hlimM_le) (lt_of_lt_of_le ha2_lt hlimM_le),
                    ← hsig_match] at hresA
                have ha_mem : (a1, a2) ∈ trieA.lookup (sig4 x1 x2) := by
                  rcases hresA with ⟨hbad, _⟩ | ⟨_, hmem⟩
                  · exact absurd ((hsig_all_false_iff _ (by simp [sig4])).mp hbad) hsig0
                  · exact hmem
                exact ⟨a1, a2, hscan (a1, a2) ha_mem, Or.inr ⟨by omega, rfl, rfl, rfl⟩⟩
            rcases hex_hit with ⟨pa1, pa2, hhit, hpa_case⟩
            simp only [pairHit, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hhit
            rcases hhit with ⟨⟨qa1, qa2, qb1, qb2, r1p, r2p, qtc, Ms⟩, hpw_mem, ⟨⟨⟨hqa1, hqa2⟩, hqb1⟩, hqb2⟩⟩
            dsimp only at hqa1 hqa2 hqb1 hqb2
            subst qa1; subst qa2; subst qb1; subst qb2
            have hpw_ok := List.all_eq_true.mp hokPairWits _ hpw_mem
            dsimp only at hpw_ok
            simp only [Bool.and_eq_true] at hpw_ok
            rcases hpw_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpa1_lt, hpa2_lt⟩, hr1p_pos⟩, hr1p_lt⟩, hr2p_ge⟩, hr2p_lt⟩, hr12_ne⟩,
              hr1p_in⟩, hr2p_in⟩, hqtc_lt⟩, hMs_len⟩, hMs_lt⟩, ⟨⟨hDeg4, hDeg3⟩, hDeg2⟩⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hpa1_lt hpa2_lt hr1p_pos hr1p_lt hr2p_ge hr2p_lt hr12_ne hr1p_in hr2p_in hqtc_lt hMs_len
            have hMs_lt' : ∀ m ∈ Ms, m < 2 ^ c.d := fun m hm => by
              have := List.all_eq_true.mp hMs_lt m hm; simpa [Nat.shiftLeft_eq] using this
            obtain ⟨a_pair, ha_pair, hpair_eq⟩ : ∃ a_pair ∈ affineSubspace c.d,
                certQTilde c r1p * certQTilde c r2p +
                (if pa1 != 0 then certQTilde c pa1 * certQTilde c pa2 else 0) =
                (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
                  linForm (natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)))) +
                certQTilde c qtc + a_pair := by
              refine ⟨_, poly4_pair_sound c hd hbAlt hokRk2 pa1 pa2 r1p r2p qtc Ms hMs_len hMs_lt'
                hDeg4 hDeg3 hDeg2, ?_⟩
              set R := certQTilde c qtc +
                (∑ j : Fin c.rk2Basis.length, certQTilde c (1 <<< j.val) *
                  linForm (natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt))))
              have hRR : R + R = 0 := f2fun_add_self R
              calc certQTilde c r1p * certQTilde c r2p + (if pa1 != 0 then certQTilde c pa1 * certQTilde c pa2 else 0)
                  = (certQTilde c r1p * certQTilde c r2p + (if pa1 != 0 then certQTilde c pa1 * certQTilde c pa2 else 0)) + (R + R) := by
                      rw [hRR, add_zero]
                _ = _ := by simp only [R]; ring
            have hr1p_in' : r1p = x1 ∨ r1p = x2 ∨ r1p = x1 ^^^ x2 := by
              rcases hr1p_in with (h | h) | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            have hr2p_in' : r2p = x1 ∨ r2p = x2 ∨ r2p = x1 ^^^ x2 := by
              rcases hr2p_in with (h | h) | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            obtain ⟨l1, l2, vX, hvX, hX_ch⟩ := plane_change_mod_qtrap c x1 x2 r1p r2p hr12_ne hr1p_in' hr2p_in' lx1 lx2
            set qpIdx := r2p >>> mDim
            have hqp_pos : 0 < qpIdx := by
              rw [show qpIdx = r2p >>> mDim from rfl, Nat.shiftRight_eq_div_pow]
              have hr2_ge : 1 * 2 ^ mDim ≤ r2p := by simpa [Nat.shiftLeft_eq] using hr2p_ge
              have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos mDim)).mpr hr2_ge
              omega
            have hqp_lt : qpIdx < 2 ^ c.qprimeBasis.length := by
              have hk_eq : kDim = mDim + c.qprimeBasis.length := by simp [kDim, certQtP, certQstarP, certQprimeP, mDim]
              have hr2_lt' : r2p < 2 ^ kDim := by simpa [Nat.shiftLeft_eq] using hr2p_lt
              rw [show qpIdx = r2p >>> mDim from rfl, Nat.shiftRight_eq_div_pow,
                  Nat.div_lt_iff_lt_mul (Nat.two_pow_pos mDim), ← Nat.pow_add, add_comm, ← hk_eq]
              exact hr2_lt'
            have hr1p_lt2 : r1p < 2 ^ mDim := by simpa [Nat.shiftLeft_eq] using hr1p_lt
            set h' := f' + vX + certQTilde c qtc + a_pair
            have hh'A : h' ∈ certAmbientSubspace c :=
              Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hf'A
                (certQtrapSpace_le_ambient c hvX))
                (certQtrapSpace_le_ambient c (certQTilde_mem_qtrap c qtc)))
                (Submodule.mem_sup_left ha_pair)
            have hh'T : h' ∈ certQtrapSpace c := by
              rcases hpa_case with ⟨rfl, MA, w1, w2, hA_eq⟩ | ⟨hpa1_ne, rfl, rfl, rfl⟩
              · -- Subcase 3b: `pa1 = 0`.
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hpair_eq
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                  natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)) +
                  (if r1p.testBit j.val then l2 else 0) +
                  (if r2p.testBit j.val then l1 else 0) + MA j
                have hqp_eq : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1 +
                    (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    h' + linForm l1 * linForm l2 + linForm w1 * linForm w2 := by
                  have h1 : (certQTilde c r1p + linForm l1) * (certQTilde c r2p + linForm l2) + γ • Aprod = f' + vX := by
                    have hxa : Xprod + γ • Aprod = f' := by rw [hmain, add_assoc, f2fun_add_self, add_zero]
                    dsimp only [Xprod] at hxa
                    rw [hX_ch] at hxa
                    have h2 := congrArg (· + vX) hxa
                    have hvx_s := f2fun_add_self vX
                    calc _ = (_ + vX + γ • Aprod) + vX := by
                          calc _ = _ + (vX + vX) := by rw [hvx_s, add_zero]
                            _ = _ := by ring
                      _ = f' + vX := h2
                  rw [hA_eq] at h1
                  have h2 : certQTilde c r1p * certQTilde c r2p +
                      certQTilde c r1p * linForm l2 + certQTilde c r2p * linForm l1 +
                      (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)) +
                      linForm l1 * linForm l2 + linForm w1 * linForm w2 = f' + vX := by
                    rw [← h1]; ring
                  rw [hpair_eq, certQTilde_split c r2p, certQTilde_lt_qstar_sum c hr1p_lt2] at h2
                  let SM := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) *
                    linForm (natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)))
                  let SR1 := (∑ j : Fin mDim, if r1p.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm l2
                  let SR2 := (∑ j : Fin mDim, if r2p.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm l1
                  let SMA := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (MA j)
                  let SQp := quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      SM + SR1 + SR2 + SMA := by
                    dsimp only [SM, SR1, SR2, SMA]
                    rw [Finset.sum_mul, Finset.sum_mul,
                        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [Mtot, linForm_add, mul_add]
                    congr 1
                    congr 1
                    · congr 1
                      by_cases h : r1p.testBit j.val = true <;> simp [h, linForm_zero]
                    · by_cases h : r2p.testBit j.val = true <;> simp [h, linForm_zero]
                  rw [hsplit]
                  have h2' : SM + certQTilde c qtc + a_pair + SR1 + (SR2 + SQp) + SMA +
                      linForm l1 * linForm l2 + linForm w1 * linForm w2 = f' + vX := by
                    dsimp only [SM, SR1, SR2, SMA, SQp]
                    simpa only [qpIdx, add_mul] using h2
                  let Z := certQTilde c qtc + a_pair + linForm l1 * linForm l2 + linForm w1 * linForm w2
                  have hZZ : Z + Z = 0 := f2fun_add_self Z
                  change SQp + (SM + SR1 + SR2 + SMA) = h' + linForm l1 * linForm l2 + linForm w1 * linForm w2
                  calc SQp + (SM + SR1 + SR2 + SMA)
                      = (SQp + (SM + SR1 + SR2 + SMA)) + (Z + Z) := by rw [hZZ, add_zero]
                    _ = (SM + certQTilde c qtc + a_pair + SR1 + (SR2 + SQp) + SMA +
                          linForm l1 * linForm l2 + linForm w1 * linForm w2) + Z := by dsimp only [Z]; ring
                    _ = (f' + vX) + Z := by rw [h2']
                    _ = h' + linForm l1 * linForm l2 + linForm w1 * linForm w2 := by dsimp only [h', Z]; ring
                exact cert_qp_reduce_and_kill c hd_pos hd hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
                  hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hRk4Cov hRk4Wits hQstarTTLe
                  hqp_pos hqp_lt l1 l2 w1 w2 Mtot hh'A hqp_eq
              · -- Subcase 3a: `pa1 ≠ 0`, `γ = 1`, `pa1 = a1`, `pa2 = a2`.
                have hne_b : (pa1 != 0) = true := bne_iff_ne.mpr hpa1_ne
                simp only [hne_b, ↓reduceIte] at hpair_eq
                let Mtot : Fin mDim → (Fin c.d → ZMod 2) := fun j =>
                  natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)) +
                  (if r1p.testBit j.val then l2 else 0) +
                  (if r2p.testBit j.val then l1 else 0) +
                  (if pa1.testBit j.val then la2 else 0) +
                  (if pa2.testBit j.val then la1 else 0)
                have hqp_eq : quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1 +
                    (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                    h' + linForm l1 * linForm l2 + linForm la1 * linForm la2 := by
                  have h1 : (certQTilde c r1p + linForm l1) * (certQTilde c r2p + linForm l2) + Aprod = f' + vX := by
                    have hxa : Xprod + Aprod = f' := by
                      rw [hmain, one_smul, add_assoc, f2fun_add_self, add_zero]
                    dsimp only [Xprod] at hxa
                    rw [hX_ch] at hxa
                    have h2 := congrArg (· + vX) hxa
                    have hvx_s := f2fun_add_self vX
                    calc _ = (_ + vX + Aprod) + vX := by
                          calc _ = _ + (vX + vX) := by rw [hvx_s, add_zero]
                            _ = _ := by ring
                      _ = f' + vX := h2
                  have h2 : (certQTilde c r1p * certQTilde c r2p + certQTilde c pa1 * certQTilde c pa2) +
                      certQTilde c r1p * linForm l2 + certQTilde c r2p * linForm l1 +
                      certQTilde c pa1 * linForm la2 + certQTilde c pa2 * linForm la1 +
                      linForm l1 * linForm l2 + linForm la1 * linForm la2 = f' + vX := by
                    rw [← h1]; simp only [Aprod]; ring
                  rw [hpair_eq, certQTilde_split c r2p, certQTilde_lt_qstar_sum c hr1p_lt2,
                      certQTilde_lt_qstar_sum c ha1_lt, certQTilde_lt_qstar_sum c ha2_lt] at h2
                  let SM := ∑ j : Fin mDim, certQTilde c (1 <<< j.val) *
                    linForm (natToVec c.d (Ms[j.val]'(by rw [hMs_len]; exact j.isLt)))
                  let SR1 := (∑ j : Fin mDim, if r1p.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm l2
                  let SR2 := (∑ j : Fin mDim, if r2p.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm l1
                  let SA1 := (∑ j : Fin mDim, if pa1.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm la2
                  let SA2 := (∑ j : Fin mDim, if pa2.testBit j.val then certQTilde c (1 <<< j.val) else 0) * linForm la1
                  let SQp := quadFunOfAlt (natToAltMat c.d (xorList (certQprimeP c) qpIdx 0)) * linForm l1
                  have hsplit : (∑ j : Fin mDim, certQTilde c (1 <<< j.val) * linForm (Mtot j)) =
                      SM + SR1 + SR2 + SA1 + SA2 := by
                    dsimp only [SM, SR1, SR2, SA1, SA2]
                    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
                        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [Mtot, linForm_add, mul_add]
                    congr 1
                    · congr 1
                      · congr 1
                        · congr 1
                          by_cases h : r1p.testBit j.val = true <;> simp [h, linForm_zero]
                        · by_cases h : r2p.testBit j.val = true <;> simp [h, linForm_zero]
                      · by_cases h : pa1.testBit j.val = true <;> simp [h, linForm_zero]
                    · by_cases h : pa2.testBit j.val = true <;> simp [h, linForm_zero]
                  rw [hsplit]
                  have h2' : SM + certQTilde c qtc + a_pair + SR1 + (SR2 + SQp) + SA1 + SA2 +
                      linForm l1 * linForm l2 + linForm la1 * linForm la2 = f' + vX := by
                    dsimp only [SM, SR1, SR2, SA1, SA2, SQp]
                    simpa only [qpIdx, add_mul] using h2
                  let Z := certQTilde c qtc + a_pair + linForm l1 * linForm l2 + linForm la1 * linForm la2
                  have hZZ : Z + Z = 0 := f2fun_add_self Z
                  change SQp + (SM + SR1 + SR2 + SA1 + SA2) = h' + linForm l1 * linForm l2 + linForm la1 * linForm la2
                  calc SQp + (SM + SR1 + SR2 + SA1 + SA2)
                      = (SQp + (SM + SR1 + SR2 + SA1 + SA2)) + (Z + Z) := by rw [hZZ, add_zero]
                    _ = (SM + certQTilde c qtc + a_pair + SR1 + (SR2 + SQp) + SA1 + SA2 +
                          linForm l1 * linForm l2 + linForm la1 * linForm la2) + Z := by dsimp only [Z]; ring
                    _ = (f' + vX) + Z := by rw [h2']
                    _ = h' + linForm l1 * linForm l2 + linForm la1 * linForm la2 := by dsimp only [h', Z]; ring
                exact cert_qp_reduce_and_kill c hd_pos hd hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
                  hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hRk4Cov hRk4Wits hQstarTTLe
                  hqp_pos hqp_lt l1 l2 la1 la2 Mtot hh'A hqp_eq
            have hf'_eq : f' = h' + vX + certQTilde c qtc + a_pair := by
              simp only [h']
              have h1 := f2fun_add_self vX; have h2 := f2fun_add_self (certQTilde c qtc); have h3 := f2fun_add_self a_pair
              calc f' = f' + (vX + vX) + (certQTilde c qtc + certQTilde c qtc) + (a_pair + a_pair) := by
                    rw [h1, h2, h3, add_zero, add_zero, add_zero]
                _ = _ := by ring
            rw [hf'_eq]
            exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hh'T hvX)
              (certQTilde_mem_qtrap c qtc)) (Submodule.mem_sup_left ha_pair)
      · have hvqf : trieA.validQstar c.hasCommon = false := Bool.eq_false_iff.mpr hvq
        simp [hvqf] at hokP7

private theorem bool_guard_not_false {b c : Bool} (h : (if (!b) = true then false else c) = true) :
    b = true ∧ c = true := by
  cases b
  · simp at h
  · exact ⟨rfl, by simpa using h⟩

private theorem bool_guard_bne_false {a b : Nat} {c : Bool} (h : (if (a != b) = true then false else c) = true) :
    a = b ∧ c = true := by
  by_cases hab : a = b
  · subst hab; exact ⟨rfl, by simpa using h⟩
  · have hne : (a != b) = true := bne_iff_ne.mpr hab
    simp [hne] at h

/-- **Master Pure-Kernel Tier-1 Certificate Soundness Theorem:**
If `checkTier1Cert c = true`, then `certAmbientSubspace c` is 1-slack sealed (`OneSlackSealed`). -/
theorem oneSlackSealed_of_tier1Cert (c : Tier1Cert) (hchk : checkTier1Cert c = true) :
    OneSlackSealed (certAmbientSubspace c) := by
  unfold checkTier1Cert at hchk
  dsimp only at hchk
  obtain ⟨hdims, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hinj_eq, hchk⟩ := bool_guard_bne_false hchk
  obtain ⟨hS2, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hS3, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hm6Valid, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokCase1, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hS5, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hTri, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokKer0, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokAllLps, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hQpLoop, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hQuadsL, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokP7, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hokPairWits, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hRk4Cov, hchk⟩ := bool_guard_bne_false hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims
  rcases hdims with ⟨⟨⟨⟨hd_pos, hd12⟩, hr1_pos⟩, _⟩, hbLen⟩
  have hd16 : c.d ≤ 16 := by omega
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  have hinj := cert_inj c hr1_pos hbLen hinj_eq
  simp only [Bool.and_eq_true, beq_iff_eq] at hS2
  rcases hS2 with ⟨⟨hokRk2, hokCommon⟩, ⟨hm4Valid, hm4Cov⟩⟩
  have hRk2Lt : ∀ m ∈ c.rk2Basis.map (·.1), m < 2 ^ c.r1 := by
    intro m hm
    rw [List.mem_map] at hm
    rcases hm with ⟨⟨cj, aj, bj⟩, hmem, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    have hqlen : (certQstarP c).length = c.rk2Basis.length := by simp [certQstarP]
    have hpair : ((cj, aj, bj), (certQstarP c)[idx]'(by omega)) ∈ c.rk2Basis.zip (certQstarP c) :=
      List.mem_iff_getElem.mpr ⟨idx, by simp [hqlen, hidx], by simp [hget]⟩
    have hok := List.all_eq_true.mp hokRk2 _ hpair
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
    exact hok.1.1.1
  have hRk2Eq : rk2Closure (certAmbientSubspace c) = certQstarSpace c :=
    cert_rk2Closure_eq_qstar c hd16 hbLen hbAlt hokRk2 hm4Valid hm4Cov
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hS3
  rcases hS3 with ⟨⟨⟨⟨⟨hQpLtB, _⟩, _⟩, hQtDualEq⟩, hQtLtAll⟩, _⟩
  have hQpLt : ∀ m ∈ c.qprimeBasis, m < 2 ^ c.r1 := fun m hm => by
    have := List.all_eq_true.mp hQpLtB m hm; simpa [Nat.shiftLeft_eq] using this
  have hQstarLe : certQstarSpace c ≤ certQtrapSpace c := by
    apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj_qt : j.val < (certQtP c).length := by simp [certQtP]; omega
    have hget : (certQtP c)[j.val]'hj_qt = (certQstarP c)[j.val]'j.isLt := by
      simp [certQtP, List.getElem_append_left j.isLt]
    dsimp only; rw [SetLike.mem_coe, ← hget]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j.val, hj_qt⟩, rfl⟩)
  have hQtrapIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true) :=
    fun hm hfA halt => (cert_qtrap_iff c hbLen hbAlt hinj hRk2Lt hQpLt hQtDualEq hm hfA halt).1
  have hQtrapDualIff : ∀ {f : F2Fun c.d} {m : ℕ}, m < 2 ^ c.r1 →
      f ∈ certAmbientSubspace c → altMat f = natToAltMat c.d (xorList c.basisS m 0) →
      (f ∈ certQtrapSpace c ↔ ∀ H ∈ c.qtrapDual, parityNat c.r1 (H &&& m) false = false) :=
    fun hm hfA halt => (cert_qtrap_iff c hbLen hbAlt hinj hRk2Lt hQpLt hQtDualEq hm hfA halt).2.1
  have hQstarTTLe : ∀ m < 2 ^ c.r1, (spanTT (c.rk2Basis.map (·.1))).testBit m = true →
      (spanTT (c.rk2Basis.map (·.1) ++ c.qprimeBasis)).testBit m = true := by
    intro m hm hqs
    rw [spanTT_testBit] at hqs ⊢
    rcases hqs with ⟨idx, hidx, rfl⟩
    have hidx' : idx < 2 ^ (c.rk2Basis.map (·.1) ++ c.qprimeBasis).length :=
      lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by omega) (by simp))
    have hsh0 : idx >>> (c.rk2Basis.map (·.1)).length = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hidx
    refine ⟨idx, hidx', ?_⟩
    rw [xorList_append, hsh0]
    have h0 : xorList c.qprimeBasis 0 0 = 0 := by cases c.qprimeBasis <;> rfl
    rw [h0, Nat.xor_zero]
  simp only [Bool.and_eq_true] at hS5
  rcases hS5 with ⟨hQuadsF, hTF⟩
  have hlenM : (c.rk2Basis.map (·.1)).length = c.rk2Basis.length := by simp
  have hlenK : (c.rk2Basis.map (·.1) ++ c.qprimeBasis).length = (certQtP c).length := by
    simp [certQtP, certQstarP, certQprimeP]
  simp only [hlenM, hlenK] at hokKer0 hQpLoop hokP7 hokPairWits
  -- Ambient properties for `OneSlackSealed`.
  have hAff : affineSubspace c.d ≤ certAmbientSubspace c := le_sup_left
  have hP2 : certAmbientSubspace c ≤ polySubspace c.d 2 := by
    apply sup_le
    · rw [← polySubspace_one_eq_affineSubspace]; exact polySubspace_mono (by omega)
    · apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact quadFunOfAlt_mem_polySubspace _
  -- Properness: `∃ m_out < 2^r1` outside `qtrapTT`, which gives an ambient element not in `certQtrapSpace c`!
  obtain ⟨m_out, hm_outN, hqt_out_f⟩ := exists_testBit_false_of_lt_allOnes hQtLtAll
  have hm_out : m_out < 2 ^ c.r1 := by simpa [Nat.shiftLeft_eq] using hm_outN
  let f_out : F2Fun c.d := quadFunOfAlt (natToAltMat c.d (xorList c.basisS m_out 0))
  have hf_out_A : f_out ∈ certAmbientSubspace c :=
    (cert_mem_ambient_iff c hbLen f_out).mpr ⟨m_out, hm_out, 0, Submodule.zero_mem _, by rw [add_zero]⟩
  have hf_out_notT : f_out ∉ certQtrapSpace c := fun hT => by
    have halt : altMat f_out = natToAltMat c.d (xorList c.basisS m_out 0) :=
      altMat_quadFunOfAlt (isAltMat_xorList hbAlt m_out)
    have htb := (hQtrapIff hm_out hf_out_A halt).mp hT
    rw [hqt_out_f] at htb; contradiction
  have hPropRk2 : ¬ certAmbientSubspace c ≤ rk2Closure (certAmbientSubspace c) := fun hle =>
    hf_out_notT (hQstarLe (hRk2Eq ▸ hle hf_out_A))
  refine ⟨hAff, hP2, hPropRk2, ?_⟩
  intro u hu v hv huv_notA
  by_cases huv_P2 : u * v ∈ polySubspace c.d 2
  · exact cert_case1_sealed c hd_pos hd16 hbLen hbAlt hinj hRk2Lt hRk2Eq hm4Valid hm4Cov hm6Valid
      hokCase1 hu hv huv_notA huv_P2
  · -- Case 2 (`u * v ∉ polySubspace c.d 2`): universal trap `W := certQtrapSpace c ⊔ span {u * v}`!
    refine ⟨certQtrapSpace c ⊔ Submodule.span (ZMod 2) {u * v}, ?_, ?_, ?_⟩
    · apply sup_le
      · rw [hRk2Eq]; exact hQstarLe.trans le_sup_left
      · exact le_sup_right
    · intro X hX Y hY hXY
      rcases Submodule.mem_sup.mp hX with ⟨x₀, hx₀, sx, hsx, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsx with ⟨α, rfl⟩
      rcases Submodule.mem_sup.mp hY with ⟨y₀, hy₀, sy, hsy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hsy with ⟨β, rfl⟩
      rcases Submodule.mem_sup.mp hXY with ⟨f, hfA, sf, hsf, heq_xy⟩
      rcases Submodule.mem_span_singleton.mp hsf with ⟨γ, rfl⟩
      have hfT : f ∈ certQtrapSpace c := by
        rcases z2_eq_zero_or_one α with rfl | rfl <;> rcases z2_eq_zero_or_one β with rfl | rfl
        · simp only [zero_smul, add_zero] at heq_xy
          exact cert_typeL_sealed c hd_pos hd16 hbLen hbAlt hokRk2 hokCommon hRk2Eq hQstarLe
            hQtrapIff hm4Valid hm4Cov hm6Valid hTri hokKer0 hokAllLps hQpLoop hQuadsL hokP7
            hokPairWits hRk4Cov hchk hQstarTTLe (hRk2Eq ▸ hu) (hRk2Eq ▸ hv) huv_P2 hx₀ hy₀ hfA heq_xy.symm
        · simp only [zero_smul, add_zero, one_smul] at heq_xy
          exact cert_typeF_sealed c hbLen hbAlt hRk2Eq hQstarLe hQtrapDualIff hQuadsF hTF
            hy₀ hx₀ hfA huv_P2 (mul_comm x₀ (y₀ + u * v) ▸ heq_xy.symm)
        · simp only [zero_smul, add_zero, one_smul] at heq_xy
          exact cert_typeF_sealed c hbLen hbAlt hRk2Eq hQstarLe hQtrapDualIff hQuadsF hTF
            hx₀ hy₀ hfA huv_P2 heq_xy.symm
        · simp only [one_smul] at heq_xy
          have hshear : (x₀ + u * v) * (x₀ + y₀) = (f + x₀) + (γ + 1) • (u * v) := by
            have h1 : (x₀ + u * v) * (x₀ + y₀) = (x₀ + u * v) * (y₀ + u * v) + (x₀ + u * v) := by
              have hsq := f2fun_mul_self (x₀ + u * v)
              calc (x₀ + u * v) * (x₀ + y₀)
                  = (x₀ + u * v) * (x₀ + u * v) + (x₀ + u * v) * (y₀ + u * v) := by
                      rw [← mul_add]; congr 1
                      have := f2fun_add_self (u * v)
                      calc x₀ + y₀ = x₀ + y₀ + (u * v + u * v) := by rw [this, add_zero]
                        _ = _ := by ring
                _ = (x₀ + u * v) * (y₀ + u * v) + (x₀ + u * v) := by rw [hsq, add_comm]
            rw [h1, ← heq_xy, add_smul, one_smul]; ring
          have hfxT := cert_typeF_sealed c hbLen hbAlt hRk2Eq hQstarLe hQtrapDualIff hQuadsF hTF
            hx₀ (Submodule.add_mem _ hx₀ hy₀)
            (Submodule.add_mem _ hfA (certQtrapSpace_le_ambient c hx₀)) huv_P2 hshear
          have hf_eq : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self, add_zero]
          exact hf_eq ▸ Submodule.add_mem _ hfxT hx₀
      rw [← heq_xy]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hfT)
        (Submodule.mem_sup_right (Submodule.smul_mem _ γ (Submodule.mem_span_singleton_self _)))
    · intro hle
      have hmem := hle hf_out_A
      rcases Submodule.mem_sup.mp hmem with ⟨t, ht, s, hs, heq_out⟩
      rcases Submodule.mem_span_singleton.mp hs with ⟨γ, rfl⟩
      rcases z2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_smul, add_zero] at heq_out
        exact hf_out_notT (heq_out ▸ ht)
      · simp only [one_smul] at heq_out
        have huv_eq : u * v = f_out + t := by
          rw [← heq_out, add_comm t (u * v), add_assoc, f2fun_add_self, add_zero]
        exact huv_notA (huv_eq ▸ Submodule.add_mem _ hf_out_A (certQtrapSpace_le_ambient c ht))

/-! ## Section 4: `finrank`, Hyperplane Embeddings, `G(n_a, n_b)` Symmetries, & `Mul_6` Q-Orb Embeddings -/

/-! ### 4.1 `finrank` & `rk2Closure` Exports from `checkTier1Cert` -/

theorem affineSubspace_finrank_eq (d : ℕ) :
    Module.finrank (ZMod 2) (affineSubspace d) = d + 1 := by
  apply le_antisymm (affineSubspace_finrank_le d)
  let φ : (ZMod 2 × (Fin d → ZMod 2)) →ₗ[ZMod 2] F2Fun d :=
    { toFun := fun p => constFun p.1 + linForm p.2
      map_add' := fun p q => by
        funext x; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, constFun, linForm, add_mul,
          Finset.sum_add_distrib]; ring
      map_smul' := fun r p => by
        funext x; simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply,
          smul_eq_mul, Pi.add_apply, constFun, linForm, mul_add, Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨c, w⟩ h0
    have hc : c = 0 := by
      have := congrFun h0 (fun _ => false)
      simpa [φ, constFun, linForm, boolToZ2] using this
    subst hc
    have hw : w = 0 := by
      funext k
      have hk := congrFun h0 (fun j => decide (j = k))
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, constFun, zero_add, linForm,
        Pi.zero_apply] at hk
      rw [Finset.sum_eq_single k] at hk
      · simpa [boolToZ2] using hk
      · intro j _ hjk; simp [hjk, boolToZ2]
      · intro h; exact absurd (Finset.mem_univ k) h
    subst hw
    rfl
  have hle : LinearMap.range φ ≤ affineSubspace d := by
    rintro _ ⟨⟨c, w⟩, rfl⟩
    exact Submodule.add_mem _ (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w)
  calc d + 1 = 1 + d := by omega
    _ = Module.finrank (ZMod 2) (ZMod 2 × (Fin d → ZMod 2)) := by
        rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi]; simp
    _ = Module.finrank (ZMod 2) (LinearMap.range φ) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank (ZMod 2) (affineSubspace d) := Submodule.finrank_mono hle

theorem rk2Closure_eq_qstar_of_tier1Cert (c : Tier1Cert) (hchk : checkTier1Cert c = true) :
    rk2Closure (certAmbientSubspace c) = certQstarSpace c := by
  unfold checkTier1Cert at hchk
  obtain ⟨hdims, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨_, hchk⟩ := bool_guard_bne_false hchk
  obtain ⟨hS2, _⟩ := bool_guard_not_false hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims hS2
  have hd16 : c.d ≤ 16 := by omega
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  exact cert_rk2Closure_eq_qstar c hd16 hdims.2 hbAlt hS2.1.1 hS2.2.1 hS2.2.2

theorem finrank_certAmbientSubspace_of_tier1Cert (c : Tier1Cert) (hchk : checkTier1Cert c = true) :
    Module.finrank (ZMod 2) (certAmbientSubspace c) = c.d + 1 + c.r1 := by
  unfold checkTier1Cert at hchk
  obtain ⟨hdims, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hinj_eq, _⟩ := bool_guard_bne_false hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdims
  rcases hdims with ⟨⟨⟨⟨_, _⟩, hr1_pos⟩, _⟩, hbLen⟩
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  have hinj := cert_inj c hr1_pos hbLen hinj_eq
  let Q : Submodule (ZMod 2) (F2Fun c.d) :=
    Submodule.span (ZMod 2) (Set.range fun j : Fin c.basisS.length =>
      quadFunOfAlt (natToAltMat c.d c.basisS[j.val]))
  let ψ : (Fin c.r1 → ZMod 2) →ₗ[ZMod 2] F2Fun c.d :=
    { toFun := fun v => ∑ j : Fin c.r1, v j • quadFunOfAlt (natToAltMat c.d (c.basisS[j.val]'(by omega)))
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hψ_eq : ∀ v : Fin c.r1 → ZMod 2,
      ψ v = quadFunOfAlt (natToAltMat c.d (xorList c.basisS (vecToNat v) 0)) := by
    intro v
    have hnat := natToAltMat_xorList c.d c.basisS (vecToNat v)
    rw [hnat]
    have hsum : (∑ j : Fin c.basisS.length,
        (if (vecToNat v).testBit j.val then (1 : ZMod 2) else 0) • natToAltMat c.d c.basisS[j.val]) =
        ∑ j : Fin c.r1, v j • natToAltMat c.d (c.basisS[j.val]'(by omega)) := by
      refine Finset.sum_equiv (finCongr hbLen) (fun _ => by simp) fun j _ => ?_
      have htb := natToVec_vecToNat v
      have hvj : (if (vecToNat v).testBit j.val then (1 : ZMod 2) else 0) = v ⟨j.val, by omega⟩ := by
        simpa [natToVec] using congrFun htb ⟨j.val, by omega⟩
      rw [hvj]; rfl
    rw [hsum]
    have hlin : ∀ (s : Finset (Fin c.r1)) (M : Fin c.r1 → Matrix (Fin c.d) (Fin c.d) (ZMod 2)),
        quadFunOfAlt (∑ j ∈ s, M j) = ∑ j ∈ s, quadFunOfAlt (M j) := by
      intro s M
      induction s using Finset.induction_on with
      | empty => simp [quadFunOfAlt_zero]
      | @insert a s ha ih => rw [Finset.sum_insert ha, quadFunOfAlt_add, ih, Finset.sum_insert ha]
    rw [hlin]
    change ∑ j : Fin c.r1, v j • quadFunOfAlt (natToAltMat c.d (c.basisS[j.val]'(by omega))) = _
    refine Finset.sum_congr rfl fun j _ => (quadFunOfAlt_smul _ _).symm
  have hrange : LinearMap.range ψ = Q := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change ∑ j : Fin c.r1, v j • quadFunOfAlt (natToAltMat c.d (c.basisS[j.val]'(by omega))) ∈ Q
      exact Submodule.sum_mem Q fun (j : Fin c.r1) _ => Submodule.smul_mem Q _
        (Submodule.subset_span (Set.mem_range_self (⟨j.val, by omega⟩ : Fin c.basisS.length)))
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      let e : Fin c.r1 → ZMod 2 := Pi.single (⟨j.val, by omega⟩ : Fin c.r1) (1 : ZMod 2)
      refine ⟨e, ?_⟩
      change ∑ i : Fin c.r1, e i • quadFunOfAlt (natToAltMat c.d (c.basisS[i.val]'(by omega))) = _
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp [e]
      · intro i _ hi; simp [e, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hψ_eq] at hv
    have halt : natToAltMat c.d (xorList c.basisS (vecToNat v) 0) = 0 := by
      rw [← altMat_quadFunOfAlt (isAltMat_xorList hbAlt (vecToNat v)), hv]
      exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
    have hm0 : vecToNat v = 0 := hinj (vecToNat v) (vecToNat_lt v) halt
    have := natToVec_vecToNat v
    rw [hm0, natToVec_zero] at this
    exact this.symm
  have hQ_rk : Module.finrank (ZMod 2) Q = c.r1 := by
    rw [← hrange, LinearMap.finrank_range_of_inj hψ_inj, Module.finrank_pi]; simp
  have hinf : affineSubspace c.d ⊓ Q = ⊥ := by
    apply le_antisymm _ bot_le
    intro f ⟨hfAff, hfQ⟩
    rw [← hrange] at hfQ
    rcases hfQ with ⟨v, rfl⟩
    have hv0 : v = 0 := by
      have halt : altMat (ψ v) = 0 := altMat_eq_zero_of_affine hfAff
      rw [hψ_eq, altMat_quadFunOfAlt (isAltMat_xorList hbAlt (vecToNat v))] at halt
      have hm0 : vecToNat v = 0 := hinj (vecToNat v) (vecToNat_lt v) halt
      have := natToVec_vecToNat v
      rw [hm0, natToVec_zero] at this
      exact this.symm
    simp [hv0]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (affineSubspace c.d) Q
  rw [hinf, finrank_bot, add_zero, affineSubspace_finrank_eq, hQ_rk] at hsum
  exact hsum

/-! ### 4.2 Pullback Ambient Subspace Lemmas, Hyperplane Embeddings, & `checkRestrictedMulMatch` -/

theorem sup_map_pullbackLin_ambientSubspace {d' d r₁ : ℕ}
    {φ : (Fin d' → Bool) → (Fin d → Bool)} (hφ : IsAffineMap φ)
    (F : (Fin d → Bool) → Fin r₁ → Bool) :
    affineSubspace d' ⊔ Submodule.map (pullbackLin φ) (ambientSubspace F) =
      ambientSubspace (fun y => F (φ y)) := by
  apply le_antisymm
  · exact sup_le le_sup_left (pullbackLin_ambientSubspace_le hφ F)
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_sup_right ⟨boolFunToZ2 (fun x => F x j),
      Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩), rfl⟩

theorem isAffineMap_comp {d'' d' d : ℕ}
    {ψ : (Fin d'' → Bool) → (Fin d' → Bool)} {φ : (Fin d' → Bool) → (Fin d → Bool)}
    (hψ : IsAffineMap ψ) (hφ : IsAffineMap φ) :
    IsAffineMap (fun z => φ (ψ z)) := fun i =>
  pullbackLin_mem_affineSubspace hψ (hφ i)

theorem pullbackLin_comp {d'' d' d : ℕ}
    (ψ : (Fin d'' → Bool) → (Fin d' → Bool)) (φ : (Fin d' → Bool) → (Fin d → Bool))
    (f : F2Fun d) :
    pullbackLin (fun z => φ (ψ z)) f = pullbackLin ψ (pullbackLin φ f) := rfl

theorem map_pullbackLin_ambientSubspace_of_leftInv {d' d r₁ : ℕ}
    {φ : (Fin d' → Bool) → (Fin d → Bool)} {π : (Fin d → Bool) → (Fin d' → Bool)}
    (hφ : IsAffineMap φ) (hπ : IsAffineMap π) (hinv : ∀ y, π (φ y) = y)
    (F : (Fin d → Bool) → Fin r₁ → Bool) :
    Submodule.map (pullbackLin φ) (ambientSubspace F) = ambientSubspace (fun y => F (φ y)) := by
  rw [← sup_map_pullbackLin_ambientSubspace hφ F]
  symm
  apply sup_eq_right.mpr
  intro f hf
  refine ⟨pullbackLin π f, Submodule.mem_sup_left (pullbackLin_mem_affineSubspace hπ hf), ?_⟩
  funext y; simp [hinv y]

/-- Lowest set bit index of `h`, scanning `0, 1, ..., d - 1`. -/
def lsbIdxAux (h : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | fuel + 1, i => if h.testBit i then i else lsbIdxAux h fuel (i + 1)

def lsbIdx (d h : ℕ) : ℕ := lsbIdxAux h d 0

private theorem lsbIdxAux_spec (h : ℕ) : ∀ (fuel i : ℕ),
    (∃ k, i ≤ k ∧ k < i + fuel ∧ h.testBit k = true) →
    lsbIdxAux h fuel i < i + fuel ∧ h.testBit (lsbIdxAux h fuel i) = true
  | 0, i, ⟨k, h1, h2, _⟩ => by omega
  | fuel + 1, i, ⟨k, h1, h2, hk⟩ => by
      simp only [lsbIdxAux]
      by_cases hi : h.testBit i = true
      · simp only [hi, ↓reduceIte]; exact ⟨by omega, trivial⟩
      · simp only [hi, Bool.false_eq_true, ↓reduceIte]
        have hne : k ≠ i := fun heq => hi (heq ▸ hk)
        have ih := lsbIdxAux_spec h fuel (i + 1) ⟨k, by omega, by omega, hk⟩
        exact ⟨by omega, ih.2⟩

private theorem exists_testBit_true_of_pos {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) :
    ∃ k < d, h.testBit k = true := by
  by_contra hall
  push Not at hall
  have hz : h = 0 := Nat.eq_of_testBit_eq fun k => by
    by_cases hk : k < d
    · simpa using Bool.eq_false_iff.mpr (hall k hk)
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp
  omega

theorem lsbIdx_lt {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) : lsbIdx d h < d := by
  obtain ⟨k, hk, htb⟩ := exists_testBit_true_of_pos hpos hlt
  have hspec := lsbIdxAux_spec h d 0 ⟨k, Nat.zero_le _, by omega, htb⟩
  simpa [lsbIdx] using hspec.1

theorem lsbIdx_testBit {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) :
    h.testBit (lsbIdx d h) = true := by
  obtain ⟨k, hk, htb⟩ := exists_testBit_true_of_pos hpos hlt
  exact (lsbIdxAux_spec h d 0 ⟨k, Nat.zero_le _, by omega, htb⟩).2

/-- Packed `(d - 1)`-bit linear mask for the pivot coordinate `p = lsbIdx d h` on `{h · x = γ}`. -/
def hypPivotMaskGo (h p : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j + 1, acc =>
      let acc' := if j != p && h.testBit j then
          acc ||| (1 <<< (if j < p then j else j - 1))
        else acc
      hypPivotMaskGo h p j acc'

def hypPivotMask (d h p : ℕ) : ℕ := hypPivotMaskGo h p d 0

private theorem hypPivotMaskGo_lt {d h p : ℕ} (hp : p < d) :
    ∀ (n acc : ℕ), n ≤ d → acc < 2 ^ (d - 1) → hypPivotMaskGo h p n acc < 2 ^ (d - 1)
  | 0, acc, _, hacc => hacc
  | j + 1, acc, hj, hacc => by
      simp only [hypPivotMaskGo]
      apply hypPivotMaskGo_lt hp j _ (by omega)
      by_cases hc : (j != p && h.testBit j) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        have hpos_lt : (if j < p then j else j - 1) < d - 1 := by split_ifs <;> omega
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by omega) hpos_lt)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact hacc

theorem hypPivotMask_lt {d h p : ℕ} (hp : p < d) : hypPivotMask d h p < 2 ^ (d - 1) :=
  hypPivotMaskGo_lt hp d 0 le_rfl (Nat.two_pow_pos _)

private theorem hypPivotMaskGo_testBit (h p k : ℕ) :
    ∀ (n acc : ℕ),
      (hypPivotMaskGo h p n acc).testBit k =
        (acc.testBit k || (decide ((if k < p then k else k + 1) < n) &&
          h.testBit (if k < p then k else k + 1)))
  | 0, acc => by simp [hypPivotMaskGo]
  | j + 1, acc => by
      simp only [hypPivotMaskGo]
      rw [hypPivotMaskGo_testBit h p k j]
      by_cases hjp : j = p
      · subst hjp
        simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hne : (if k < j then k else k + 1) ≠ j := by split_ifs <;> omega
        have hiff : ((if k < j then k else k + 1) < j) ↔ ((if k < j then k else k + 1) < j + 1) := by
          omega
        simp [hiff]
      · have hjb : (j != p) = true := bne_iff_ne.mpr hjp
        simp only [hjb, Bool.true_and]
        by_cases hjeq : (if k < p then k else k + 1) = j
        · have hpos : (if j < p then j else j - 1) = k := by
            by_cases hkp : k < p
            · simp only [hkp, ↓reduceIte] at hjeq; subst hjeq; simp [hkp]
            · simp only [hkp, ↓reduceIte] at hjeq; subst hjeq
              have hnot : ¬ (k + 1 < p) := by omega
              simp [hnot]
          have hlt1 : ¬ ((if k < p then k else k + 1) < j) := by omega
          have hlt2 : (if k < p then k else k + 1) < j + 1 := by omega
          cases htb : h.testBit j
          · simp [htb, hjeq]
          · simp only [htb, ↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow, hpos, decide_true, Bool.or_true, Bool.true_or, hjeq,
              Nat.lt_succ_self, Bool.and_true]
        · have hpos_ne : (if j < p then j else j - 1) ≠ k := by
            intro heq
            apply hjeq
            by_cases hjp2 : j < p
            · simp only [hjp2, ↓reduceIte] at heq; subst heq; simp [hjp2]
            · simp only [hjp2, ↓reduceIte] at heq; subst heq
              have hnot : ¬ (j - 1 < p) := by omega
              simp only [hnot, ↓reduceIte]; omega
          have hiff : ((if k < p then k else k + 1) < j) ↔ ((if k < p then k else k + 1) < j + 1) := by
            omega
          cases htb : h.testBit j
          · simp [hiff]
          · simp only [↓reduceIte, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow, decide_eq_false hpos_ne, Bool.or_false, hiff]

theorem hypPivotMask_testBit {d h p k : ℕ} (hp : p < d) (hk : k < d - 1) :
    (hypPivotMask d h p).testBit k = h.testBit (if k < p then k else k + 1) := by
  unfold hypPivotMask
  rw [hypPivotMaskGo_testBit]
  have hlt : (if k < p then k else k + 1) < d := by split_ifs <;> omega
  simp [hlt]

/-- Linear substitution mask for original variable `v` on the hyperplane `{h · x = γ}`. -/
def hypOrigLin (d h v : ℕ) : ℕ :=
  let p := lsbIdx d h
  if v < p then 1 <<< v
  else if v == p then hypPivotMask d h p
  else 1 <<< (v - 1)

theorem hypOrigLin_lt {d h v : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (hv : v < d) :
    hypOrigLin d h v < 2 ^ (d - 1) := by
  have hp := lsbIdx_lt hpos hlt
  unfold hypOrigLin
  dsimp only
  split_ifs with h1 h2
  · rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  · exact hypPivotMask_lt hp
  · simp only [beq_iff_eq] at h2
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- Affine hyperplane embedding `φ_{h, γ} : (Fin (d - 1) → Bool) → (Fin d → Bool)` onto `{h · x = γ}`. -/
def hypEmbed (d h : ℕ) (γ : Bool) (y : Fin (d - 1) → Bool) (v : Fin d) : Bool :=
  let p := lsbIdx d h
  if v.val < p then
    if hv' : v.val < d - 1 then y ⟨v.val, hv'⟩ else false
  else if v.val = p then
    z2ToBool (boolToZ2 γ + linForm (natToVec (d - 1) (hypPivotMask d h p)) y)
  else
    if hv' : v.val - 1 < d - 1 then y ⟨v.val - 1, hv'⟩ else false

/-- Coordinate projection dropping pivot `p = lsbIdx d h`. -/
def hypProj (d h : ℕ) (x : Fin d → Bool) (k : Fin (d - 1)) : Bool :=
  let p := lsbIdx d h
  if hk : k.val < p then x ⟨k.val, by omega⟩ else x ⟨k.val + 1, by omega⟩

private theorem linForm_natToVec_two_pow {d k : ℕ} (hk : k < d) (y : Fin d → Bool) :
    linForm (natToVec d (1 <<< k)) y = boolToZ2 (y ⟨k, hk⟩) := by
  unfold linForm natToVec
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [Nat.shiftLeft_eq]
  · intro j _ hjk
    have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
    simp [Nat.shiftLeft_eq, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hypEmbed_coord_z2 {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool)
    (y : Fin (d - 1) → Bool) (v : Fin d) :
    boolToZ2 (hypEmbed d h γ y v) =
      (if v.val = lsbIdx d h then boolToZ2 γ else 0) +
        linForm (natToVec (d - 1) (hypOrigLin d h v.val)) y := by
  have hp := lsbIdx_lt hpos hlt
  unfold hypEmbed hypOrigLin
  dsimp only
  by_cases h1 : v.val < lsbIdx d h
  · have hne : v.val ≠ lsbIdx d h := by omega
    have hv' : v.val < d - 1 := by omega
    simp only [h1, hv', ↓reduceDIte, ↓reduceIte, hne, zero_add]
    exact (linForm_natToVec_two_pow hv' y).symm
  · by_cases h2 : v.val = lsbIdx d h
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte, beq_self_eq_true, boolToZ2_z2ToBool]
    · have h2b : (v.val == lsbIdx d h) = false := beq_false_of_ne h2
      have hv' : v.val - 1 < d - 1 := by have := v.isLt; omega
      simp only [h1, hv', ↓reduceDIte, h2, ↓reduceIte, h2b, Bool.false_eq_true, zero_add]
      exact (linForm_natToVec_two_pow hv' y).symm

theorem hypEmbed_isAffineMap {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool) :
    IsAffineMap (hypEmbed d h γ) := by
  intro v
  have heq : (fun y => boolToZ2 (hypEmbed d h γ y v)) =
      constFun (if v.val = lsbIdx d h then boolToZ2 γ else 0) +
        linForm (natToVec (d - 1) (hypOrigLin d h v.val)) := by
    funext y; exact hypEmbed_coord_z2 hpos hlt γ y v
  rw [heq]
  exact Submodule.add_mem _ (constFun_mem_affineSubspace _) (linForm_mem_affineSubspace _)

theorem hypProj_isAffineMap (d h : ℕ) : IsAffineMap (hypProj d h) := by
  intro k
  unfold hypProj
  dsimp only
  split_ifs
  · exact coord_mem_affineSubspace d _
  · exact coord_mem_affineSubspace d _

theorem hypProj_hypEmbed {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool)
    (y : Fin (d - 1) → Bool) :
    hypProj d h (hypEmbed d h γ y) = y := by
  have hp := lsbIdx_lt hpos hlt
  funext k
  unfold hypProj hypEmbed
  dsimp only
  by_cases h1 : k.val < lsbIdx d h
  · have hlt' : k.val < d - 1 := k.isLt
    simp only [h1, hlt', ↓reduceDIte, ↓reduceIte]
  · have hgt1 : ¬ (k.val + 1 < lsbIdx d h) := by omega
    have hne : k.val + 1 ≠ lsbIdx d h := by omega
    have hlt' : k.val + 1 - 1 < d - 1 := by omega
    simp only [h1, hgt1, hne, hlt', ↓reduceDIte, ↓reduceIte]
    apply congrArg y; ext; simp

theorem hypEmbed_linForm {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool)
    (y : Fin (d - 1) → Bool) :
    linForm (natToVec d h) (hypEmbed d h γ y) = boolToZ2 γ := by
  have hp := lsbIdx_lt hpos hlt
  have hptb := lsbIdx_testBit hpos hlt
  let pF : Fin d := ⟨lsbIdx d h, hp⟩
  unfold linForm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pF)]
  have hpTerm : natToVec d h pF * boolToZ2 (hypEmbed d h γ y pF) =
      boolToZ2 γ + linForm (natToVec (d - 1) (hypPivotMask d h (lsbIdx d h))) y := by
    have hnat : natToVec d h pF = 1 := by simp [natToVec, pF, hptb]
    rw [hnat, one_mul, hypEmbed_coord_z2 hpos hlt γ y pF]
    simp [pF, hypOrigLin]
  have hrest : (∑ v ∈ Finset.univ.erase pF, natToVec d h v * boolToZ2 (hypEmbed d h γ y v)) =
      linForm (natToVec (d - 1) (hypPivotMask d h (lsbIdx d h))) y := by
    by_cases hd1 : d ≤ 1
    · have h0 : d - 1 = 0 := by omega
      have hU : Finset.univ.erase pF = ∅ := by
        ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
        ext; have := v.isLt; omega
      rw [hU, Finset.sum_empty]
      unfold linForm
      exact (Finset.sum_eq_zero fun k _ => by have := k.isLt; omega).symm
    · unfold linForm
      refine Finset.sum_nbij'
        (fun v => ⟨if v.val < lsbIdx d h then v.val else v.val - 1, by
          have := v.isLt; split_ifs <;> omega⟩)
        (fun k => ⟨if k.val < lsbIdx d h then k.val else k.val + 1, by
          have := k.isLt; split_ifs <;> omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have := congrArg Fin.val heq
        dsimp only [pF] at this
        split_ifs at this <;> omega
      · intro v hv
        have hne : v.val ≠ lsbIdx d h := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h)
        ext; dsimp only
        split_ifs <;> omega
      · intro k _
        ext; dsimp only
        split_ifs <;> omega
      · intro v hv
        have hne : v.val ≠ lsbIdx d h := fun h => (Finset.mem_erase.mp hv).1 (Fin.ext h)
        have h1 : (if (if v.val < lsbIdx d h then v.val else v.val - 1) < lsbIdx d h
            then (if v.val < lsbIdx d h then v.val else v.val - 1)
            else (if v.val < lsbIdx d h then v.val else v.val - 1) + 1) = v.val := by
          split_ifs <;> omega
        have htb : (hypPivotMask d h (lsbIdx d h)).testBit
            (if v.val < lsbIdx d h then v.val else v.val - 1) = h.testBit v.val := by
          rw [hypPivotMask_testBit hp (by have := v.isLt; split_ifs <;> omega), h1]
        congr 1
        · simp [natToVec, htb]
        · unfold hypEmbed; dsimp only
          by_cases hvlt : v.val < lsbIdx d h
          · have hv' : v.val < d - 1 := by omega
            simp only [hvlt, hv', ↓reduceDIte, ↓reduceIte]
          · have hv' : v.val - 1 < d - 1 := by have := v.isLt; omega
            simp only [hvlt, hne, hv', ↓reduceDIte, ↓reduceIte]
  rw [hpTerm, hrest, add_assoc, z2_add_self, add_zero]

theorem hypEmbed_hypProj {d h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ d) (γ : Bool)
    {x : Fin d → Bool} (hx : linForm (natToVec d h) x = boolToZ2 γ) :
    hypEmbed d h γ (hypProj d h x) = x := by
  have hp := lsbIdx_lt hpos hlt
  have hptb := lsbIdx_testBit hpos hlt
  let pF : Fin d := ⟨lsbIdx d h, hp⟩
  funext v
  unfold hypEmbed
  dsimp only
  by_cases h1 : v.val < lsbIdx d h
  · have hv' : v.val < d - 1 := by omega
    simp only [h1, hv', ↓reduceDIte, ↓reduceIte, hypProj]
  · by_cases h2 : v.val = lsbIdx d h
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      apply boolToZ2_inj
      rw [boolToZ2_z2ToBool]
      have hsum : linForm (natToVec d h) x =
          boolToZ2 (x pF) + linForm (natToVec (d - 1) (hypPivotMask d h (lsbIdx d h))) (hypProj d h x) := by
        unfold linForm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pF)]
        congr 1
        · simp [natToVec, pF, hptb]
        · by_cases hd1 : d ≤ 1
          · have hU : Finset.univ.erase pF = ∅ := by
              ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
              ext; have := u.isLt; omega
            rw [hU, Finset.sum_empty]
            exact (Finset.sum_eq_zero fun k _ => by have := k.isLt; omega).symm
          · refine Finset.sum_nbij'
              (fun u => ⟨if u.val < lsbIdx d h then u.val else u.val - 1, by
                have := u.isLt; split_ifs <;> omega⟩)
              (fun k => ⟨if k.val < lsbIdx d h then k.val else k.val + 1, by
                have := k.isLt; split_ifs <;> omega⟩)
              ?_ ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k _
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro heq; have := congrArg Fin.val heq; dsimp only [pF] at this; split_ifs at this <;> omega
            · intro u hu
              have hne : u.val ≠ lsbIdx d h := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
              ext; dsimp only; split_ifs <;> omega
            · intro k _; ext; dsimp only; split_ifs <;> omega
            · intro u hu
              have hne : u.val ≠ lsbIdx d h := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
              have hidx : (if (if u.val < lsbIdx d h then u.val else u.val - 1) < lsbIdx d h
                  then (if u.val < lsbIdx d h then u.val else u.val - 1)
                  else (if u.val < lsbIdx d h then u.val else u.val - 1) + 1) = u.val := by
                split_ifs <;> omega
              have htb : (hypPivotMask d h (lsbIdx d h)).testBit
                  (if u.val < lsbIdx d h then u.val else u.val - 1) = h.testBit u.val := by
                rw [hypPivotMask_testBit hp (by have := u.isLt; split_ifs <;> omega), hidx]
              congr 1
              · simp [natToVec, htb]
              · unfold hypProj; dsimp only
                apply congrArg boolToZ2
                by_cases hu' : u.val < lsbIdx d h
                · simp only [hu', ↓reduceIte, ↓reduceDIte]
                · have hu2 : ¬ (u.val - 1 < lsbIdx d h) := by omega
                  simp only [hu', hu2, ↓reduceIte, ↓reduceDIte]
                  apply congrArg x; ext; dsimp; omega
      have hvp : v = pF := Fin.ext h2
      rw [hvp, ← hx, hsum, add_assoc, z2_add_self, add_zero]
    · have hv' : v.val - 1 < d - 1 := by have := v.isLt; omega
      have hnot : ¬ (v.val - 1 < lsbIdx d h) := by omega
      simp only [h1, h2, hv', hnot, ↓reduceDIte, ↓reduceIte, hypProj]
      apply congrArg x; ext; dsimp; omega

/-- Packed alternating matrix of the `r`-th output of `polyMulF2Asym na nb` under linear substitution `origLin`. -/
def rawMulAltRowGo (na nb dSub : ℕ) (origLin : ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
      let acc' := if i ≤ r && r - i < nb then
          acc ^^^ wedgePacked dSub (origLin i) (origLin (na + (r - i)))
        else acc
      rawMulAltRowGo na nb dSub origLin r i acc'

def rawRestrictedMulAlts (na nb : ℕ) (h : Option ℕ) : List Nat :=
  let d := na + nb
  let dSub := match h with | none => d | some _ => d - 1
  let origLin : ℕ → ℕ := match h with
    | none => fun v => 1 <<< v
    | some h0 => fun v => hypOrigLin d h0 v
  (List.range (na + nb - 1)).map fun r => rawMulAltRowGo na nb dSub origLin r na 0

private theorem natToAltMat_rawMulAltRowGo (na nb dSub : ℕ) (hd : dSub ≤ 16)
    (origLin : ℕ → ℕ) (hlin_lt : ∀ v < na + nb, origLin v < 2 ^ dSub) (r : ℕ) :
    ∀ (n acc : ℕ), n ≤ na →
      natToAltMat dSub (rawMulAltRowGo na nb dSub origLin r n acc) =
        natToAltMat dSub acc +
          ∑ i : Fin na, if i.val < n then
            ∑ j : Fin nb, if i.val + j.val = r then
              wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
            else 0
          else 0
  | 0, acc, _ => by simp [rawMulAltRowGo]
  | n + 1, acc, hn => by
      simp only [rawMulAltRowGo]
      rw [natToAltMat_rawMulAltRowGo na nb dSub hd origLin hlin_lt r n _ (by omega)]
      have hsplit : (∑ i : Fin na, if i.val < n + 1 then
            ∑ j : Fin nb, if i.val + j.val = r then
              wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
            else 0
          else 0) =
          (∑ j : Fin nb, if n + j.val = r then
              wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
            else 0) +
          (∑ i : Fin na, if i.val < n then
            ∑ j : Fin nb, if i.val + j.val = r then
              wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
            else 0
          else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n, by omega⟩ : Fin na))]
        congr 1
        · simp
        · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨n, by omega⟩ : Fin na))]
          have hz : (if n < n then
              ∑ j : Fin nb, if n + j.val = r then
                wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
              else 0
            else 0) = 0 := by simp
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i.val ≠ n := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hiff : (i.val < n + 1) ↔ (i.val < n) := by omega
          simp [hiff]
      rw [hsplit]
      by_cases hc : n ≤ r ∧ r - n < nb
      · have hcb : (n ≤ r && r - n < nb) = true := by simp [hc]
        simp only [hcb, ↓reduceIte]
        rw [natToAltMat_xor, natToAltMat_wedgePacked hd (hlin_lt n (by omega)) (hlin_lt (na + (r - n)) (by omega))]
        have hjsum : (∑ j : Fin nb, if n + j.val = r then
            wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
          else 0) = wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + (r - n)))) := by
          rw [Finset.sum_eq_single ⟨r - n, hc.2⟩]
          · have : n + (r - n) = r := by omega
            simp [this]
          · intro j _ hjne
            have : n + j.val ≠ r := fun h => hjne (Fin.ext (by dsimp; omega))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hjsum, add_assoc]
      · have hcb : (n ≤ r && r - n < nb) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hcb, Bool.false_eq_true, ↓reduceIte]
        have hjsum : (∑ j : Fin nb, if n + j.val = r then
            wedgeMat (natToVec dSub (origLin n)) (natToVec dSub (origLin (na + j.val)))
          else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have : n + j.val ≠ r := by omega
          simp [this]
        rw [hjsum, zero_add]

private theorem altMat_polyMulF2Asym_affine_comp {na nb dSub : ℕ} (hd : dSub ≤ 16)
    (φ : (Fin dSub → Bool) → (Fin (na + nb) → Bool))
    (cVec : Fin (na + nb) → ZMod 2) (origLin : ℕ → ℕ)
    (hlin_lt : ∀ v < na + nb, origLin v < 2 ^ dSub)
    (hφ_eq : ∀ (y : Fin dSub → Bool) (v : Fin (na + nb)),
      boolToZ2 (φ y v) = cVec v + linForm (natToVec dSub (origLin v.val)) y)
    (r : Fin (na + nb - 1)) :
    altMat (boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r)) =
      natToAltMat dSub (rawMulAltRowGo na nb dSub origLin r.val na 0) := by
  have hfun : boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          (constFun (cVec (Fin.castAdd nb i)) + linForm (natToVec dSub (origLin i.val))) *
          (constFun (cVec (Fin.natAdd na j)) + linForm (natToVec dSub (origLin (na + j.val))))
        else 0 := by
    funext y
    simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · simp only [Pi.mul_apply, Pi.add_apply, constFun]
      rw [hφ_eq y (Fin.castAdd nb i), hφ_eq y (Fin.natAdd na j)]
      rfl
    · rfl
  rw [hfun, altMat_sum]
  have h1 : (∑ i : Fin na, altMat (∑ j : Fin nb,
      if i.val + j.val = r.val then
        (constFun (cVec (Fin.castAdd nb i)) + linForm (natToVec dSub (origLin i.val))) *
        (constFun (cVec (Fin.natAdd na j)) + linForm (natToVec dSub (origLin (na + j.val))))
      else 0)) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          wedgeMat (natToVec dSub (origLin i.val)) (natToVec dSub (origLin (na + j.val)))
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [altMat_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have hexp :
          (constFun (cVec (Fin.castAdd nb i)) + linForm (natToVec dSub (origLin i.val))) *
          (constFun (cVec (Fin.natAdd na j)) + linForm (natToVec dSub (origLin (na + j.val)))) =
          (constFun (cVec (Fin.castAdd nb i) * cVec (Fin.natAdd na j)) +
           cVec (Fin.castAdd nb i) • linForm (natToVec dSub (origLin (na + j.val))) +
           cVec (Fin.natAdd na j) • linForm (natToVec dSub (origLin i.val))) +
          linForm (natToVec dSub (origLin i.val)) * linForm (natToVec dSub (origLin (na + j.val))) := by
        funext y; simp [constFun]; ring
      rw [hexp, altMat_add, altMat_eq_zero_of_affine, zero_add, altMat_linForm_mul_linForm]
      exact Submodule.add_mem _ (Submodule.add_mem _ (constFun_mem_affineSubspace _)
        (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _)))
        (Submodule.smul_mem _ _ (linForm_mem_affineSubspace _))
    · exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
  rw [h1]
  have hraw := natToAltMat_rawMulAltRowGo na nb dSub hd origLin hlin_lt r.val na 0 le_rfl
  simpa [natToAltMat_zero] using hraw.symm

theorem altMat_polyMulF2Asym_none {na nb : ℕ} (hd : na + nb ≤ 16) (r : Fin (na + nb - 1)) :
    altMat (boolFunToZ2 (fun x => polyMulF2Asym na nb x r)) =
      natToAltMat (na + nb) ((rawRestrictedMulAlts na nb none)[r.val]'(by simp [rawRestrictedMulAlts])) := by
  have h := altMat_polyMulF2Asym_affine_comp (na := na) (nb := nb) (dSub := na + nb) hd
    id (fun _ => 0) (fun v => 1 <<< v)
    (fun v hv => by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) hv)
    (fun y v => by simp [linForm_natToVec_two_pow v.isLt]) r
  simpa [rawRestrictedMulAlts] using h

theorem altMat_polyMulF2Asym_hypEmbed {na nb h0 : ℕ} (hd : na + nb - 1 ≤ 16)
    (hpos : 0 < h0) (hlt : h0 < 2 ^ (na + nb)) (γ : Bool) (r : Fin (na + nb - 1)) :
    altMat (boolFunToZ2 (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y) r)) =
      natToAltMat (na + nb - 1) ((rawRestrictedMulAlts na nb (some h0))[r.val]'(by simp [rawRestrictedMulAlts])) := by
  have h := altMat_polyMulF2Asym_affine_comp (na := na) (nb := nb) (dSub := na + nb - 1) hd
    (hypEmbed (na + nb) h0 γ)
    (fun v => if v.val = lsbIdx (na + nb) h0 then boolToZ2 γ else 0)
    (fun v => hypOrigLin (na + nb) h0 v)
    (fun v hv => hypOrigLin_lt hpos hlt hv)
    (fun y v => hypEmbed_coord_z2 hpos hlt γ y v) r
  simpa [rawRestrictedMulAlts] using h

/-- Pure-`Bool` checker verifying that `c.basisS` spans the EXACT same quadratic subspace as
`rawRestrictedMulAlts na nb h` (in both directions via `basisCoords` and `outCoords`). -/
def checkRestrictedMulMatch (na nb : ℕ) (h : Option ℕ) (c : Tier1Cert)
    (basisCoords outCoords : List Nat) : Bool :=
  let dSub := match h with | none => na + nb | some _ => na + nb - 1
  let rawAlts := rawRestrictedMulAlts na nb h
  c.d == dSub &&
  basisCoords.length == c.basisS.length &&
  (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) &&
  outCoords.length == rawAlts.length &&
  (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R)

private theorem certAmbientSubspace_eq_of_altMat_match {d r₁ : ℕ}
    (c : Tier1Cert) (hcD : c.d = d) (F : (Fin d → Bool) → Fin r₁ → Bool)
    (hF_p2 : ∀ r : Fin r₁, boolFunToZ2 (fun y => F y r) ∈ polySubspace d 2)
    (rawAlts : List Nat) (hraw_len : rawAlts.length = r₁)
    (hF_alt : ∀ r : Fin r₁, altMat (boolFunToZ2 (fun y => F y r)) =
      natToAltMat d (rawAlts[r.val]'(by omega)))
    (_hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S))
    (basisCoords outCoords : List Nat)
    (hbc_len : basisCoords.length = c.basisS.length)
    (hbc_ok : (c.basisS.zip basisCoords).all (fun (S, m) => xorList rawAlts m 0 == S) = true)
    (hoc_len : outCoords.length = rawAlts.length)
    (hoc_ok : (rawAlts.zip outCoords).all (fun (R, m) => xorList c.basisS m 0 == R) = true) :
    (hcD ▸ certAmbientSubspace c : Submodule (ZMod 2) (F2Fun d)) = ambientSubspace F := by
  subst hcD
  dsimp only
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    let S := c.basisS[j.val]
    let m := basisCoords[j.val]'(by omega)
    have hpair : (S, m) ∈ c.basisS.zip basisCoords :=
      List.mem_iff_getElem.mpr ⟨j.val, by simp [hbc_len], by simp [S, m]⟩
    have hSeq : xorList rawAlts m 0 = S :=
      beq_iff_eq.mp (List.all_eq_true.mp hbc_ok (S, m) hpair)
    let g : F2Fun c.d := ∑ r : Fin r₁, if m.testBit r.val then boolFunToZ2 (fun y => F y r) else 0
    have hgA : g ∈ ambientSubspace F := Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩)
      · exact Submodule.zero_mem _
    have hgP2 : g ∈ polySubspace c.d 2 := Submodule.sum_mem _ fun r _ => by
      split_ifs
      · exact hF_p2 r
      · exact Submodule.zero_mem _
    have hgAlt : altMat g = natToAltMat c.d S := by
      rw [← hSeq, natToAltMat_xorList]
      dsimp only [g]
      rw [altMat_sum]
      refine Finset.sum_equiv (finCongr hraw_len.symm) (fun _ => by simp) fun r _ => ?_
      change altMat (if m.testBit r.val = true then boolFunToZ2 (fun y => F y r) else 0) =
        (if m.testBit r.val = true then (1 : ZMod 2) else 0) • natToAltMat c.d (rawAlts[r.val]'(by omega))
      by_cases hbit : m.testBit r.val = true
      · simp only [hbit, ↓reduceIte, one_smul]; exact hF_alt r
      · have hbf : m.testBit r.val = false := Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, zero_smul]
        exact altMat_eq_zero_of_affine (Submodule.zero_mem _)
    obtain ⟨aff, haff, hgeq⟩ := eq_quadFunOfAlt_add_affine hgP2
    rw [hgAlt] at hgeq
    have hqeq : quadFunOfAlt (natToAltMat c.d S) = g + aff := by
      rw [hgeq, add_assoc, f2fun_add_self, add_zero]
    change quadFunOfAlt (natToAltMat c.d S) ∈ ambientSubspace F
    rw [hqeq]
    exact Submodule.add_mem _ hgA (Submodule.mem_sup_left haff)
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    let R := rawAlts[r.val]'(by omega)
    let m := outCoords[r.val]'(by omega)
    have hpair : (R, m) ∈ rawAlts.zip outCoords :=
      List.mem_iff_getElem.mpr ⟨r.val, by simp [hoc_len, hraw_len], by simp [R, m]⟩
    have hReq : xorList c.basisS m 0 = R :=
      beq_iff_eq.mp (List.all_eq_true.mp hoc_ok (R, m) hpair)
    obtain ⟨aff, haff, hfeq⟩ := eq_quadFunOfAlt_add_affine (hF_p2 r)
    rw [hF_alt r] at hfeq
    change boolFunToZ2 (fun y => F y r) = quadFunOfAlt (natToAltMat c.d R) + aff at hfeq
    rw [← hReq] at hfeq
    change boolFunToZ2 (fun y => F y r) ∈ certAmbientSubspace c
    rw [hfeq]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (quadFunOfAlt_xorList_mem_span c.basisS m))
      (Submodule.mem_sup_left haff)

private theorem oneSlackSealed_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) {A : Submodule (ZMod 2) (F2Fun d₁)}
    (hS : OneSlackSealed A) : OneSlackSealed (h ▸ A) := by
  subst h; exact hS

private theorem polyMulF2Asym_mem_polySubspace_two {na nb dSub : ℕ}
    {φ : (Fin dSub → Bool) → (Fin (na + nb) → Bool)} (hφ : IsAffineMap φ)
    (r : Fin (na + nb - 1)) :
    boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r) ∈ polySubspace dSub 2 := by
  have heq : boolFunToZ2 (fun y => polyMulF2Asym na nb (φ y) r) =
      ∑ i : Fin na, ∑ j : Fin nb,
        if i.val + j.val = r.val then
          (fun y => boolToZ2 (φ y (Fin.castAdd nb i))) * (fun y => boolToZ2 (φ y (Fin.natAdd na j)))
        else 0 := by
    funext y
    simp only [boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  rw [heq]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  split_ifs
  · have h1 : (fun y => boolToZ2 (φ y (Fin.castAdd nb i))) ∈ polySubspace dSub 1 := by
      rw [polySubspace_one_eq_affineSubspace]; exact hφ _
    have h2 : (fun y => boolToZ2 (φ y (Fin.natAdd na j))) ∈ polySubspace dSub 1 := by
      rw [polySubspace_one_eq_affineSubspace]; exact hφ _
    exact polySubspace_mul_mem h1 h2
  · exact Submodule.zero_mem _

theorem certAmbientSubspace_eq_mul_none {na nb : ℕ} (hd : na + nb ≤ 16)
    (c : Tier1Cert) (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert c = true)
    (hmatch : checkRestrictedMulMatch na nb none c basisCoords outCoords = true) :
    ∃ hD : c.d = na + nb,
      (hD ▸ certAmbientSubspace c : Submodule (ZMod 2) (F2Fun (na + nb))) =
        ambientSubspace (polyMulF2Asym na nb) := by
  unfold checkTier1Cert at hchk
  obtain ⟨_, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, _⟩ := bool_guard_not_false hchk
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  unfold checkRestrictedMulMatch at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  refine ⟨hD, certAmbientSubspace_eq_of_altMat_match c hD (polyMulF2Asym na nb)
    (fun r => polyMulF2Asym_mem_polySubspace_two (fun i => coord_mem_affineSubspace _ i) r)
    (rawRestrictedMulAlts na nb none) (by simp [rawRestrictedMulAlts])
    (fun r => altMat_polyMulF2Asym_none hd r) hbAlt basisCoords outCoords
    hbc_len hbc_ok hoc_len hoc_ok⟩

theorem oneSlackSealed_mul_of_tier1Cert {na nb : ℕ} (hd : na + nb ≤ 16)
    (c : Tier1Cert) (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert c = true)
    (hmatch : checkRestrictedMulMatch na nb none c basisCoords outCoords = true) :
    OneSlackSealed (ambientSubspace (polyMulF2Asym na nb)) := by
  obtain ⟨hD, heq⟩ := certAmbientSubspace_eq_mul_none hd c basisCoords outCoords hchk hmatch
  exact heq ▸ oneSlackSealed_cast hD (oneSlackSealed_of_tier1Cert c hchk)

theorem oneSlackSealed_mul_hypEmbed_of_tier1Cert {na nb h0 : ℕ} (hd : na + nb - 1 ≤ 16)
    (hpos : 0 < h0) (hlt : h0 < 2 ^ (na + nb))
    (c : Tier1Cert) (basisCoords outCoords : List Nat)
    (hchk : checkTier1Cert c = true)
    (hmatch : checkRestrictedMulMatch na nb (some h0) c basisCoords outCoords = true) :
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))) := by
  intro γ
  have hseal := oneSlackSealed_of_tier1Cert c hchk
  unfold checkTier1Cert at hchk
  obtain ⟨_, hchk⟩ := bool_guard_not_false hchk
  obtain ⟨hbAlt_b, _⟩ := bool_guard_not_false hchk
  have hbAlt : ∀ S ∈ c.basisS, IsAltMat (natToAltMat c.d S) := fun S hS =>
    isAltMat_of_isPackedAltMat (List.all_eq_true.mp hbAlt_b S hS)
  unfold checkRestrictedMulMatch at hmatch
  dsimp only at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨hD, hbc_len⟩, hbc_ok⟩, hoc_len⟩, hoc_ok⟩
  have heq := certAmbientSubspace_eq_of_altMat_match c hD
    (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))
    (fun r => polyMulF2Asym_mem_polySubspace_two (hypEmbed_isAffineMap hpos hlt γ) r)
    (rawRestrictedMulAlts na nb (some h0)) (by simp [rawRestrictedMulAlts])
    (fun r => altMat_polyMulF2Asym_hypEmbed hd hpos hlt γ r) hbAlt basisCoords outCoords
    hbc_len hbc_ok hoc_len hoc_ok
  exact heq ▸ oneSlackSealed_cast hD hseal

/-! ### 4.3 Symmetry Group `G(n_a, n_b)` (`P`, `R`, `S`), Orbit Bitmasks, & Hyperplane Invariance -/

inductive SymGen where
  | P
  | R
  | S
  deriving DecidableEq, Repr

/-- Pascal/Lucas linear involution `t ↦ t + 1` on `𝔽₂^{na + nb}`. -/
def mulSymP (na nb : ℕ) (x : Fin (na + nb) → Bool) (k : Fin (na + nb)) : Bool :=
  if _ : k.val < na then
    z2ToBool (∑ i : Fin na, if (i.val &&& k.val) == k.val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
  else
    z2ToBool (∑ i : Fin nb, if (i.val &&& (k.val - na)) == (k.val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0)

/-- Reversal involution `t^d a(1/t), t^d b(1/t)` on `𝔽₂^{na + nb}`. -/
def mulSymR (na nb : ℕ) (x : Fin (na + nb) → Bool) (k : Fin (na + nb)) : Bool :=
  if hk : k.val < na then x ⟨na - 1 - k.val, by omega⟩
  else x ⟨na + (nb - 1 - (k.val - na)), by omega⟩

/-- Operand-swap involution `a ↔ b` (when `na = nb`; identity otherwise). -/
def mulSymS (na nb : ℕ) (x : Fin (na + nb) → Bool) (k : Fin (na + nb)) : Bool :=
  if hna : na = nb then
    if hk : k.val < na then x ⟨k.val + na, by omega⟩
    else x ⟨k.val - na, by omega⟩
  else x k

def paritySubmask (h off i : ℕ) : ℕ → Bool → Bool
  | 0, acc => acc
  | k + 1, acc =>
      paritySubmask h off i k (if (i &&& k) == k && h.testBit (off + k) then !acc else acc)

def symActPBlock (n h off : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
      let acc' := if paritySubmask h off i n false then acc ||| (1 <<< (off + i)) else acc
      symActPBlock n h off i acc'

def symActRBlock (n h off : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc =>
      let acc' := if h.testBit (off + (n - 1 - i)) then acc ||| (1 <<< (off + i)) else acc
      symActRBlock n h off i acc'

/-- Dual action of a generator `g ∈ {P, R, S}` on hyperplane masks `h < 2^{na + nb}`. -/
def symActGen (na nb : ℕ) : SymGen → ℕ → ℕ
  | .P, h => symActPBlock nb h na nb (symActPBlock na h 0 na 0)
  | .R, h => symActRBlock nb h na nb (symActRBlock na h 0 na 0)
  | .S, h => if na == nb then ((h &&& ((1 <<< na) - 1)) <<< na) ||| ((h >>> na) &&& ((1 <<< na) - 1)) else h

/-- Apply a word of symmetry generators sequentially to a hyperplane mask `h`. -/
def symActWord (na nb : ℕ) (w : List SymGen) (h : ℕ) : ℕ :=
  w.foldl (fun acc g => symActGen na nb g acc) h

/-- Pure-`Bool` checker for the Pascal/Lucas involution & Vandermonde identities on `(na, nb)`. -/
def checkPascalValid (na nb : ℕ) : Bool :=
  (List.range na).all (fun k => (List.range na).all fun i =>
    let p := (List.range na).foldl (fun acc m =>
      if (m &&& i) == i && (k &&& m) == m then !acc else acc) false
    p == (k == i)) &&
  (List.range nb).all (fun k => (List.range nb).all fun i =>
    let p := (List.range nb).foldl (fun acc m =>
      if (m &&& i) == i && (k &&& m) == m then !acc else acc) false
    p == (k == i)) &&
  (List.range na).all (fun k => (List.range nb).all fun l => (List.range (na + nb - 1)).all fun r =>
    let p := (List.range na).foldl (fun acc i =>
      if i ≤ r && r - i < nb && (k &&& i) == i && (l &&& (r - i)) == (r - i) then !acc else acc) false
    p == (((k + l) &&& r) == r))

private theorem foldl_xor_bool_z2 (n : ℕ) (f : ℕ → Bool) :
    ∀ (m : ℕ) (init : Bool),
      boolToZ2 ((List.range m).foldl (fun acc k => if f k then !acc else acc) init) =
        boolToZ2 init + ∑ k : Fin m, if f k.val then (1 : ZMod 2) else 0
  | 0, init => by simp
  | m + 1, init => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Fin.sum_univ_castSucc]
      have ih := foldl_xor_bool_z2 n f m init
      have hstep : ∀ (b c : Bool),
          boolToZ2 (if c then !b else b) = boolToZ2 b + (if c then (1 : ZMod 2) else 0) := by
        intro b c; cases b <;> cases c <;> decide
      rw [hstep, ih, add_assoc]
      rfl

private theorem paritySubmask_z2 (h off i : ℕ) :
    ∀ (n : ℕ) (acc : Bool),
      boolToZ2 (paritySubmask h off i n acc) =
        boolToZ2 acc + ∑ k : Fin n, if (i &&& k.val) == k.val && h.testBit (off + k.val) then (1 : ZMod 2) else 0
  | 0, acc => by simp [paritySubmask]
  | n + 1, acc => by
      simp only [paritySubmask]
      rw [paritySubmask_z2 h off i n, Fin.sum_univ_castSucc]
      have hstep : ∀ (b c : Bool),
          boolToZ2 (if c then !b else b) = boolToZ2 b + (if c then (1 : ZMod 2) else 0) := by
        intro b c; cases b <;> cases c <;> decide
      rw [hstep]; simp only [Fin.val_castSucc, Fin.val_last]; ring

private theorem symActPBlock_lt (n h off d : ℕ) (hbound : off + n ≤ d) :
    ∀ (m acc : ℕ), m ≤ n → acc < 2 ^ d → symActPBlock n h off m acc < 2 ^ d
  | 0, acc, _, hacc => hacc
  | m + 1, acc, hm, hacc => by
      simp only [symActPBlock]
      apply symActPBlock_lt n h off d hbound m _ (by omega)
      split_ifs
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by omega) (by omega))
      · exact hacc

private theorem symActPBlock_testBit (n h off k : ℕ) :
    ∀ (m acc : ℕ),
      (symActPBlock n h off m acc).testBit k =
        (acc.testBit k || (decide (off ≤ k ∧ k < off + m) && paritySubmask h off (k - off) n false))
  | 0, acc => by simp [symActPBlock]
  | m + 1, acc => by
      simp only [symActPBlock]
      rw [symActPBlock_testBit n h off k m]
      by_cases hk : k = off + m
      · subst hk
        have hsub : off + m - off = m := by omega
        have hlt : off ≤ off + m ∧ off + m < off + (m + 1) := by omega
        rw [hsub]
        cases hp : paritySubmask h off m n false
        · simp [hlt]
        · simp [hlt, Nat.testBit_or, Nat.shiftLeft_eq]
      · have hiff : (off ≤ k ∧ k < off + m) ↔ (off ≤ k ∧ k < off + (m + 1)) := by omega
        have hne : off + m ≠ k := fun heq => hk heq.symm
        cases hp : paritySubmask h off m n false
        · simp [hiff]
        · simp [hiff, Nat.testBit_or, Nat.shiftLeft_eq, hne]

private theorem symActRBlock_lt (n h off d : ℕ) (hbound : off + n ≤ d) :
    ∀ (m acc : ℕ), m ≤ n → acc < 2 ^ d → symActRBlock n h off m acc < 2 ^ d
  | 0, acc, _, hacc => hacc
  | m + 1, acc, hm, hacc => by
      simp only [symActRBlock]
      apply symActRBlock_lt n h off d hbound m _ (by omega)
      split_ifs
      · rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.or_lt_two_pow hacc (Nat.pow_lt_pow_right (by omega) (by omega))
      · exact hacc

private theorem symActRBlock_testBit (n h off k : ℕ) :
    ∀ (m acc : ℕ),
      (symActRBlock n h off m acc).testBit k =
        (acc.testBit k || (decide (off ≤ k ∧ k < off + m) && h.testBit (off + (n - 1 - (k - off)))))
  | 0, acc => by simp [symActRBlock]
  | m + 1, acc => by
      simp only [symActRBlock]
      rw [symActRBlock_testBit n h off k m]
      by_cases hk : k = off + m
      · subst hk
        have hsub : off + m - off = m := by omega
        have hlt : off ≤ off + m ∧ off + m < off + (m + 1) := by omega
        rw [hsub]
        cases hp : h.testBit (off + (n - 1 - m))
        · simp [hlt]
        · simp [hlt, Nat.testBit_or, Nat.shiftLeft_eq]
      · have hiff : (off ≤ k ∧ k < off + m) ↔ (off ≤ k ∧ k < off + (m + 1)) := by omega
        have hne : off + m ≠ k := fun heq => hk heq.symm
        cases hp : h.testBit (off + (n - 1 - m))
        · simp [hiff]
        · simp [hiff, Nat.testBit_or, Nat.shiftLeft_eq, hne]

theorem symActGen_lt (na nb : ℕ) (g : SymGen) {h : ℕ} (hh : h < 2 ^ (na + nb)) :
    symActGen na nb g h < 2 ^ (na + nb) := by
  cases g with
  | P =>
      exact symActPBlock_lt nb h na (na + nb) le_rfl nb _ le_rfl
        (symActPBlock_lt na h 0 (na + nb) (by omega) na 0 le_rfl (Nat.two_pow_pos _))
  | R =>
      exact symActRBlock_lt nb h na (na + nb) le_rfl nb _ le_rfl
        (symActRBlock_lt na h 0 (na + nb) (by omega) na 0 le_rfl (Nat.two_pow_pos _))
  | S =>
      unfold symActGen
      split_ifs with hna
      · have heq : na = nb := beq_iff_eq.mp hna
        subst heq
        have hlo : (h &&& ((1 <<< na) - 1)) <<< na < 2 ^ (na + na) := by
          have h1 : h &&& ((1 <<< na) - 1) < 2 ^ na := by
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)
          rw [Nat.shiftLeft_eq, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        have hhi : (h >>> na) &&& ((1 <<< na) - 1) < 2 ^ (na + na) := by
          have h1 : (h >>> na) &&& ((1 <<< na) - 1) < 2 ^ na := by
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
        exact Nat.or_lt_two_pow hlo hhi
      · exact hh

private theorem mulSymP_isAffineMap (na nb : ℕ) : IsAffineMap (mulSymP na nb) := by
  intro k
  unfold mulSymP
  split_ifs with hk
  · have heq : (fun x : Fin (na + nb) → Bool =>
        boolToZ2 (z2ToBool (∑ i : Fin na, if (i.val &&& k.val) == k.val then boolToZ2 (x (Fin.castAdd nb i)) else 0))) =
        ∑ i : Fin na, if (i.val &&& k.val) == k.val then (fun x : Fin (na + nb) → Bool => boolToZ2 (x (Fin.castAdd nb i))) else (0 : F2Fun (na + nb)) := by
      funext x; simp only [boolToZ2_z2ToBool, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> rfl
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => by split_ifs; exact coord_mem_affineSubspace _ _; exact Submodule.zero_mem _
  · have heq : (fun x : Fin (na + nb) → Bool =>
        boolToZ2 (z2ToBool (∑ i : Fin nb, if (i.val &&& (k.val - na)) == (k.val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))) =
        ∑ i : Fin nb, if (i.val &&& (k.val - na)) == (k.val - na) then (fun x : Fin (na + nb) → Bool => boolToZ2 (x (Fin.natAdd na i))) else (0 : F2Fun (na + nb)) := by
      funext x; simp only [boolToZ2_z2ToBool, Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> rfl
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => by split_ifs; exact coord_mem_affineSubspace _ _; exact Submodule.zero_mem _

private theorem mulSymR_isAffineMap (na nb : ℕ) : IsAffineMap (mulSymR na nb) := by
  intro k; unfold mulSymR; split_ifs <;> exact coord_mem_affineSubspace _ _

private theorem mulSymS_isAffineMap (na nb : ℕ) : IsAffineMap (mulSymS na nb) := by
  intro k; unfold mulSymS; split_ifs <;> exact coord_mem_affineSubspace _ _

private theorem mulSymP_invol {na nb : ℕ} (hP : checkPascalValid na nb = true)
    (x : Fin (na + nb) → Bool) : mulSymP na nb (mulSymP na nb x) = x := by
  unfold checkPascalValid at hP
  obtain ⟨hPab, _⟩ := Bool.and_eq_true_iff.mp hP
  obtain ⟨hPa, hPb⟩ := Bool.and_eq_true_iff.mp hPab
  funext k
  apply boolToZ2_inj
  unfold mulSymP
  by_cases hk : k.val < na
  · simp only [hk, ↓reduceDIte, boolToZ2_z2ToBool]
    have hinner : (∑ m : Fin na, if (m.val &&& k.val) == k.val then
        boolToZ2 (if h : (Fin.castAdd nb m).val < na then
          z2ToBool (∑ i : Fin na, if (i.val &&& (Fin.castAdd nb m).val) == (Fin.castAdd nb m).val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
        else
          z2ToBool (∑ i : Fin nb, if (i.val &&& ((Fin.castAdd nb m).val - na)) == ((Fin.castAdd nb m).val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))
        else 0) =
        ∑ i : Fin na, (∑ m : Fin na, if (m.val &&& k.val) == k.val && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) *
          boolToZ2 (x (Fin.castAdd nb i)) := by
      have h1 : ∀ m : Fin na,
          (if (m.val &&& k.val) == k.val then
            boolToZ2 (if h : (Fin.castAdd nb m).val < na then
              z2ToBool (∑ i : Fin na, if (i.val &&& (Fin.castAdd nb m).val) == (Fin.castAdd nb m).val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
            else
              z2ToBool (∑ i : Fin nb, if (i.val &&& ((Fin.castAdd nb m).val - na)) == ((Fin.castAdd nb m).val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))
          else 0) =
          ∑ i : Fin na, (if (m.val &&& k.val) == k.val && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) *
            boolToZ2 (x (Fin.castAdd nb i)) := by
        intro m
        simp only [Fin.val_castAdd, m.isLt, ↓reduceDIte, boolToZ2_z2ToBool]
        by_cases hmk : ((m.val &&& k.val) == k.val) = true
        · simp only [hmk, ↓reduceIte, Bool.true_and]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases him : ((i.val &&& m.val) == m.val) = true <;> simp [him]
        · have hmkf : ((m.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hmk
          simp [hmkf]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hinner]
    have hcoeff : ∀ i : Fin na,
        (∑ m : Fin na, if (m.val &&& k.val) == k.val && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) =
          if i.val = k.val then 1 else 0 := by
      intro i
      have hi_mem : i.val ∈ List.range na := List.mem_range.mpr i.isLt
      have hk_mem : k.val ∈ List.range na := List.mem_range.mpr hk
      have hok := List.all_eq_true.mp (List.all_eq_true.mp hPa i.val hi_mem) k.val hk_mem
      have heq := beq_iff_eq.mp hok
      have hfold := foldl_xor_bool_z2 na (fun m => (m &&& k.val) == k.val && (i.val &&& m) == m) na false
      rw [heq, show boolToZ2 false = 0 from rfl, zero_add] at hfold
      rw [← hfold]
      by_cases hik : i.val = k.val <;> simp [hik, boolToZ2]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single ⟨k.val, hk⟩]
    · simp only [↓reduceIte, one_mul]; congr 1
    · intro i _ hi; have hne : i.val ≠ k.val := fun h => hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hk, ↓reduceDIte, boolToZ2_z2ToBool]
    have hk' : k.val - na < nb := by omega
    have hinner : (∑ m : Fin nb, if (m.val &&& (k.val - na)) == (k.val - na) then
        boolToZ2 (if h : (Fin.natAdd na m).val < na then
          z2ToBool (∑ i : Fin na, if (i.val &&& (Fin.natAdd na m).val) == (Fin.natAdd na m).val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
        else
          z2ToBool (∑ i : Fin nb, if (i.val &&& ((Fin.natAdd na m).val - na)) == ((Fin.natAdd na m).val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))
        else 0) =
        ∑ i : Fin nb, (∑ m : Fin nb, if (m.val &&& (k.val - na)) == (k.val - na) && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) *
          boolToZ2 (x (Fin.natAdd na i)) := by
      have h1 : ∀ m : Fin nb,
          (if (m.val &&& (k.val - na)) == (k.val - na) then
            boolToZ2 (if h : (Fin.natAdd na m).val < na then
              z2ToBool (∑ i : Fin na, if (i.val &&& (Fin.natAdd na m).val) == (Fin.natAdd na m).val then boolToZ2 (x (Fin.castAdd nb i)) else 0)
            else
              z2ToBool (∑ i : Fin nb, if (i.val &&& ((Fin.natAdd na m).val - na)) == ((Fin.natAdd na m).val - na) then boolToZ2 (x (Fin.natAdd na i)) else 0))
          else 0) =
          ∑ i : Fin nb, (if (m.val &&& (k.val - na)) == (k.val - na) && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) *
            boolToZ2 (x (Fin.natAdd na i)) := by
        intro m
        have hnot : ¬ ((Fin.natAdd na m).val < na) := by simp
        have hsub : (Fin.natAdd na m).val - na = m.val := by simp
        simp only [hnot, ↓reduceDIte, hsub, boolToZ2_z2ToBool]
        by_cases hmk : ((m.val &&& (k.val - na)) == (k.val - na)) = true
        · simp only [hmk, ↓reduceIte, Bool.true_and]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases him : ((i.val &&& m.val) == m.val) = true <;> simp [him]
        · have hmkf : ((m.val &&& (k.val - na)) == (k.val - na)) = false := Bool.eq_false_iff.mpr hmk
          simp [hmkf]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hinner]
    have hcoeff : ∀ i : Fin nb,
        (∑ m : Fin nb, if (m.val &&& (k.val - na)) == (k.val - na) && (i.val &&& m.val) == m.val then (1 : ZMod 2) else 0) =
          if i.val = k.val - na then 1 else 0 := by
      intro i
      have hi_mem : i.val ∈ List.range nb := List.mem_range.mpr i.isLt
      have hk_mem : k.val - na ∈ List.range nb := List.mem_range.mpr hk'
      have hok := List.all_eq_true.mp (List.all_eq_true.mp hPb i.val hi_mem) (k.val - na) hk_mem
      have heq := beq_iff_eq.mp hok
      have hfold := foldl_xor_bool_z2 nb (fun m => (m &&& (k.val - na)) == (k.val - na) && (i.val &&& m) == m) nb false
      rw [heq, show boolToZ2 false = 0 from rfl, zero_add] at hfold
      rw [← hfold]
      by_cases hik : i.val = k.val - na <;> simp [hik, boolToZ2]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single ⟨k.val - na, hk'⟩]
    · simp only [↓reduceIte, one_mul]
      congr 2; ext; simp; omega
    · intro i _ hi; have hne : i.val ≠ k.val - na := fun h => hi (Fin.ext h); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem mulSymR_invol (na nb : ℕ) (x : Fin (na + nb) → Bool) :
    mulSymR na nb (mulSymR na nb x) = x := by
  funext k
  unfold mulSymR
  by_cases hk : k.val < na
  · have h2 : na - 1 - k.val < na := by omega
    simp only [hk, ↓reduceDIte, h2]
    congr 1; ext; dsimp; omega
  · have h2 : ¬ (na + (nb - 1 - (k.val - na)) < na) := by omega
    simp only [hk, ↓reduceDIte, h2]
    congr 1; ext; dsimp; omega

private theorem mulSymS_invol (na nb : ℕ) (x : Fin (na + nb) → Bool) :
    mulSymS na nb (mulSymS na nb x) = x := by
  funext k
  unfold mulSymS
  by_cases hna : na = nb
  · subst hna
    by_cases hk : k.val < na
    · have h2 : ¬ (k.val + na < na) := by omega
      simp only [↓reduceDIte, hk, h2]
      apply congrArg x; ext; dsimp; omega
    · have h2 : k.val - na < na := by omega
      simp only [↓reduceDIte, hk, h2]
      apply congrArg x; ext; dsimp; omega
  · simp [hna]

private theorem mulSymP_linForm (na nb h : ℕ) (x : Fin (na + nb) → Bool) :
    linForm (natToVec (na + nb) h) (mulSymP na nb x) =
      linForm (natToVec (na + nb) (symActGen na nb .P h)) x := by
  unfold linForm
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  congr 1
  · have h1 : ∀ k : Fin na,
        natToVec (na + nb) h (Fin.castAdd nb k) * boolToZ2 (mulSymP na nb x (Fin.castAdd nb k)) =
        ∑ i : Fin na, (if (i.val &&& k.val) == k.val && h.testBit k.val then (1 : ZMod 2) else 0) *
          boolToZ2 (x (Fin.castAdd nb i)) := by
      intro k
      simp only [mulSymP, Fin.val_castAdd, k.isLt, ↓reduceDIte, boolToZ2_z2ToBool, natToVec,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb : h.testBit k.val = true <;> by_cases hik : ((i.val &&& k.val) == k.val) = true
      · simp [hb, hik]
      · have hikf : ((i.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hik
        simp [hb, hikf]
      · have hbf : h.testBit k.val = false := Bool.eq_false_iff.mpr hb
        simp [hbf, hik]
      · have hbf : h.testBit k.val = false := Bool.eq_false_iff.mpr hb
        have hikf : ((i.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hik
        simp [hbf, hikf]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have htb : (symActGen na nb .P h).testBit i.val = paritySubmask h 0 i.val na false := by
      unfold symActGen
      rw [symActPBlock_testBit, symActPBlock_testBit]
      have hnot : ¬ (na ≤ i.val ∧ i.val < na + nb) := by omega
      have hin : 0 ≤ i.val ∧ i.val < 0 + na := by omega
      simp [hnot, hin]
    have hnat : natToVec (na + nb) (symActGen na nb .P h) (Fin.castAdd nb i) =
        boolToZ2 (paritySubmask h 0 i.val na false) := by
      simp only [natToVec, Fin.val_castAdd, htb]
      cases paritySubmask h 0 i.val na false <;> rfl
    rw [hnat]
    have hp := paritySubmask_z2 h 0 i.val na false
    simpa [Nat.zero_add, show boolToZ2 false = 0 from rfl] using hp.symm
  · have h2 : ∀ k : Fin nb,
        natToVec (na + nb) h (Fin.natAdd na k) * boolToZ2 (mulSymP na nb x (Fin.natAdd na k)) =
        ∑ i : Fin nb, (if (i.val &&& k.val) == k.val && h.testBit (na + k.val) then (1 : ZMod 2) else 0) *
          boolToZ2 (x (Fin.natAdd na i)) := by
      intro k
      have hnot : ¬ (na + k.val < na) := by omega
      have hsub : na + k.val - na = k.val := by omega
      simp only [mulSymP, Fin.val_natAdd, hnot, ↓reduceDIte, hsub, boolToZ2_z2ToBool, natToVec,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb : h.testBit (na + k.val) = true <;> by_cases hik : ((i.val &&& k.val) == k.val) = true
      · simp [hb, hik]
      · have hikf : ((i.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hik
        simp [hb, hikf]
      · have hbf : h.testBit (na + k.val) = false := Bool.eq_false_iff.mpr hb
        simp [hbf, hik]
      · have hbf : h.testBit (na + k.val) = false := Bool.eq_false_iff.mpr hb
        have hikf : ((i.val &&& k.val) == k.val) = false := Bool.eq_false_iff.mpr hik
        simp [hbf, hikf]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have htb : (symActGen na nb .P h).testBit (na + i.val) = paritySubmask h na i.val nb false := by
      unfold symActGen
      rw [symActPBlock_testBit, symActPBlock_testBit]
      have hnot : ¬ (0 ≤ na + i.val ∧ na + i.val < 0 + na) := by omega
      have hin : na ≤ na + i.val ∧ na + i.val < na + nb := by omega
      have hsub : na + i.val - na = i.val := by omega
      simp [hin, hsub]
    have hnat : natToVec (na + nb) (symActGen na nb .P h) (Fin.natAdd na i) =
        boolToZ2 (paritySubmask h na i.val nb false) := by
      simp only [natToVec, Fin.val_natAdd, htb]
      cases paritySubmask h na i.val nb false <;> rfl
    rw [hnat]
    have hp := paritySubmask_z2 h na i.val nb false
    simpa [show boolToZ2 false = 0 from rfl] using hp.symm

private theorem mulSymR_linForm (na nb h : ℕ) (x : Fin (na + nb) → Bool) :
    linForm (natToVec (na + nb) h) (mulSymR na nb x) =
      linForm (natToVec (na + nb) (symActGen na nb .R h)) x := by
  unfold linForm
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_nbij' (fun k => ⟨na - 1 - k.val, by omega⟩) (fun i => ⟨na - 1 - i.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun k _ => Fin.ext (by dsimp; omega)) (fun i _ => Fin.ext (by dsimp; omega)) ?_
    intro k _
    have htb : (symActGen na nb .R h).testBit (na - 1 - k.val) = h.testBit k.val := by
      unfold symActGen
      rw [symActRBlock_testBit, symActRBlock_testBit]
      have hnot : ¬ (na ≤ na - 1 - k.val ∧ na - 1 - k.val < na + nb) := by omega
      have hin : 0 ≤ na - 1 - k.val ∧ na - 1 - k.val < 0 + na := by omega
      have hback : 0 + (na - 1 - (na - 1 - k.val - 0)) = k.val := by omega
      rw [decide_eq_false hnot, decide_eq_true hin, hback]
      simp
    simp only [mulSymR, Fin.val_castAdd, k.isLt, ↓reduceDIte, natToVec, htb]
    rfl
  · refine Finset.sum_nbij' (fun k => ⟨nb - 1 - k.val, by omega⟩) (fun i => ⟨nb - 1 - i.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun k _ => Fin.ext (by dsimp; omega)) (fun i _ => Fin.ext (by dsimp; omega)) ?_
    intro k _
    have hnot0 : ¬ (na + k.val < na) := by omega
    have hsub0 : na + k.val - na = k.val := by omega
    have htb : (symActGen na nb .R h).testBit (na + (nb - 1 - k.val)) = h.testBit (na + k.val) := by
      unfold symActGen
      rw [symActRBlock_testBit, symActRBlock_testBit]
      have hnot : ¬ (0 ≤ na + (nb - 1 - k.val) ∧ na + (nb - 1 - k.val) < 0 + na) := by omega
      have hin : na ≤ na + (nb - 1 - k.val) ∧ na + (nb - 1 - k.val) < na + nb := by omega
      have hback : na + (nb - 1 - (na + (nb - 1 - k.val) - na)) = na + k.val := by omega
      rw [decide_eq_false hnot, decide_eq_true hin, hback]
      simp
    simp only [mulSymR, Fin.val_natAdd, hnot0, ↓reduceDIte, hsub0, natToVec, htb]
    rfl

private theorem mulSymS_linForm (na nb h : ℕ) (x : Fin (na + nb) → Bool) :
    linForm (natToVec (na + nb) h) (mulSymS na nb x) =
      linForm (natToVec (na + nb) (symActGen na nb .S h)) x := by
  by_cases hna : na = nb
  · subst hna
    unfold linForm
    rw [Fin.sum_univ_add, Fin.sum_univ_add, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hnot : ¬ (na + k.val < na) := by omega
      have hsub : na + k.val - na = k.val := by omega
      have htb : (symActGen na na .S h).testBit k.val = h.testBit (na + k.val) := by
        unfold symActGen
        simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_and,
          Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
        have hlt : ¬ (na ≤ k.val) := by omega
        have h1 : ((h &&& (2 ^ na - 1)) * 2 ^ na).testBit k.val = false := by
          rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [hlt]
        rw [h1]
        simp [k.isLt]
      simp only [mulSymS, ↓reduceDIte, Fin.val_natAdd, hnot, hsub, Fin.val_castAdd, natToVec, htb]
      rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      have htb : (symActGen na na .S h).testBit (na + k.val) = h.testBit k.val := by
        unfold symActGen
        simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_and,
          Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
        have hge : na ≤ na + k.val := by omega
        have hsub : na + k.val - na = k.val := by omega
        have hnot2 : ¬ (na + k.val < na) := by omega
        have h1 : ((h &&& (2 ^ na - 1)) * 2 ^ na).testBit (na + k.val) = h.testBit k.val := by
          rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
          simp [hge, hsub, k.isLt]
        rw [h1]
        simp [hnot2]
      simp only [mulSymS, ↓reduceDIte, Fin.val_castAdd, k.isLt, Fin.val_natAdd, natToVec, htb]
      congr 1; apply congrArg boolToZ2; apply congrArg x; ext; dsimp; omega
  · have hnab : (na == nb) = false := beq_false_of_ne hna
    have hfun : mulSymS na nb x = x := by funext k; simp [mulSymS, hna]
    simp [symActGen, hnab, hfun]

private theorem mulSymP_out (na nb : ℕ) (hP : checkPascalValid na nb = true)
    (r : Fin (na + nb - 1)) :
    pullbackLin (mulSymP na nb) (mulOutFun na nb r) =
      ∑ s : Fin (na + nb - 1), if (s.val &&& r.val) == r.val then mulOutFun na nb s else 0 := by
  unfold checkPascalValid at hP
  obtain ⟨_, hVand⟩ := Bool.and_eq_true_iff.mp hP
  funext x
  simp only [pullbackLin_apply, mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool,
    Finset.sum_apply]
  have hL : (∑ i : Fin na, ∑ j : Fin nb,
      if i.val + j.val = r.val then
        boolToZ2 (mulSymP na nb x (Fin.castAdd nb i)) * boolToZ2 (mulSymP na nb x (Fin.natAdd na j))
      else 0) =
      ∑ k : Fin na, ∑ l : Fin nb,
        (∑ i : Fin na,
          if i.val ≤ r.val && r.val - i.val < nb && (k.val &&& i.val) == i.val &&
             (l.val &&& (r.val - i.val)) == (r.val - i.val) then (1 : ZMod 2) else 0) *
        (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
    have hstep : ∀ (i : Fin na) (j : Fin nb),
        (if i.val + j.val = r.val then
          boolToZ2 (mulSymP na nb x (Fin.castAdd nb i)) * boolToZ2 (mulSymP na nb x (Fin.natAdd na j))
        else 0) =
        ∑ k : Fin na, ∑ l : Fin nb,
          (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
            then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
      intro i j
      by_cases hij : i.val + j.val = r.val
      · simp only [hij, ↓reduceIte, true_and]
        have hnotj : ¬ ((Fin.natAdd na j).val < na) := by simp
        have hsubj : (Fin.natAdd na j).val - na = j.val := by simp
        simp only [mulSymP, Fin.val_castAdd, i.isLt, ↓reduceDIte, hnotj, hsubj, boolToZ2_z2ToBool]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hki : ((k.val &&& i.val) == i.val) = true <;>
          by_cases hlj : ((l.val &&& j.val) == j.val) = true <;>
          simp [hki, hlj]
      · simp [hij]
    simp_rw [hstep]
    have hswap1 : (∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin na, ∑ l : Fin nb,
        (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
          then (1 : ZMod 2) else 0) * (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)))) =
        ∑ k : Fin na, ∑ i : Fin na, ∑ j : Fin nb, ∑ l : Fin nb,
        (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
          then (1 : ZMod 2) else 0) * (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
      have h1 : ∀ i : Fin na, (∑ j : Fin nb, ∑ k : Fin na, ∑ l : Fin nb,
          (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
            then (1 : ZMod 2) else 0) * (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)))) =
          ∑ k : Fin na, ∑ j : Fin nb, ∑ l : Fin nb,
          (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
            then (1 : ZMod 2) else 0) * (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) :=
        fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcomm2 : ∀ i : Fin na,
        (∑ j : Fin nb, ∑ l : Fin nb,
          (if i.val + j.val = r.val ∧ ((k.val &&& i.val) == i.val) = true ∧ ((l.val &&& j.val) == j.val) = true
            then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)))) =
        ∑ l : Fin nb,
          (if i.val ≤ r.val && r.val - i.val < nb && (k.val &&& i.val) == i.val &&
              (l.val &&& (r.val - i.val)) == (r.val - i.val) then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hri : i.val ≤ r.val ∧ r.val - i.val < nb
      · rw [Finset.sum_eq_single ⟨r.val - i.val, hri.2⟩]
        · have heq : i.val + (r.val - i.val) = r.val := by omega
          have h1b : (i.val ≤ r.val && r.val - i.val < nb) = true := by simp [hri]
          simp only [heq, true_and, h1b, Bool.true_and]
          by_cases hki : ((k.val &&& i.val) == i.val) = true <;>
            by_cases hli : ((l.val &&& (r.val - i.val)) == (r.val - i.val)) = true
          · simp [hki, hli]
          · have hlif : ((l.val &&& (r.val - i.val)) == (r.val - i.val)) = false := Bool.eq_false_iff.mpr hli
            simp [hki, hlif]
          · have hkif : ((k.val &&& i.val) == i.val) = false := Bool.eq_false_iff.mpr hki
            simp [hkif, hli]
          · have hkif : ((k.val &&& i.val) == i.val) = false := Bool.eq_false_iff.mpr hki
            have hlif : ((l.val &&& (r.val - i.val)) == (r.val - i.val)) = false := Bool.eq_false_iff.mpr hli
            simp [hkif, hlif]
        · intro j _ hjne
          have : i.val + j.val ≠ r.val := fun h => hjne (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have h1b : (i.val ≤ r.val && r.val - i.val < nb) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [h1b, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : i.val + j.val ≠ r.val := by omega
        simp [this]
    simp_rw [hcomm2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  rw [hL]
  have hcoeff : ∀ (k : Fin na) (l : Fin nb),
      (∑ i : Fin na,
        if i.val ≤ r.val && r.val - i.val < nb && (k.val &&& i.val) == i.val &&
           (l.val &&& (r.val - i.val)) == (r.val - i.val) then (1 : ZMod 2) else 0) =
        if ((k.val + l.val) &&& r.val) == r.val then 1 else 0 := by
    intro k l
    have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hVand
      k.val (List.mem_range.mpr k.isLt)) l.val (List.mem_range.mpr l.isLt)) r.val (List.mem_range.mpr r.isLt)
    have heq := beq_iff_eq.mp hok
    have hfold := foldl_xor_bool_z2 na (fun i =>
      i ≤ r.val && r.val - i < nb && (k.val &&& i) == i && (l.val &&& (r.val - i)) == (r.val - i)) na false
    rw [heq, show boolToZ2 false = 0 from rfl, zero_add] at hfold
    rw [← hfold]
    cases (((k.val + l.val) &&& r.val) == r.val) <;> rfl
  simp_rw [hcoeff]
  have hR : (∑ s : Fin (na + nb - 1),
      (if (s.val &&& r.val) == r.val then
        (fun x : Fin (na + nb) → Bool => ∑ k : Fin na, ∑ l : Fin nb,
          if k.val + l.val = s.val then boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)) else 0)
      else (0 : F2Fun (na + nb))) x) =
      ∑ k : Fin na, ∑ l : Fin nb,
        (if ((k.val + l.val) &&& r.val) == r.val then (1 : ZMod 2) else 0) *
          (boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))) := by
    have hstep : ∀ s : Fin (na + nb - 1),
        (if (s.val &&& r.val) == r.val then
          (fun x : Fin (na + nb) → Bool => ∑ k : Fin na, ∑ l : Fin nb,
            if k.val + l.val = s.val then boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l)) else 0)
        else (0 : F2Fun (na + nb))) x =
        ∑ k : Fin na, ∑ l : Fin nb,
          if k.val + l.val = s.val ∧ ((s.val &&& r.val) == r.val) = true then
            boolToZ2 (x (Fin.castAdd nb k)) * boolToZ2 (x (Fin.natAdd na l))
          else 0 := by
      intro s
      by_cases hs : ((s.val &&& r.val) == r.val) = true <;> simp [hs]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hkl : k.val + l.val < na + nb - 1 := by omega
    rw [Finset.sum_eq_single ⟨k.val + l.val, hkl⟩]
    · simp only [true_and]
      by_cases hklr : (((k.val + l.val) &&& r.val) == r.val) = true <;> simp [hklr]
    · intro s _ hsne
      have : k.val + l.val ≠ s.val := fun h => hsne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hR]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : ((s.val &&& r.val) == r.val) = true
  · simp [hs, boolFunToZ2, boolToZ2_z2ToBool]
  · have hsf : ((s.val &&& r.val) == r.val) = false := Bool.eq_false_iff.mpr hs
    simp [hsf]

private theorem mulSymR_out (na nb : ℕ) (r : Fin (na + nb - 1)) :
    pullbackLin (mulSymR na nb) (mulOutFun na nb r) =
      mulOutFun na nb ⟨na + nb - 2 - r.val, by omega⟩ := by
  funext x
  simp only [pullbackLin_apply, mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool]
  refine Finset.sum_nbij' (fun i => ⟨na - 1 - i.val, by omega⟩) (fun i => ⟨na - 1 - i.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Fin.ext (by dsimp; omega)) (fun i _ => Fin.ext (by dsimp; omega)) ?_
  intro i _
  refine Finset.sum_nbij' (fun j => ⟨nb - 1 - j.val, by omega⟩) (fun j => ⟨nb - 1 - j.val, by omega⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun j _ => Fin.ext (by dsimp; omega)) (fun j _ => Fin.ext (by dsimp; omega)) ?_
  intro j _
  have hnot : ¬ ((Fin.natAdd na j).val < na) := by simp
  have hsub : (Fin.natAdd na j).val - na = j.val := by simp
  have hiff : (i.val + j.val = r.val) ↔ ((na - 1 - i.val) + (nb - 1 - j.val) = na + nb - 2 - r.val) := by
    omega
  simp only [mulSymR, Fin.val_castAdd, i.isLt, ↓reduceDIte, hnot, hsub, hiff]
  split_ifs
  · rfl
  · rfl

private theorem mulSymS_out (na nb : ℕ) (r : Fin (na + nb - 1)) :
    pullbackLin (mulSymS na nb) (mulOutFun na nb r) = mulOutFun na nb r := by
  by_cases hna : na = nb
  · subst hna
    funext x
    simp only [pullbackLin_apply, mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hnot : ¬ (na + j.val < na) := by omega
    have hsub : na + j.val - na = j.val := by omega
    simp only [mulSymS, ↓reduceDIte, Fin.val_castAdd, Fin.val_natAdd, i.isLt, hnot, hsub, add_comm j.val i.val]
    split_ifs
    · have h1 : (⟨i.val + na, by omega⟩ : Fin (na + na)) = Fin.natAdd na i := Fin.ext (by dsimp; omega)
      have h2 : (⟨j.val, by omega⟩ : Fin (na + na)) = Fin.castAdd na j := Fin.ext rfl
      rw [h1, h2, mul_comm]
    · rfl
  · funext x
    have hfun : mulSymS na nb x = x := by funext k; simp [mulSymS, hna]
    simp [pullbackLin_apply, hfun]

/-- Symmetry map corresponding to `g ∈ {P, R, S}` on `𝔽₂^{na + nb}`. -/
def mulSymGen (na nb : ℕ) : SymGen → (Fin (na + nb) → Bool) → (Fin (na + nb) → Bool)
  | .P => mulSymP na nb
  | .R => mulSymR na nb
  | .S => mulSymS na nb

theorem mulSymGen_isAffineMap (na nb : ℕ) (g : SymGen) : IsAffineMap (mulSymGen na nb g) := by
  cases g
  · exact mulSymP_isAffineMap na nb
  · exact mulSymR_isAffineMap na nb
  · exact mulSymS_isAffineMap na nb

theorem mulSymGen_invol {na nb : ℕ} (hP : checkPascalValid na nb = true) (g : SymGen)
    (x : Fin (na + nb) → Bool) : mulSymGen na nb g (mulSymGen na nb g x) = x := by
  cases g
  · exact mulSymP_invol hP x
  · exact mulSymR_invol na nb x
  · exact mulSymS_invol na nb x

theorem mulSymGen_linForm (na nb : ℕ) (g : SymGen) (h : ℕ) (x : Fin (na + nb) → Bool) :
    linForm (natToVec (na + nb) h) (mulSymGen na nb g x) =
      linForm (natToVec (na + nb) (symActGen na nb g h)) x := by
  cases g
  · exact mulSymP_linForm na nb h x
  · exact mulSymR_linForm na nb h x
  · exact mulSymS_linForm na nb h x

theorem mulSymGen_ambientSubspace {na nb : ℕ} (hP : checkPascalValid na nb = true) (g : SymGen) :
    Submodule.map (pullbackLin (mulSymGen na nb g)) (ambientSubspace (polyMulF2Asym na nb)) =
      ambientSubspace (polyMulF2Asym na nb) := by
  have hle : Submodule.map (pullbackLin (mulSymGen na nb g)) (ambientSubspace (polyMulF2Asym na nb)) ≤
      ambientSubspace (polyMulF2Asym na nb) := by
    rw [Submodule.map_le_iff_le_comap]
    apply sup_le
    · intro f hf; exact Submodule.mem_sup_left (pullbackLin_mem_affineSubspace (mulSymGen_isAffineMap na nb g) hf)
    · apply Submodule.span_le.mpr
      rintro _ ⟨r, rfl⟩
      change pullbackLin (mulSymGen na nb g) (mulOutFun na nb r) ∈ ambientSubspace (polyMulF2Asym na nb)
      cases g with
      | P =>
          dsimp only [mulSymGen]
          rw [mulSymP_out na nb hP r]
          exact Submodule.sum_mem _ fun s _ => by
            split_ifs
            · exact Submodule.mem_sup_right (Submodule.subset_span ⟨s, rfl⟩)
            · exact Submodule.zero_mem _
      | R =>
          dsimp only [mulSymGen]
          rw [mulSymR_out na nb r]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨na + nb - 2 - r.val, by omega⟩, rfl⟩)
      | S =>
          dsimp only [mulSymGen]
          rw [mulSymS_out na nb r]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨r, rfl⟩)
  apply le_antisymm hle
  intro f hf
  refine ⟨pullbackLin (mulSymGen na nb g) f, hle ⟨f, hf, rfl⟩, ?_⟩
  funext x; simp [mulSymGen_invol hP g x]

theorem symActGen_pos {na nb : ℕ} (hP : checkPascalValid na nb = true) (g : SymGen)
    {h : ℕ} (hpos : 0 < h) (hlt : h < 2 ^ (na + nb)) :
    0 < symActGen na nb g h := by
  by_contra hz
  have h0 : symActGen na nb g h = 0 := by omega
  have hlin0 : ∀ x, linForm (natToVec (na + nb) h) x = 0 := by
    intro x
    have := mulSymGen_linForm na nb g h (mulSymGen na nb g x)
    rw [mulSymGen_invol hP g x, h0, natToVec_zero, linForm_zero] at this
    exact this
  have hv0 : natToVec (na + nb) h = 0 := by
    funext k
    have hk := hlin0 (fun j => decide (j = k))
    unfold linForm at hk
    rw [Finset.sum_eq_single k] at hk
    · simpa [boolToZ2] using hk
    · intro j _ hj; simp [hj, boolToZ2]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have := natToVec_inj hlt (Nat.two_pow_pos _) (by rw [hv0, natToVec_zero])
  omega

theorem symActGen_invol {na nb : ℕ} (hP : checkPascalValid na nb = true) (g : SymGen)
    {h : ℕ} (hlt : h < 2 ^ (na + nb)) :
    symActGen na nb g (symActGen na nb g h) = h := by
  apply natToVec_inj (symActGen_lt na nb g (symActGen_lt na nb g hlt)) hlt
  funext k
  have h1 := mulSymGen_linForm na nb g (symActGen na nb g h) (fun j => decide (j = k))
  rw [← mulSymGen_linForm na nb g h, mulSymGen_invol hP g] at h1
  unfold linForm at h1
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at h1
  · simpa [boolToZ2] using h1.symm
  · intro j _ hj; simp [hj, boolToZ2]
  · intro hm; exact absurd (Finset.mem_univ k) hm
  · intro j _ hj; simp [hj, boolToZ2]
  · intro hm; exact absurd (Finset.mem_univ k) hm

theorem oneSlackSealed_mul_hypEmbed_of_symGen {na nb : ℕ} (hP : checkPascalValid na nb = true)
    (g : SymGen) {h0 : ℕ} (hpos : 0 < h0) (hlt : h0 < 2 ^ (na + nb))
    (hSeal : ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y)))) :
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) (symActGen na nb g h0) γ y))) := by
  intro γ
  set h1 := symActGen na nb g h0
  have h1_pos : 0 < h1 := symActGen_pos hP g hpos hlt
  have h1_lt : h1 < 2 ^ (na + nb) := symActGen_lt na nb g hlt
  have h0_eq : symActGen na nb g h1 = h0 := symActGen_invol hP g hlt
  let ψFun : (Fin (na + nb - 1) → Bool) → (Fin (na + nb - 1) → Bool) :=
    fun y => hypProj (na + nb) h0 (mulSymGen na nb g (hypEmbed (na + nb) h1 γ y))
  let ψInv : (Fin (na + nb - 1) → Bool) → (Fin (na + nb - 1) → Bool) :=
    fun y => hypProj (na + nb) h1 (mulSymGen na nb g (hypEmbed (na + nb) h0 γ y))
  have hcomm1 : ∀ y, hypEmbed (na + nb) h0 γ (ψFun y) = mulSymGen na nb g (hypEmbed (na + nb) h1 γ y) := by
    intro y
    apply hypEmbed_hypProj hpos hlt γ
    rw [mulSymGen_linForm na nb g h0]
    exact hypEmbed_linForm h1_pos h1_lt γ y
  have hcomm2 : ∀ y, hypEmbed (na + nb) h1 γ (ψInv y) = mulSymGen na nb g (hypEmbed (na + nb) h0 γ y) := by
    intro y
    apply hypEmbed_hypProj h1_pos h1_lt γ
    rw [mulSymGen_linForm na nb g h1, h0_eq]
    exact hypEmbed_linForm hpos hlt γ y
  let e : (Fin (na + nb - 1) → Bool) ≃ (Fin (na + nb - 1) → Bool) :=
    { toFun := ψFun
      invFun := ψInv
      left_inv := fun y => by
        dsimp only [ψInv]
        rw [hcomm1 y, mulSymGen_invol hP g, hypProj_hypEmbed h1_pos h1_lt γ]
      right_inv := fun y => by
        dsimp only [ψFun]
        rw [hcomm2 y, mulSymGen_invol hP g, hypProj_hypEmbed hpos hlt γ] }
  have he : IsAffineMap e :=
    show IsAffineMap (fun y => hypProj (na + nb) h0 (mulSymGen na nb g (hypEmbed (na + nb) h1 γ y))) from
      isAffineMap_comp (isAffineMap_comp (hypEmbed_isAffineMap h1_pos h1_lt γ) (mulSymGen_isAffineMap na nb g))
        (hypProj_isAffineMap (na + nb) h0)
  have he_inv : IsAffineMap e.symm :=
    show IsAffineMap (fun y => hypProj (na + nb) h1 (mulSymGen na nb g (hypEmbed (na + nb) h0 γ y))) from
      isAffineMap_comp (isAffineMap_comp (hypEmbed_isAffineMap hpos hlt γ) (mulSymGen_isAffineMap na nb g))
        (hypProj_isAffineMap (na + nb) h1)
  have hA_eq : ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h1 γ y)) =
      Submodule.map (pullbackLin e) (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))) := by
    rw [map_pullbackLin_ambientSubspace_of_leftInv he he_inv e.left_inv]
    have hfun : (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ (e y))) =
        (fun y => polyMulF2Asym na nb (mulSymGen na nb g (hypEmbed (na + nb) h1 γ y))) := by
      funext y; rw [show e y = ψFun y from rfl, hcomm1 y]
    rw [hfun]
    have h1eq := sup_map_pullbackLin_ambientSubspace (hypEmbed_isAffineMap h1_pos h1_lt γ)
      (fun x => polyMulF2Asym na nb (mulSymGen na nb g x))
    have h2eq := map_pullbackLin_ambientSubspace_of_leftInv (mulSymGen_isAffineMap na nb g)
      (mulSymGen_isAffineMap na nb g) (mulSymGen_invol hP g) (polyMulF2Asym na nb)
    rw [← h1eq, ← h2eq, mulSymGen_ambientSubspace hP g,
        sup_map_pullbackLin_ambientSubspace (hypEmbed_isAffineMap h1_pos h1_lt γ) (polyMulF2Asym na nb)]
  exact oneSlackSealed_of_affineEquiv e he he_inv hA_eq (hSeal γ)

theorem oneSlackSealed_mul_hypEmbed_of_symWord {na nb : ℕ} (hP : checkPascalValid na nb = true)
    (w : List SymGen) :
    ∀ {h0 : ℕ}, 0 < h0 → h0 < 2 ^ (na + nb) →
    (∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y)))) →
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) (symActWord na nb w h0) γ y))) := by
  induction w with
  | nil => intro h0 _ _ hSeal; exact hSeal
  | cons g ws ih =>
      intro h0 hpos hlt hSeal
      exact ih (symActGen_pos hP g hpos hlt) (symActGen_lt na nb g hlt)
        (oneSlackSealed_mul_hypEmbed_of_symGen hP g hpos hlt hSeal)

def setBitMask (xs : List Nat) (acc : Nat) : Nat :=
  xs.foldl (fun a x => a ||| (1 <<< x)) acc

theorem setBitMask_testBit (xs : List Nat) :
    ∀ (acc n : Nat), (setBitMask xs acc).testBit n = true ↔ acc.testBit n = true ∨ n ∈ xs := by
  induction xs with
  | nil => intro acc n; simp [setBitMask]
  | cons x xs ih =>
      intro acc n
      simp only [setBitMask, List.foldl_cons] at ih ⊢
      rw [ih, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
          decide_eq_true_eq, List.mem_cons]
      tauto

def symWords (na nb : ℕ) : List (List SymGen) :=
  if na == nb then
    [[], [.P], [.R], [.S], [.P, .R], [.P, .S], [.R, .P], [.R, .S],
     [.P, .R, .P], [.P, .R, .S], [.R, .P, .S], [.P, .R, .P, .S]]
  else
    [[], [.P], [.R], [.P, .R], [.R, .P], [.P, .R, .P]]

def orbitMask (na nb : ℕ) (reps : List Nat) : Nat :=
  setBitMask (reps.flatMap fun h0 => (symWords na nb).map fun w => symActWord na nb w h0) 0

theorem oneSlackSealed_mul_hypEmbed_of_orbitMask {na nb : ℕ} (hP : checkPascalValid na nb = true)
    (reps : List Nat)
    (hReps : ∀ h0 ∈ reps, 0 < h0 ∧ h0 < 2 ^ (na + nb) ∧
      ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h0 γ y))))
    {h : ℕ} (hmem : (orbitMask na nb reps).testBit h = true) :
    ∀ γ : Bool, OneSlackSealed (ambientSubspace (fun y => polyMulF2Asym na nb (hypEmbed (na + nb) h γ y))) := by
  unfold orbitMask at hmem
  rw [setBitMask_testBit] at hmem
  rcases hmem with hz | hflat
  · simp at hz
  · rw [List.mem_flatMap] at hflat
    rcases hflat with ⟨h0, hh0, hmap⟩
    rw [List.mem_map] at hmap
    rcases hmap with ⟨w, _, rfl⟩
    obtain ⟨hpos, hlt, hSeal⟩ := hReps h0 hh0
    exact oneSlackSealed_mul_hypEmbed_of_symWord hP w hpos hlt hSeal

theorem checkPascalValid_6_6 : checkPascalValid 6 6 = true := by decide +kernel
theorem checkPascalValid_5_6 : checkPascalValid 5 6 = true := by decide +kernel
theorem checkPascalValid_5_5 : checkPascalValid 5 5 = true := by decide +kernel
theorem checkPascalValid_4_5 : checkPascalValid 4 5 = true := by decide +kernel

/-! ### 4.4 `Mul_6` Rank-2 Basis `{q₀, q_∞, q₁}`, Full `S_3` Action, & Q-Orb 1&2 / Q-Orb 3 Embeddings -/

/-- The three rank-2 quadratic forms of `Mul_6`: `q₀ = a₀ b₀`, `q_∞ = a₅ b₅`, `q₁ = (∑ a_i)(∑ b_j)`. -/
def mul6Q0 : F2Fun 12 := linForm (natToVec 12 1) * linForm (natToVec 12 64)
def mul6QInf : F2Fun 12 := linForm (natToVec 12 32) * linForm (natToVec 12 2048)
def mul6Q1 : F2Fun 12 := linForm (natToVec 12 63) * linForm (natToVec 12 4032)

theorem mul6Q0_apply (x : Fin 12 → Bool) :
    mul6Q0 x = boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨6, by omega⟩) := by
  show linForm (natToVec 12 (1 <<< 0)) x * linForm (natToVec 12 (1 <<< 6)) x = _
  rw [linForm_natToVec_two_pow (by omega), linForm_natToVec_two_pow (by omega)]

theorem mul6QInf_apply (x : Fin 12 → Bool) :
    mul6QInf x = boolToZ2 (x ⟨5, by omega⟩) * boolToZ2 (x ⟨11, by omega⟩) := by
  show linForm (natToVec 12 (1 <<< 5)) x * linForm (natToVec 12 (1 <<< 11)) x = _
  rw [linForm_natToVec_two_pow (by omega), linForm_natToVec_two_pow (by omega)]

theorem mul6Q1_apply (x : Fin 12 → Bool) :
    mul6Q1 x = (∑ i : Fin 6, boolToZ2 (x (Fin.castAdd 6 i))) *
      (∑ j : Fin 6, boolToZ2 (x (Fin.natAdd 6 j))) := by
  simp only [mul6Q1, Pi.mul_apply, linForm]
  rw [Fin.sum_univ_add (a := 6) (b := 6), Fin.sum_univ_add (a := 6) (b := 6)]
  have ha1 : (∑ i : Fin 6, natToVec 12 63 (Fin.castAdd 6 i) * boolToZ2 (x (Fin.castAdd 6 i))) =
      ∑ i : Fin 6, boolToZ2 (x (Fin.castAdd 6 i)) :=
    Finset.sum_congr rfl fun i _ => by
      have h : (63 : ℕ).testBit i.val = true := by
        have hi := i.isLt; interval_cases i.val <;> decide
      simp [natToVec, h]
  have ha2 : (∑ j : Fin 6, natToVec 12 63 (Fin.natAdd 6 j) * boolToZ2 (x (Fin.natAdd 6 j))) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have h : (63 : ℕ).testBit (Fin.natAdd 6 j).val = false := by
        have hj := j.isLt; simp only [Fin.val_natAdd]; interval_cases j.val <;> decide
      simp only [natToVec, h, Bool.false_eq_true, ↓reduceIte, zero_mul]
  have hb1 : (∑ i : Fin 6, natToVec 12 4032 (Fin.castAdd 6 i) * boolToZ2 (x (Fin.castAdd 6 i))) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have h : (4032 : ℕ).testBit i.val = false := by
        have hi := i.isLt; interval_cases i.val <;> decide
      simp [natToVec, h]
  have hb2 : (∑ j : Fin 6, natToVec 12 4032 (Fin.natAdd 6 j) * boolToZ2 (x (Fin.natAdd 6 j))) =
      ∑ j : Fin 6, boolToZ2 (x (Fin.natAdd 6 j)) :=
    Finset.sum_congr rfl fun j _ => by
      have h : (4032 : ℕ).testBit (Fin.natAdd 6 j).val = true := by
        have hj := j.isLt; simp only [Fin.val_natAdd]; interval_cases j.val <;> decide
      simp only [natToVec, h, ↓reduceIte, one_mul]
  rw [ha1, ha2, hb1, hb2, add_zero, zero_add]

theorem pullbackLin_mulSymP_mul6Q0 : pullbackLin (mulSymP 6 6) mul6Q0 = mul6Q1 := by
  unfold mul6Q0 mul6Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 1)) = linForm (natToVec 12 63) := by
    funext x; exact (mulSymP_linForm 6 6 1 x).trans (by
      have : symActGen 6 6 .P 1 = 63 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 64)) = linForm (natToVec 12 4032) := by
    funext x; exact (mulSymP_linForm 6 6 64 x).trans (by
      have : symActGen 6 6 .P 64 = 4032 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymP_mul6Q1 : pullbackLin (mulSymP 6 6) mul6Q1 = mul6Q0 := by
  rw [← pullbackLin_mulSymP_mul6Q0]
  funext x; simp [mulSymP_invol checkPascalValid_6_6 x]

theorem pullbackLin_mulSymP_mul6QInf : pullbackLin (mulSymP 6 6) mul6QInf = mul6QInf := by
  unfold mul6QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 32)) = linForm (natToVec 12 32) := by
    funext x; exact (mulSymP_linForm 6 6 32 x).trans (by
      have : symActGen 6 6 .P 32 = 32 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymP 6 6) (linForm (natToVec 12 2048)) = linForm (natToVec 12 2048) := by
    funext x; exact (mulSymP_linForm 6 6 2048 x).trans (by
      have : symActGen 6 6 .P 2048 = 2048 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul6Q0 : pullbackLin (mulSymR 6 6) mul6Q0 = mul6QInf := by
  unfold mul6Q0 mul6QInf
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 6 6) (linForm (natToVec 12 1)) = linForm (natToVec 12 32) := by
    funext x; exact (mulSymR_linForm 6 6 1 x).trans (by
      have : symActGen 6 6 .R 1 = 32 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 6 6) (linForm (natToVec 12 64)) = linForm (natToVec 12 2048) := by
    funext x; exact (mulSymR_linForm 6 6 64 x).trans (by
      have : symActGen 6 6 .R 64 = 2048 := by decide
      rw [this])
  rw [h1, h2]

theorem pullbackLin_mulSymR_mul6QInf : pullbackLin (mulSymR 6 6) mul6QInf = mul6Q0 := by
  rw [← pullbackLin_mulSymR_mul6Q0]
  funext x; simp [mulSymR_invol 6 6 x]

theorem pullbackLin_mulSymR_mul6Q1 : pullbackLin (mulSymR 6 6) mul6Q1 = mul6Q1 := by
  unfold mul6Q1
  rw [pullbackLin_mul]
  have h1 : pullbackLin (mulSymR 6 6) (linForm (natToVec 12 63)) = linForm (natToVec 12 63) := by
    funext x; exact (mulSymR_linForm 6 6 63 x).trans (by
      have : symActGen 6 6 .R 63 = 63 := by decide
      rw [this])
  have h2 : pullbackLin (mulSymR 6 6) (linForm (natToVec 12 4032)) = linForm (natToVec 12 4032) := by
    funext x; exact (mulSymR_linForm 6 6 4032 x).trans (by
      have : symActGen 6 6 .R 4032 = 4032 := by decide
      rw [this])
  rw [h1, h2]

/-- `a₀ = c₀` affine embedding `(Fin 11 → Bool) → (Fin 12 → Bool)` reducing `Mul_6` to `Mul_{5,6}`. -/
def embedMul6A0 (c0 : Bool) (y : Fin 11 → Bool) (v : Fin 12) : Bool :=
  if hv : v.val = 0 then c0 else y ⟨v.val - 1, by omega⟩

/-- `b₀ = c₀` affine embedding `(Fin 11 → Bool) → (Fin 12 → Bool)` reducing `Mul_6` to `Mul_{5,6}`. -/
def embedMul6B0 (c0 : Bool) (y : Fin 11 → Bool) : Fin 12 → Bool :=
  mulSymS 6 6 (embedMul6A0 c0 y)

/-- `a₀ = c₀, b₅ = c₅` affine embedding `(Fin 10 → Bool) → (Fin 12 → Bool)` reducing `Mul_6` to `Mul_5`. -/
def embedMul6K1 (c0 c5 : Bool) (y : Fin 10 → Bool) (v : Fin 12) : Bool :=
  if hv0 : v.val = 0 then c0
  else if hv11 : v.val = 11 then c5
  else y ⟨v.val - 1, by omega⟩

/-- `b₀ = c₀, a₅ = c₅` affine embedding `(Fin 10 → Bool) → (Fin 12 → Bool)` reducing `Mul_6` to `Mul_5`. -/
def embedMul6K2 (c0 c5 : Bool) (y : Fin 10 → Bool) : Fin 12 → Bool :=
  mulSymS 6 6 (embedMul6K1 c0 c5 (mulSymS 5 5 y))

def projMul6A0 (l : ℕ) (c0 : Bool) : ℕ :=
  ((l >>> 1) &&& 2047) ^^^ (if c0 then 1 <<< 5 else 0)

def projMul6B0 (l : ℕ) (c0 : Bool) : ℕ :=
  ((l >>> 7) &&& 31) ||| ((((l &&& 63) ^^^ (if c0 then 1 else 0)) <<< 5))

def projMul6K1 (l : ℕ) (c0 c5 : Bool) : ℕ :=
  ((l >>> 1) &&& 1023) ^^^ (if c0 then 1 <<< 5 else 0) ^^^ (if c5 then 1 <<< 4 else 0)

def projMul6K2 (l : ℕ) (c0 c5 : Bool) : ℕ :=
  ((l &&& 31) ^^^ (if c0 then 1 else 0)) ||| ((((l >>> 7) &&& 31) ^^^ (if c5 then 16 else 0)) <<< 5)

theorem embedMul6A0_isAffineMap (c0 : Bool) : IsAffineMap (embedMul6A0 c0) := by
  intro v; unfold embedMul6A0
  split_ifs
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem embedMul6B0_isAffineMap (c0 : Bool) : IsAffineMap (embedMul6B0 c0) :=
  show IsAffineMap (fun y => mulSymS 6 6 (embedMul6A0 c0 y)) from
    isAffineMap_comp (embedMul6A0_isAffineMap c0) (mulSymS_isAffineMap 6 6)

theorem embedMul6K1_isAffineMap (c0 c5 : Bool) : IsAffineMap (embedMul6K1 c0 c5) := by
  intro v; unfold embedMul6K1
  split_ifs
  · exact constFun_mem_affineSubspace _
  · exact constFun_mem_affineSubspace _
  · exact coord_mem_affineSubspace _ _

theorem embedMul6K2_isAffineMap (c0 c5 : Bool) : IsAffineMap (embedMul6K2 c0 c5) :=
  show IsAffineMap (fun y => mulSymS 6 6 (embedMul6K1 c0 c5 (mulSymS 5 5 y))) from
    isAffineMap_comp (isAffineMap_comp (mulSymS_isAffineMap 5 5) (embedMul6K1_isAffineMap c0 c5))
      (mulSymS_isAffineMap 6 6)

theorem ambientSubspace_embedMul6A0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2 6 (embedMul6A0 c0 y)) =
      ambientSubspace (polyMulF2Asym 5 6) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨0, by omega⟩) ∈ affineSubspace 11 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 11 → Bool => boolToZ2 (y ⟨5, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
        · simp [embedMul6A0]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 11 _)
  have houtS : ∀ r : Fin 10,
      boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r) ∈ affineSubspace 11 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r) +
        ∑ j : Fin 6, if j.val = r.val + 1 then
          boolToZ2 c0 • (fun y => boolToZ2 (embedMul6A0 c0 y (Fin.natAdd 6 j)))
        else 0 := by
      funext y
      simp only [boolFunToZ2, polyMulF2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.add_apply,
        Finset.sum_apply]
      rw [Fin.sum_univ_succ, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hiff : ((i.succ.val + j.val) = r.val + 1) ↔ (i.val + j.val = r.val) := by simp; omega
        simp only [hiff]
        split_ifs
        · have hi1 : (Fin.castAdd 6 i.succ).val ≠ 0 := by simp
          have hj1 : (Fin.natAdd 6 j).val ≠ 0 := by simp
          simp only [embedMul6A0, hi1, hj1, ↓reduceDIte]
          congr 2; apply congrArg y; ext; simp; omega
        · rfl
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, zero_add]
        split_ifs
        · simp [embedMul6A0]
        · rfl
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (embedMul6A0_isAffineMap c0 _)
    · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this]; exact Submodule.mem_sup_left hout0
    · let r' : Fin 10 := ⟨r.val - 1, by omega⟩
      have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
      have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r'.val + 1, by omega⟩) =
          (boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r'.val + 1, by omega⟩) +
           boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r')) +
          boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r') := by
        rw [add_assoc, f2fun_add_self, add_zero]
      dsimp only; rw [hr, heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
        (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r') =
        (boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 5 6 y r')) +
        boolFunToZ2 (fun y => polyMulF2 6 (embedMul6A0 c0 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2 6 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtS r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem ambientSubspace_embedMul6B0 (c0 : Bool) :
    ambientSubspace (fun y => polyMulF2 6 (embedMul6B0 c0 y)) =
      ambientSubspace (polyMulF2Asym 5 6) := by
  have heq : (fun y => polyMulF2 6 (embedMul6B0 c0 y)) = (fun y => polyMulF2 6 (embedMul6A0 c0 y)) := by
    funext y r
    apply boolToZ2_inj
    exact congrFun (mulSymS_out 6 6 r) (embedMul6A0 c0 y)
  rw [heq]
  exact ambientSubspace_embedMul6A0 c0

theorem ambientSubspace_embedMul6K1 (c0 c5 : Bool) :
    ambientSubspace (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y)) =
      ambientSubspace (polyMulF2Asym 5 5) := by
  have hout0 : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨0, by omega⟩) ∈ affineSubspace 10 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨0, by omega⟩) =
        boolToZ2 c0 • (fun y : Fin 10 → Bool => boolToZ2 (y ⟨5, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 6)]
        · simp [embedMul6K1]
        · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 10 _)
  have hout10 : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨10, by omega⟩) ∈ affineSubspace 10 := by
    have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨10, by omega⟩) =
        boolToZ2 c5 • (fun y : Fin 10 → Bool => boolToZ2 (y ⟨4, by omega⟩)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, boolToZ2_z2ToBool, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 6)]
      · rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 6)]
        · simp [embedMul6K1, mul_comm]
        · intro j _ hj; have : 5 + j.val ≠ 10 := fun h => hj (Fin.ext (by dsimp; omega)); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        have hi5 : i.val ≠ 5 := fun h => hi (Fin.ext h)
        have hne : i.val + j.val ≠ (⟨10, by omega⟩ : Fin 11).val := by dsimp; omega
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]; exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 10 _)
  have houtMid : ∀ r : Fin 9,
      boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r.val + 1, by omega⟩) +
        boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r) ∈ affineSubspace 10 := by
    intro r
    have hdiff : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r.val + 1, by omega⟩) =
        boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r) +
        ((∑ j : Fin 6, if j.val = r.val + 1 then
            boolToZ2 c0 • (fun y => boolToZ2 (embedMul6K1 c0 c5 y (Fin.natAdd 6 j)))
          else 0) +
         (∑ i : Fin 5, if i.val + 5 = r.val then
            boolToZ2 c5 • (fun y => boolToZ2 (y (Fin.castAdd 5 i)))
          else 0)) := by
      funext y
      simp only [boolFunToZ2, polyMulF2, polyMulF2Asym, boolToZ2_z2ToBool, Pi.add_apply,
        Finset.sum_apply]
      rw [Fin.sum_univ_succ]
      have h0 : (∑ j : Fin 6, if (0 : Fin 6).val + j.val = r.val + 1 then
            boolToZ2 (embedMul6K1 c0 c5 y (Fin.castAdd 6 0)) *
              boolToZ2 (embedMul6K1 c0 c5 y (Fin.natAdd 6 j))
          else 0) =
          ∑ j : Fin 6, (if j.val = r.val + 1 then
            boolToZ2 c0 • (fun y => boolToZ2 (embedMul6K1 c0 c5 y (Fin.natAdd 6 j)))
          else 0) y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_zero, zero_add]
        split_ifs
        · simp [embedMul6K1]
        · rfl
      have hsucc : (∑ i : Fin 5, ∑ j : Fin 6,
          if i.succ.val + j.val = r.val + 1 then
            boolToZ2 (embedMul6K1 c0 c5 y (Fin.castAdd 6 i.succ)) *
              boolToZ2 (embedMul6K1 c0 c5 y (Fin.natAdd 6 j))
          else 0) =
          (∑ i : Fin 5, ∑ j : Fin 5,
            if i.val + j.val = r.val then
              boolToZ2 (y (Fin.castAdd 5 i)) * boolToZ2 (y (Fin.natAdd 5 j))
            else 0) +
          ∑ i : Fin 5, (if i.val + 5 = r.val then
            boolToZ2 c5 • (fun y => boolToZ2 (y (Fin.castAdd 5 i)))
          else 0) y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hiff : (i.succ.val + (Fin.castSucc j).val = r.val + 1) ↔ (i.val + j.val = r.val) := by simp; omega
          simp only [hiff]
          split_ifs
          · have hi1 : (Fin.castAdd 6 i.succ).val ≠ 0 := by simp
            have hi2 : (Fin.castAdd 6 i.succ).val ≠ 11 := by simp; omega
            have hj1 : (Fin.natAdd 6 (Fin.castSucc j)).val ≠ 0 := by simp
            have hj2 : (Fin.natAdd 6 (Fin.castSucc j)).val ≠ 11 := by simp; omega
            simp only [embedMul6K1, hi1, hi2, hj1, hj2, ↓reduceDIte]
            congr 2; apply congrArg y; ext; simp
          · rfl
        · have hiff : (i.succ.val + (Fin.last 5).val = r.val + 1) ↔ (i.val + 5 = r.val) := by
            simp only [Fin.val_succ, Fin.val_last]; omega
          simp only [hiff]
          split_ifs
          · have hi1 : (Fin.castAdd 6 i.succ).val ≠ 0 := by simp
            have hi2 : (Fin.castAdd 6 i.succ).val ≠ 11 := by simp; omega
            have hj2 : (Fin.natAdd 6 (Fin.last 5)).val = 11 := by simp
            simp only [embedMul6K1, hi1, hi2, hj2, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
            rw [mul_comm]
            apply congrArg (boolToZ2 c5 * ·)
            apply congrArg boolToZ2
            apply congrArg y
            ext; simp
          · rfl
      rw [h0, hsucc]; ring
    rw [hdiff, add_comm (boolFunToZ2 _), add_assoc, f2fun_add_self, add_zero]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
    · split_ifs
      · exact Submodule.smul_mem _ _ (embedMul6K1_isAffineMap c0 c5 _)
      · exact Submodule.zero_mem _
    · split_ifs
      · exact Submodule.smul_mem _ _ (coord_mem_affineSubspace 10 _)
      · exact Submodule.zero_mem _
  apply le_antisymm
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    by_cases hr0 : r.val = 0
    · have : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [this]; exact Submodule.mem_sup_left hout0
    · by_cases hr10 : r.val = 10
      · have : r = ⟨10, by omega⟩ := Fin.ext hr10
        rw [this]; exact Submodule.mem_sup_left hout10
      · let r' : Fin 9 := ⟨r.val - 1, by omega⟩
        have hr : r = ⟨r'.val + 1, by omega⟩ := Fin.ext (by dsimp [r']; omega)
        have heq : boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) =
            (boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) +
             boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r')) +
            boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r') := by
          rw [add_assoc, f2fun_add_self, add_zero]
        dsimp only; rw [hr, heq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (houtMid r'))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨r', rfl⟩))
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨r', rfl⟩
    have heq : boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r') =
        (boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) +
         boolFunToZ2 (fun y => polyMulF2Asym 5 5 y r')) +
        boolFunToZ2 (fun y => polyMulF2 6 (embedMul6K1 c0 c5 y) ⟨r'.val + 1, by omega⟩) := by
      rw [add_comm (boolFunToZ2 (fun y => polyMulF2 6 _ _)), add_assoc, f2fun_add_self, add_zero]
    dsimp only; rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (houtMid r'))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨r'.val + 1, by omega⟩, rfl⟩))

theorem ambientSubspace_embedMul6K2 (c0 c5 : Bool) :
    ambientSubspace (fun y => polyMulF2 6 (embedMul6K2 c0 c5 y)) =
      ambientSubspace (polyMulF2Asym 5 5) := by
  have h1 : (fun y => polyMulF2 6 (embedMul6K2 c0 c5 y)) =
      (fun y => (fun z => polyMulF2 6 (embedMul6K1 c0 c5 z)) (mulSymS 5 5 y)) := by
    funext y r
    apply boolToZ2_inj
    exact congrFun (mulSymS_out 6 6 r) (embedMul6K1 c0 c5 (mulSymS 5 5 y))
  rw [h1,
      ← map_pullbackLin_ambientSubspace_of_leftInv (mulSymS_isAffineMap 5 5)
        (mulSymS_isAffineMap 5 5) (mulSymS_invol 5 5) (fun z => polyMulF2 6 (embedMul6K1 c0 c5 z)),
      ambientSubspace_embedMul6K1 c0 c5]
  exact mulSymGen_ambientSubspace checkPascalValid_5_5 .S

theorem projMul6A0_lt (l : ℕ) (c0 : Bool) : projMul6A0 l c0 < 2 ^ 11 := by
  unfold projMul6A0
  have h1 : (l >>> 1) &&& 2047 < 2 ^ 11 := by
    have : 2047 = 2 ^ 11 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : (if c0 then 1 <<< 5 else 0) < 2 ^ 11 := by cases c0 <;> decide
  exact Nat.xor_lt_two_pow h1 h2

theorem projMul6B0_lt (l : ℕ) (c0 : Bool) : projMul6B0 l c0 < 2 ^ 11 := by
  unfold projMul6B0
  have h1 : (l >>> 7) &&& 31 < 2 ^ 11 := by
    have : 31 = 2 ^ 5 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    exact lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have h2 : ((l &&& 63) ^^^ (if c0 then 1 else 0)) <<< 5 < 2 ^ 11 := by
    have ha : l &&& 63 < 2 ^ 6 := by
      have : 63 = 2 ^ 6 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : (if c0 then 1 else 0) < 2 ^ 6 := by cases c0 <;> decide
    have hx := Nat.xor_lt_two_pow ha hb
    rw [Nat.shiftLeft_eq]
    omega
  exact Nat.or_lt_two_pow h1 h2

theorem projMul6K1_lt (l : ℕ) (c0 c5 : Bool) : projMul6K1 l c0 c5 < 2 ^ 10 := by
  unfold projMul6K1
  have h1 : (l >>> 1) &&& 1023 < 2 ^ 10 := by
    have : 1023 = 2 ^ 10 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have h2 : (if c0 then 1 <<< 5 else 0) < 2 ^ 10 := by cases c0 <;> decide
  have h3 : (if c5 then 1 <<< 4 else 0) < 2 ^ 10 := by cases c5 <;> decide
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h1 h2) h3

theorem projMul6K2_lt (l : ℕ) (c0 c5 : Bool) : projMul6K2 l c0 c5 < 2 ^ 10 := by
  unfold projMul6K2
  have h1 : (l &&& 31) ^^^ (if c0 then 1 else 0) < 2 ^ 10 := by
    have ha : l &&& 31 < 2 ^ 5 := by
      have : 31 = 2 ^ 5 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : (if c0 then 1 else 0) < 2 ^ 5 := by cases c0 <;> decide
    exact lt_trans (Nat.xor_lt_two_pow ha hb) (by decide)
  have h2 : (((l >>> 7) &&& 31) ^^^ (if c5 then 16 else 0)) <<< 5 < 2 ^ 10 := by
    have ha : (l >>> 7) &&& 31 < 2 ^ 5 := by
      have : 31 = 2 ^ 5 - 1 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hb : (if c5 then 16 else 0) < 2 ^ 5 := by cases c5 <;> decide
    have hx := Nat.xor_lt_two_pow ha hb
    rw [Nat.shiftLeft_eq]
    omega
  exact Nat.or_lt_two_pow h1 h2

theorem pullbackLin_embedMul6A0_q0 (l : ℕ) (c : ZMod 2) (c0 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul6A0 c0) (mul6Q0 + linForm (natToVec 12 l) + constFun c) =
        constFun c' + linForm (natToVec 11 (projMul6A0 l c0)) := by
  refine ⟨c + natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, mul6Q0_apply, constFun, linForm]
  rw [Fin.sum_univ_succ]
  have hq : boolToZ2 (embedMul6A0 c0 y ⟨0, by omega⟩) * boolToZ2 (embedMul6A0 c0 y ⟨6, by omega⟩) =
      boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) := by simp [embedMul6A0]
  have h0 : natToVec 12 l 0 * boolToZ2 (embedMul6A0 c0 y 0) =
      natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 := by simp [embedMul6A0]
  have hrest : (∑ k : Fin 11, natToVec 12 l k.succ * boolToZ2 (embedMul6A0 c0 y k.succ)) +
      boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) =
      ∑ k : Fin 11, natToVec 11 (projMul6A0 l c0) k * boolToZ2 (y k) := by
    have hsplit : boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) =
        ∑ k : Fin 11, (if k.val = 5 then boolToZ2 c0 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 11)]
      · simp
      · intro k _ hk; have : k.val ≠ 5 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : embedMul6A0 c0 y k.succ = y k := by
      unfold embedMul6A0
      have hk0 : k.succ.val ≠ 0 := by simp
      simp only [hk0, ↓reduceDIte]
      apply congrArg y; ext; simp
    rw [hk_eq, ← add_mul]
    congr 1
    simp only [natToVec, projMul6A0, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      Fin.val_succ, add_comm 1 k.val]
    have h2047 : (2047 : ℕ).testBit k.val = true := by
      have hk := k.isLt; interval_cases k.val <;> decide
    rw [h2047, Bool.and_true]
    have hbit5 : (if c0 = true then 1 <<< 5 else 0).testBit k.val = (c0 && decide (k.val = 5)) := by
      cases c0
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 5 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]
        simp [eq_comm]
    rw [hbit5]
    have haux : ∀ (b a0 : Bool),
        (if b = true then (1 : ZMod 2) else 0) + (if a0 = true then 1 else 0) =
        if xor b a0 = true then 1 else 0 := by decide
    have h5e : (if k.val = 5 then boolToZ2 c0 else 0) = if (c0 && decide (k.val = 5)) = true then (1 : ZMod 2) else 0 := by
      cases c0 <;> by_cases h5 : k.val = 5 <;> simp [h5, boolToZ2]
    rw [h5e]
    exact haux (l.testBit (k.val + 1)) (c0 && decide (k.val = 5))
  rw [hq, h0]
  calc boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) +
        (natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ∑ x : Fin 11, natToVec 12 l x.succ * boolToZ2 (embedMul6A0 c0 y x.succ)) + c
      = c + natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ((∑ x : Fin 11, natToVec 12 l x.succ * boolToZ2 (embedMul6A0 c0 y x.succ)) +
            boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩)) := by ring
    _ = _ := by rw [hrest]

theorem pullbackLin_embedMul6B0_q0 (l : ℕ) (c : ZMod 2) (c0 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul6B0 c0) (mul6Q0 + linForm (natToVec 12 l) + constFun c) =
        constFun c' + linForm (natToVec 11 (projMul6B0 l c0)) := by
  have hS_q0 : pullbackLin (mulSymS 6 6) mul6Q0 = mul6Q0 := by
    funext x; simp [pullbackLin_apply, mul6Q0_apply, mulSymS, mul_comm]
  have hS_lin : pullbackLin (mulSymS 6 6) (linForm (natToVec 12 l)) =
      linForm (natToVec 12 (symActGen 6 6 .S l)) := by
    funext x; exact mulSymS_linForm 6 6 l x
  have hcomp : pullbackLin (embedMul6B0 c0) (mul6Q0 + linForm (natToVec 12 l) + constFun c) =
      pullbackLin (embedMul6A0 c0) (mul6Q0 + linForm (natToVec 12 (symActGen 6 6 .S l)) + constFun c) := by
    rw [show embedMul6B0 c0 = fun y => mulSymS 6 6 (embedMul6A0 c0 y) from rfl, pullbackLin_comp]
    apply congrArg (pullbackLin (embedMul6A0 c0))
    rw [map_add, map_add, hS_q0, hS_lin]
    rfl
  rw [hcomp]
  obtain ⟨c', hc'⟩ := pullbackLin_embedMul6A0_q0 (symActGen 6 6 .S l) c c0
  refine ⟨c', hc'.trans ?_⟩
  congr 1; congr 1
  funext k
  simp only [natToVec]
  have hbit : (projMul6A0 (symActGen 6 6 .S l) c0).testBit k.val = (projMul6B0 l c0).testBit k.val := by
    have h2047 : (2047 : ℕ) = 2 ^ 11 - 1 := by decide
    have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
    have h31 : (31 : ℕ) = 2 ^ 5 - 1 := by decide
    have hsh6 : (1 <<< 6 : ℕ) - 1 = 2 ^ 6 - 1 := by decide
    have h32 : ∀ j, (32 : ℕ).testBit j = decide (j = 5) := fun j => by
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have h1 : ∀ j, (1 : ℕ).testBit j = decide (j = 0) := fun j => by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    simp only [projMul6A0, projMul6B0, symActGen, beq_self_eq_true, ↓reduceIte,
      h2047, h63, h31, hsh6,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    have hk := k.isLt
    cases c0 <;> interval_cases k.val <;> simp [h32, h1]
  rw [hbit]

theorem pullbackLin_embedMul6K1_q0inf (l : ℕ) (c : ZMod 2) (c0 c5 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul6K1 c0 c5) (mul6Q0 + mul6QInf + linForm (natToVec 12 l) + constFun c) =
        constFun c' + linForm (natToVec 10 (projMul6K1 l c0 c5)) := by
  refine ⟨c + natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 + natToVec 12 l ⟨11, by omega⟩ * boolToZ2 c5, ?_⟩
  funext y
  simp only [pullbackLin_apply, Pi.add_apply, mul6Q0_apply, mul6QInf_apply, constFun, linForm]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hq0 : boolToZ2 (embedMul6K1 c0 c5 y ⟨0, by omega⟩) * boolToZ2 (embedMul6K1 c0 c5 y ⟨6, by omega⟩) =
      boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) := by simp [embedMul6K1]
  have hqi : boolToZ2 (embedMul6K1 c0 c5 y ⟨5, by omega⟩) * boolToZ2 (embedMul6K1 c0 c5 y ⟨11, by omega⟩) =
      boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5 := by simp [embedMul6K1]
  have h0 : natToVec 12 l 0 * boolToZ2 (embedMul6K1 c0 c5 y 0) =
      natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 := by simp [embedMul6K1]
  have h11 : natToVec 12 l (Fin.last 10).succ * boolToZ2 (embedMul6K1 c0 c5 y (Fin.last 10).succ) =
      natToVec 12 l ⟨11, by omega⟩ * boolToZ2 c5 := by simp [embedMul6K1]
  have hrest : (∑ k : Fin 10, natToVec 12 l (Fin.castSucc k).succ *
      boolToZ2 (embedMul6K1 c0 c5 y (Fin.castSucc k).succ)) +
      boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) + boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5 =
      ∑ k : Fin 10, natToVec 10 (projMul6K1 l c0 c5) k * boolToZ2 (y k) := by
    have hsp5 : boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) =
        ∑ k : Fin 10, (if k.val = 5 then boolToZ2 c0 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin 10)]
      · simp
      · intro k _ hk; have : k.val ≠ 5 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsp4 : boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5 =
        ∑ k : Fin 10, (if k.val = 4 then boolToZ2 c5 else 0) * boolToZ2 (y k) := by
      rw [Finset.sum_eq_single (⟨4, by omega⟩ : Fin 10)]
      · simp [mul_comm]
      · intro k _ hk; have : k.val ≠ 4 := fun h => hk (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsp5, hsp4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : embedMul6K1 c0 c5 y (Fin.castSucc k).succ = y k := by
      unfold embedMul6K1
      have hk0 : (Fin.castSucc k).succ.val ≠ 0 := by simp
      have hk11 : (Fin.castSucc k).succ.val ≠ 11 := by simp; omega
      simp only [hk0, hk11, ↓reduceDIte]
      apply congrArg y; ext; simp
    rw [hk_eq, ← add_mul, ← add_mul]
    congr 1
    simp only [natToVec, projMul6K1, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      Fin.val_succ, Fin.val_castSucc, add_comm 1 k.val]
    have h1023 : (1023 : ℕ).testBit k.val = true := by
      have hk := k.isLt; interval_cases k.val <;> decide
    rw [h1023, Bool.and_true]
    have hbit5 : (if c0 = true then 1 <<< 5 else 0).testBit k.val = (c0 && decide (k.val = 5)) := by
      cases c0
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 5 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]
        simp [eq_comm]
    have hbit4 : (if c5 = true then 1 <<< 4 else 0).testBit k.val = (c5 && decide (k.val = 4)) := by
      cases c5
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        rw [show (1 <<< 4 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_two_pow]
        simp [eq_comm]
    rw [hbit5, hbit4]
    have haux : ∀ (b a0 a5 : Bool),
        (if b = true then (1 : ZMod 2) else 0) + (if a0 = true then 1 else 0) + (if a5 = true then 1 else 0) =
        if xor (xor b a0) a5 = true then 1 else 0 := by decide
    have h5e : (if k.val = 5 then boolToZ2 c0 else 0) = if (c0 && decide (k.val = 5)) = true then (1 : ZMod 2) else 0 := by
      cases c0 <;> by_cases h5 : k.val = 5 <;> simp [h5, boolToZ2]
    have h4e : (if k.val = 4 then boolToZ2 c5 else 0) = if (c5 && decide (k.val = 4)) = true then (1 : ZMod 2) else 0 := by
      cases c5 <;> by_cases h4 : k.val = 4 <;> simp [h4, boolToZ2]
    rw [h5e, h4e]
    exact haux (l.testBit (k.val + 1)) (c0 && decide (k.val = 5)) (c5 && decide (k.val = 4))
  rw [hq0, hqi, h0, h11]
  calc boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) + boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5 +
        (natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 +
          ((∑ x : Fin 10, natToVec 12 l (Fin.castSucc x).succ * boolToZ2 (embedMul6K1 c0 c5 y (Fin.castSucc x).succ)) +
            natToVec 12 l ⟨11, by omega⟩ * boolToZ2 c5)) + c
      = c + natToVec 12 l ⟨0, by omega⟩ * boolToZ2 c0 + natToVec 12 l ⟨11, by omega⟩ * boolToZ2 c5 +
          ((∑ x : Fin 10, natToVec 12 l (Fin.castSucc x).succ * boolToZ2 (embedMul6K1 c0 c5 y (Fin.castSucc x).succ)) +
            boolToZ2 c0 * boolToZ2 (y ⟨5, by omega⟩) + boolToZ2 (y ⟨4, by omega⟩) * boolToZ2 c5) := by ring
    _ = _ := by rw [hrest]

theorem pullbackLin_embedMul6K2_q0inf (l : ℕ) (c : ZMod 2) (c0 c5 : Bool) :
    ∃ c' : ZMod 2,
      pullbackLin (embedMul6K2 c0 c5) (mul6Q0 + mul6QInf + linForm (natToVec 12 l) + constFun c) =
        constFun c' + linForm (natToVec 10 (projMul6K2 l c0 c5)) := by
  have hS_q0 : pullbackLin (mulSymS 6 6) mul6Q0 = mul6Q0 := by
    funext x; simp [pullbackLin_apply, mul6Q0_apply, mulSymS, mul_comm]
  have hS_qinf : pullbackLin (mulSymS 6 6) mul6QInf = mul6QInf := by
    funext x; simp [pullbackLin_apply, mul6QInf_apply, mulSymS, mul_comm]
  have hS_lin : pullbackLin (mulSymS 6 6) (linForm (natToVec 12 l)) =
      linForm (natToVec 12 (symActGen 6 6 .S l)) := by
    funext x; exact mulSymS_linForm 6 6 l x
  have hcomp : pullbackLin (embedMul6K2 c0 c5) (mul6Q0 + mul6QInf + linForm (natToVec 12 l) + constFun c) =
      pullbackLin (mulSymS 5 5) (pullbackLin (embedMul6K1 c0 c5)
        (mul6Q0 + mul6QInf + linForm (natToVec 12 (symActGen 6 6 .S l)) + constFun c)) := by
    rw [show embedMul6K2 c0 c5 = fun y => mulSymS 6 6 (embedMul6K1 c0 c5 (mulSymS 5 5 y)) from rfl,
        pullbackLin_comp, pullbackLin_comp]
    apply congrArg (pullbackLin (mulSymS 5 5))
    apply congrArg (pullbackLin (embedMul6K1 c0 c5))
    rw [map_add, map_add, map_add, hS_q0, hS_qinf, hS_lin]
    rfl
  rw [hcomp]
  obtain ⟨c', hc'⟩ := pullbackLin_embedMul6K1_q0inf (symActGen 6 6 .S l) c c0 c5
  rw [hc', map_add]
  refine ⟨c', ?_⟩
  funext y
  simp only [Pi.add_apply, pullbackLin_apply, constFun]
  congr 1
  rw [mulSymS_linForm 5 5 (projMul6K1 (symActGen 6 6 .S l) c0 c5) y]
  congr 1
  funext k
  simp only [natToVec]
  have hbit : (symActGen 5 5 .S (projMul6K1 (symActGen 6 6 .S l) c0 c5)).testBit k.val =
      (projMul6K2 l c0 c5).testBit k.val := by
    have h1023 : (1023 : ℕ) = 2 ^ 10 - 1 := by decide
    have h31 : (31 : ℕ) = 2 ^ 5 - 1 := by decide
    have hsh6 : (1 <<< 6 : ℕ) - 1 = 2 ^ 6 - 1 := by decide
    have h32 : ∀ j, (32 : ℕ).testBit j = decide (j = 5) := fun j => by
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have h16 : ∀ j, (16 : ℕ).testBit j = decide (j = 4) := fun j => by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    have h31tb : ∀ j, (31 : ℕ).testBit j = decide (j < 5) := fun j => by
      rw [show (31 : ℕ) = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    have h1 : ∀ j, (1 : ℕ).testBit j = decide (j = 0) := fun j => by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
    simp only [projMul6K1, projMul6K2, symActGen, beq_self_eq_true, ↓reduceIte,
      h1023, h31, hsh6,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
    have hk := k.isLt
    cases c0 <;> cases c5 <;> interval_cases k.val <;> simp [h32, h16, h31tb, h1]
  rw [hbit]

/-! ## Section 5: General Bilinear Upper Bound Engine & Explicit `17`-AND `Mul_6` Circuit (`polyMulF2_6_mc_le_17`) -/

private theorem eval_affineOfMask_core {w : ℕ} (offset n mask : ℕ) (hbound : offset + n ≤ w)
    (wires : Fin w → Bool) :
    boolToZ2 ((affineOfMask (w := w) offset n mask).eval wires) =
      ∑ i : Fin n, if mask.testBit i.val then boolToZ2 (wires ⟨offset + i.val, by omega⟩) else 0 := by
  unfold MCAffine.eval MCAffine.evalZ2 affineOfMask
  rw [boolToZ2_z2ToBool, show boolToZ2 false = 0 from rfl, zero_add]
  let emb : Fin n ↪ Fin w := ⟨fun i => ⟨offset + i.val, by omega⟩, fun i j h =>
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : offset ≤ offset + i.val := by omega
    have h2 : offset + i.val < offset + n := by omega
    have h3 : offset + i.val - offset = i.val := by omega
    change boolToZ2 (decide (offset ≤ offset + i.val ∧ offset + i.val < offset + n ∧
      mask.testBit (offset + i.val - offset) = true)) * boolToZ2 (wires ⟨offset + i.val, by omega⟩) = _
    rw [h3]
    simp only [h1, h2, true_and]
    cases mask.testBit i.val <;> simp [boolToZ2]
  · intro k _ hnot
    have hcond : ¬ (offset ≤ k.val ∧ k.val < offset + n ∧ mask.testBit (k.val - offset) = true) := by
      rintro ⟨h1, h2, _⟩
      apply hnot
      rw [Finset.mem_map]
      refine ⟨⟨k.val - offset, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change offset + (k.val - offset) = k.val; omega
    simp [hcond, boolToZ2]

private theorem eval_affineOfGates_core {w gNum : ℕ} (offset : ℕ) (hbound : offset + gNum ≤ w)
    (gates : List (Fin gNum)) (hnodup : gates.Nodup) (wires : Fin w → Bool) :
    boolToZ2 ((affineOfGates (w := w) offset gates).eval wires) =
      (gates.map (fun g => boolToZ2 (wires ⟨offset + g.val, by omega⟩))).sum := by
  unfold MCAffine.eval MCAffine.evalZ2 affineOfGates
  rw [boolToZ2_z2ToBool, show boolToZ2 false = 0 from rfl, zero_add]
  let emb : Fin gNum ↪ Fin w := ⟨fun g => ⟨offset + g.val, by omega⟩, fun g₁ g₂ h =>
    Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    have hfin : (∑ g : Fin gNum,
        boolToZ2 (decide (offset ≤ (emb g).val ∧ (gates.map Fin.val).contains ((emb g).val - offset) = true)) *
        boolToZ2 (wires (emb g))) =
        ∑ g ∈ gates.toFinset, boolToZ2 (wires (emb g)) := by
      rw [← Finset.sum_subset (Finset.subset_univ gates.toFinset)]
      · refine Finset.sum_congr rfl fun g hg => ?_
        have hmem : g ∈ gates := List.mem_toFinset.mp hg
        have h1 : offset ≤ (emb g).val := by change offset ≤ offset + g.val; omega
        have h2 : (emb g).val - offset = g.val := by change offset + g.val - offset = g.val; omega
        have hc : (gates.map Fin.val).contains g.val = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨g, hmem, rfl⟩)
        rw [h2, hc]; simp [h1, boolToZ2]
      · intro g _ hg
        have hnot : g ∉ gates := fun h => hg (List.mem_toFinset.mpr h)
        have h2 : (emb g).val - offset = g.val := by change offset + g.val - offset = g.val; omega
        have hc : (gates.map Fin.val).contains g.val = false := by
          cases hx : (gates.map Fin.val).contains g.val
          · rfl
          · exfalso
            rcases List.mem_map.mp (List.contains_iff_mem.mp hx) with ⟨g', hg', hval⟩
            exact hnot (Fin.ext hval ▸ hg')
        rw [h2, hc]; simp [boolToZ2]
    rw [hfin, List.sum_toFinset _ hnodup]
    rfl
  · intro k _ hnot
    have hcond : ¬ (offset ≤ k.val ∧ (gates.map Fin.val).contains (k.val - offset) = true) := by
      rintro ⟨h1, hc⟩
      rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨g, _, hval⟩
      apply hnot
      rw [Finset.mem_map]
      refine ⟨g, Finset.mem_univ _, Fin.ext ?_⟩
      change offset + g.val = k.val; omega
    dsimp only
    rw [decide_eq_false hcond]; simp [boolToZ2]

private theorem mkBilinearProg_allWires_lt_core (na nb : ℕ) (u v : ℕ → ℕ) (x : Fin (na + nb) → Bool) :
    ∀ (g k : ℕ) (hk : k < na + nb),
      (mkBilinearProg na nb u v g).allWires x ⟨k, by omega⟩ = x ⟨k, hk⟩
  | 0, k, hk => rfl
  | g + 1, k, hk => by
      simp only [mkBilinearProg, MCProgram.allWires]
      have hcast : (⟨k, show k < na + nb + (g + 1) by omega⟩ : Fin (na + nb + (g + 1))) =
          Fin.castSucc (⟨k, show k < na + nb + g by omega⟩ : Fin (na + nb + g)) := Fin.ext rfl
      rw [hcast, Fin.snoc_castSucc]
      exact mkBilinearProg_allWires_lt_core na nb u v x g k hk

private theorem mkBilinearProg_allWires_gate_core (na nb : ℕ) (u v : ℕ → ℕ) (x : Fin (na + nb) → Bool) :
    ∀ (g k : ℕ) (hk : k < g),
      boolToZ2 ((mkBilinearProg na nb u v g).allWires x ⟨na + nb + k, by omega⟩) =
        (∑ i : Fin na, if (u k).testBit i.val then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
        (∑ j : Fin nb, if (v k).testBit j.val then boolToZ2 (x (Fin.natAdd na j)) else 0)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | g + 1, k, hk => by
      simp only [mkBilinearProg, MCProgram.allWires]
      by_cases hlt : k < g
      · have hcast : (⟨na + nb + k, show na + nb + k < na + nb + (g + 1) by omega⟩ : Fin (na + nb + (g + 1))) =
            Fin.castSucc (⟨na + nb + k, show na + nb + k < na + nb + g by omega⟩ : Fin (na + nb + g)) := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        exact mkBilinearProg_allWires_gate_core na nb u v x g k hlt
      · have heq : k = g := by omega
        subst heq
        have hlast : (⟨na + nb + k, show na + nb + k < na + nb + (k + 1) by omega⟩ : Fin (na + nb + (k + 1))) =
            Fin.last (na + nb + k) := Fin.ext rfl
        rw [hlast]
        have hsnoc : Fin.snoc (α := fun _ => Bool) ((mkBilinearProg na nb u v k).allWires x)
            ((affineOfMask (w := na + nb + k) 0 na (u k)).eval ((mkBilinearProg na nb u v k).allWires x) &&
             (affineOfMask (w := na + nb + k) na nb (v k)).eval ((mkBilinearProg na nb u v k).allWires x))
            (Fin.last (na + nb + k)) =
            ((affineOfMask (w := na + nb + k) 0 na (u k)).eval ((mkBilinearProg na nb u v k).allWires x) &&
             (affineOfMask (w := na + nb + k) na nb (v k)).eval ((mkBilinearProg na nb u v k).allWires x)) :=
          Fin.snoc_last _ _
        rw [hsnoc, boolToZ2_and,
            eval_affineOfMask_core (w := na + nb + k) 0 na (u k) (by omega),
            eval_affineOfMask_core (w := na + nb + k) na nb (v k) (by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hw := mkBilinearProg_allWires_lt_core na nb u v x k (0 + i.val) (by omega)
          have hfi : (⟨0 + i.val, by omega⟩ : Fin (na + nb)) = Fin.castAdd nb i := Fin.ext (by simp)
          rw [hw, hfi]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hw := mkBilinearProg_allWires_lt_core na nb u v x k (na + j.val) (by omega)
          have hfj : (⟨na + j.val, by omega⟩ : Fin (na + nb)) = Fin.natAdd na j := Fin.ext (by simp)
          rw [hw, hfj]

/-- General bilinear `m`-AND upper bound verifier for `polyMulF2Asym na nb`. -/
theorem polyMulF2Asym_mc_upper_of_bilinear (na nb m : ℕ)
    (U V : Fin m → ℕ) (outGates : Fin (na + nb - 1) → List (Fin m))
    (hnodup : ∀ r, (outGates r).Nodup)
    (hbilin : ∀ (r : Fin (na + nb - 1)) (i : Fin na) (j : Fin nb),
      ((outGates r).map (fun g =>
        if (U g).testBit i.val && (V g).testBit j.val then (1 : ZMod 2) else 0)).sum =
      if i.val + j.val = r.val then (1 : ZMod 2) else 0) :
    ∃ C : MCCircuit (na + nb) (na + nb - 1), C.mcSize ≤ m ∧ ∀ x, C.eval x = polyMulF2Asym na nb x := by
  let uFn : ℕ → ℕ := fun k => if h : k < m then U ⟨k, h⟩ else 0
  let vFn : ℕ → ℕ := fun k => if h : k < m then V ⟨k, h⟩ else 0
  let P : MCProgram (na + nb) m := mkBilinearProg na nb uFn vFn m
  let C : MCCircuit (na + nb) (na + nb - 1) :=
    { mcSize := m
      program := P
      outputs := fun r => affineOfGates (na + nb) (outGates r) }
  refine ⟨C, le_rfl, fun x => funext fun r => ?_⟩
  apply boolToZ2_inj
  have hgate : ∀ g : Fin m,
      boolToZ2 (P.allWires x ⟨na + nb + g.val, by omega⟩) =
      (∑ i : Fin na, if (U g).testBit i.val then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
      (∑ j : Fin nb, if (V g).testBit j.val then boolToZ2 (x (Fin.natAdd na j)) else 0) := by
    intro g
    have hg := mkBilinearProg_allWires_gate_core na nb uFn vFn x m g.val g.isLt
    simpa only [P, uFn, vFn, g.isLt, ↓reduceDIte] using hg
  have hout : boolToZ2 (C.eval x r) =
      ((outGates r).map (fun g => boolToZ2 (P.allWires x ⟨na + nb + g.val, by omega⟩))).sum :=
    eval_affineOfGates_core (w := na + nb + m) (na + nb) (by omega) (outGates r) (hnodup r) (P.allWires x)
  rw [hout]
  have hmap : ∀ (l : List (Fin m)),
      (l.map (fun g => boolToZ2 (P.allWires x ⟨na + nb + g.val, by omega⟩))).sum =
      ∑ i : Fin na, ∑ j : Fin nb,
        (l.map (fun g => if (U g).testBit i.val && (V g).testBit j.val then (1 : ZMod 2) else 0)).sum *
        (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
        rw [List.map_cons, List.sum_cons, ih, hgate g]
        have hterm :
            (∑ i : Fin na, if (U g).testBit i.val then boolToZ2 (x (Fin.castAdd nb i)) else 0) *
            (∑ j : Fin nb, if (V g).testBit j.val then boolToZ2 (x (Fin.natAdd na j)) else 0) =
            ∑ i : Fin na, ∑ j : Fin nb,
              (if (U g).testBit i.val && (V g).testBit j.val then (1 : ZMod 2) else 0) *
              (boolToZ2 (x (Fin.castAdd nb i)) * boolToZ2 (x (Fin.natAdd na j))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases (U g).testBit i.val <;> cases (V g).testBit j.val <;> simp
        rw [hterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [List.map_cons, List.sum_cons, add_mul]
  rw [hmap]
  simp_rw [hbilin r]
  simp only [polyMulF2Asym, boolToZ2_z2ToBool]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

def mul6GateU : Fin 17 → ℕ
  | ⟨0, _⟩ => 45 | ⟨1, _⟩ => 24 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 32 | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 7 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 54 | ⟨8, _⟩ => 41 | ⟨9, _⟩ => 27
  | ⟨10, _⟩ => 63 | ⟨11, _⟩ => 16 | ⟨12, _⟩ => 18 | ⟨13, _⟩ => 3 | ⟨14, _⟩ => 37
  | ⟨15, _⟩ => 56 | ⟨16, _⟩ => 48 | ⟨_ + 17, h⟩ => absurd h (by omega)

def mul6GateV : Fin 17 → ℕ
  | ⟨0, _⟩ => 45 | ⟨1, _⟩ => 24 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 32 | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 7 | ⟨6, _⟩ => 1 | ⟨7, _⟩ => 54 | ⟨8, _⟩ => 37 | ⟨9, _⟩ => 27
  | ⟨10, _⟩ => 63 | ⟨11, _⟩ => 16 | ⟨12, _⟩ => 18 | ⟨13, _⟩ => 3 | ⟨14, _⟩ => 12
  | ⟨15, _⟩ => 56 | ⟨16, _⟩ => 48 | ⟨_ + 17, h⟩ => absurd h (by omega)

def mul6OutGates : Fin 11 → List (Fin 17)
  | ⟨0, _⟩ => [6]
  | ⟨1, _⟩ => [4, 6, 13]
  | ⟨2, _⟩ => [2, 5, 13]
  | ⟨3, _⟩ => [3, 5, 6, 7, 8, 9, 10, 12, 13, 14]
  | ⟨4, _⟩ => [1, 2, 3, 5, 6, 7, 8, 10, 11, 14]
  | ⟨5, _⟩ => [1, 2, 5, 7, 9, 10, 13, 15, 16]
  | ⟨6, _⟩ => [0, 5, 7, 8, 11, 12, 13, 14, 16]
  | ⟨7, _⟩ => [0, 1, 2, 4, 5, 8, 11, 13, 14]
  | ⟨8, _⟩ => [1, 15, 16]
  | ⟨9, _⟩ => [3, 11, 16]
  | ⟨10, _⟩ => [3]

private theorem mul6_nodup : ∀ r : Fin 11, (mul6OutGates r).Nodup := by decide +kernel

private theorem mul6_bilinear_check :
    ∀ (r : Fin 11) (i j : Fin 6),
      ((mul6OutGates r).map (fun g =>
        if (mul6GateU g).testBit i.val && (mul6GateV g).testBit j.val then (1 : ZMod 2) else 0)).sum =
      if i.val + j.val = r.val then (1 : ZMod 2) else 0 := by
  decide +kernel

/-- **Explicit 17-`AND` Upper Bound (`polyMulF2_6_mc_le_17`):**
Computes `polyMulF2 6 : 𝔽₂¹² → 𝔽₂¹¹` identically in `17` `AND` gates. -/
theorem polyMulF2_6_mc_le_17 :
    ∃ C : MCCircuit 12 11, C.mcSize ≤ 17 ∧ ∀ x, C.eval x = polyMulF2 6 x :=
  polyMulF2Asym_mc_upper_of_bilinear 6 6 17 mul6GateU mul6GateV mul6OutGates mul6_nodup mul6_bilinear_check

end RhoFloor.Mul6ExactMC14Core
