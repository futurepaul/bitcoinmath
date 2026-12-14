module

public import QuotientDimDeg5Koszul.RM3Core

/-!
# Coset Dickson Cross-Polar Rank Theorem, One-Sided `d_mix` Peeling, & Explicit `≥ n²` Separation

Self-contained pure-Mathlib4 proofs of:
1. The Coset Dickson cross-polar rank theorem (`coset_dickson_cross_polar_rank_le_two`,
   `coset_dickson_coupled_B/A`), zero-cut pure-side and `Aff · Pure_B/A` bounds, and affine-shifted
   cross-polar rectangular/square tensor-rank bridges.
2. One-sided arbitrary-degree `Pure_B`/`Pure_A` preprocessing peeling (`deg3_pureB_coset_dickson_peeling`,
   `deg3_pureA_coset_dickson_peeling`), end-to-end `MM_n` bounds (`track30_pureB_prep_mc_f2mm`,
   `track30_pureA_prep_mc_f2mm`, `track30_deg3_mc_f2mm_d_mix`), and the explicit `≥ n²` separation
   circuit family (`pureBSeparationCircuit`, `track30_pureB_separation_exceeds_nsq`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QuotientDimDeg5Koszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-! ## Section 1: Coset Dickson Cross-Polar Rank Theorem & Affine-Shifted Cross-Polar Bridges -/

section CosetDicksonAndBridges

/-- One-sided arbitrary-degree `Pure_B` preprocessing + `Aff · Pure_B` + deg-`≤ 3` circuit class on `V`. -/
def IsDeg3OrPureBPrepOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureB V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ (u v : V → ZMod 2),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureB V v) ∨
    (∃ (L₁ L₂ : MCAffine (n * n + n * n + g.1)),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))

/-- Symmetric one-sided arbitrary-degree `Pure_A` preprocessing + `Aff · Pure_A` + deg-`≤ 3` class on `V`. -/
def IsDeg3OrPureAPrepOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureA V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ (u v : V → ZMod 2),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureA V v) ∨
    (∃ (L₁ L₂ : MCAffine (n * n + n * n + g.1)),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))

/-- Global one-sided arbitrary-degree `Pure_B` preprocessing + deg-`≤ 3` circuit class. -/
abbrev IsDeg3OrPureBPrep {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureBPrepOn P ⊤

/-- Global one-sided arbitrary-degree `Pure_A` preprocessing + deg-`≤ 3` circuit class. -/
abbrev IsDeg3OrPureAPrep {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureAPrepOn P ⊤



/-- Cardinality of any finite-dimensional `𝔽₂`-vector space equals `2 ^ finrank`. -/
lemma card_eq_two_pow_finrank (E : Type*) [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] [Fintype E] :
    Fintype.card E = 2 ^ finrank (ZMod 2) E := by
  let b := Module.finBasis (ZMod 2) E
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Any bilinear map `φ : E₂ →ₗ (E₁ →ₗ 𝔽₂)` with `finrank (range φ) ≤ R` has separable rank `≤ R`. -/
lemma bilinear_hetero_separable_of_finrank_range_le
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁] [FiniteDimensional (ZMod 2) E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂] [FiniteDimensional (ZMod 2) E₂]
    {R : ℕ} (φ : E₂ →ₗ[ZMod 2] (E₁ →ₗ[ZMod 2] ZMod 2))
    (hrk : finrank (ZMod 2) (LinearMap.range φ) ≤ R) :
    ∃ (u : Fin R → E₁ → ZMod 2) (v : Fin R → E₂ → ZMod 2),
      ∀ x y, φ y x = ∑ i : Fin R, u i x * v i y := by
  set r := finrank (ZMod 2) (LinearMap.range φ)
  have : Module.Free (ZMod 2) (LinearMap.range φ) :=
    Module.Free.of_divisionRing (ZMod 2) (LinearMap.range φ)
  let b : Module.Basis (Fin r) (ZMod 2) (LinearMap.range φ) := Module.finBasis (ZMod 2) _
  let u : Fin R → E₁ → ZMod 2 := fun i x =>
    if h : i.1 < r then (b ⟨i.1, h⟩).1 x else 0
  let v : Fin R → E₂ → ZMod 2 := fun i y =>
    if h : i.1 < r then b.repr ⟨φ y, ⟨y, rfl⟩⟩ ⟨i.1, h⟩ else 0
  refine ⟨u, v, fun x y => ?_⟩
  have hrepr : (⟨φ y, ⟨y, rfl⟩⟩ : LinearMap.range φ) =
      ∑ j : Fin r, b.repr ⟨φ y, ⟨y, rfl⟩⟩ j • b j := (b.sum_repr _).symm
  have hφy : φ y = ∑ j : Fin r, b.repr ⟨φ y, ⟨y, rfl⟩⟩ j • (b j).1 := by
    have := congrArg Subtype.val hrepr
    simpa only [Submodule.coe_sum, SetLike.val_smul] using this
  have hφyx : φ y x = ∑ j : Fin r, (b j).1 x * b.repr ⟨φ y, ⟨y, rfl⟩⟩ j := by
    conv_lhs => rw [hφy]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [hφyx]
  symm
  calc ∑ i : Fin R, u i x * v i y
      = ∑ i ∈ Finset.univ.filter (fun i : Fin R => i.1 < r), u i x * v i y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [u, hi]
    _ = ∑ j : Fin r, (b j).1 x * b.repr ⟨φ y, ⟨y, rfl⟩⟩ j := by
        refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hrk⟩, by simp [j.isLt], Fin.ext rfl⟩
        · intro i hi; have hlt : i.1 < r := (Finset.mem_filter.mp hi).2; simp [u, v, hlt]

/-- Restriction of dual functionals from `E` to a subspace `K ≤ E` is surjective over a field. -/
lemma dual_restrict_surjective {K_f E : Type*} [Field K_f] [AddCommGroup E] [Module K_f E]
    (K : Submodule K_f E) :
    Function.Surjective
      ({ toFun := fun (α : E →ₗ[K_f] K_f) => α.comp K.subtype
         map_add' := fun _ _ => LinearMap.ext fun _ => rfl
         map_smul' := fun _ _ => LinearMap.ext fun _ => rfl } :
        (E →ₗ[K_f] K_f) →ₗ[K_f] (K →ₗ[K_f] K_f)) := by
  intro α
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  refine ⟨α.comp (Submodule.projectionOnto K C hC), ?_⟩
  ext x
  change α (Submodule.projectionOnto K C hC x.1) = α x
  rw [Submodule.projectionOnto_apply_left hC x]

/-- **`[FLAGSHIP — COSET DICKSON CROSS-POLAR RANK THEOREM]`:**
Let `E₁, E₂` be finite-dimensional `𝔽₂`-vector spaces, and let `F : E₁ × E₂ → ZMod 2` satisfy
quarter-weight `4 * wtZ2 F ≤ Fintype.card (E₁ × E₂)` and `F (x, y) = G (x, y) + H y` where
`IsDegLe 2 G` and `H : E₂ → ZMod 2` is an **arbitrary-degree** pure-`E₂` function.
Then the cross-polar form `(x, y) ↦ polarForm F (x, 0) (0, y)` has `𝔽₂` bilinear rank `≤ 2`
(with ZERO cuts!).

Proof core: On each `y`-coset, `walshZ2(f_y)² = 2^{d₁} ∑_{a ∈ ker B_q} (-1)^{ℓ_q(a) + ψ(y)(a)}`,
which equals `2^{2 d₁ - 2 r}` on the affine fiber `S = {y | ψ y = ℓ_q}` and `0` off `S`.
Quarter-weight forces `2^{d₁ + d₂ - 1} ≤ |S| · 2^{d₁ - r} ≤ 2^{d₂ - rk(ψ) + d₁ - r}`, hence
`r + rk(ψ) ≤ 1`, and therefore `rk(φ) ≤ 2 r + rk(ψ) ≤ 2`! -/
theorem coset_dickson_cross_polar_rank_le_two
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁] [FiniteDimensional (ZMod 2) E₁] [Fintype E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂] [FiniteDimensional (ZMod 2) E₂] [Fintype E₂]
    {F G : E₁ × E₂ → ZMod 2} {H : E₂ → ZMod 2}
    (hG : IsDegLe 2 G)
    (hF : ∀ x y, F (x, y) = G (x, y) + H y)
    (hwt : 4 * wtZ2 F ≤ Fintype.card (E₁ × E₂)) :
    ∃ (u : Fin 2 → E₁ → ZMod 2) (v : Fin 2 → E₂ → ZMod 2),
      ∀ x y, polarForm F (x, 0) (0, y) = ∑ r : Fin 2, u r x * v r y := by
  classical
  set d₁ : ℕ := finrank (ZMod 2) E₁
  set d₂ : ℕ := finrank (ZMod 2) E₂
  have hcard1 : Fintype.card E₁ = 2 ^ d₁ := card_eq_two_pow_finrank E₁
  have hcard2 : Fintype.card E₂ = 2 ^ d₂ := card_eq_two_pow_finrank E₂
  obtain ⟨BG, hBG⟩ := polarForm_bilinear hG
  -- Cross-polar bilinear map `φ : E₂ →ₗ (E₁ →ₗ 𝔽₂)` and quadratic slice `q(x) = G(x, 0)`.
  let φ : E₂ →ₗ[ZMod 2] (E₁ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun x => BG (x, 0) (0, y)
          map_add' := fun x₁ x₂ => by
            have h := map_add BG (x₁, (0 : E₂)) (x₂, (0 : E₂))
            simpa [Prod.mk_add_mk] using LinearMap.congr_fun h (0, y)
          map_smul' := fun c x => by
            have h := map_smul BG c (x, (0 : E₂))
            simpa [Prod.smul_mk] using LinearMap.congr_fun h (0, y) }
      map_add' := fun y₁ y₂ => LinearMap.ext fun x => by
        have h := map_add (BG (x, (0 : E₂))) (0, y₁) (0, y₂)
        simpa [Prod.mk_add_mk] using h
      map_smul' := fun c y => LinearMap.ext fun x => by
        have h := map_smul (BG (x, (0 : E₂))) c (0, y)
        simpa [Prod.smul_mk] using h }
  have hpfF_eq_φ : ∀ x y, polarForm F (x, 0) (0, y) = φ y x := fun x y => by
    change F ((x, 0) + (0, y)) + F (x, 0) + F (0, y) + F (0, 0) = BG (x, 0) (0, y)
    rw [hBG (x, 0) (0, y)]
    simp only [Prod.mk_add_mk, add_zero, zero_add, polarForm, hF]
    calc G (x, y) + H y + (G (x, 0) + H 0) + (G (0, y) + H y) + (G (0, 0) + H 0)
        = G (x, y) + G (x, 0) + G (0, y) + G (0, 0) + (H y + H y) + (H 0 + H 0) := by ring
      _ = G (x, y) + G (x, 0) + G (0, y) + G (0, 0) := by
            rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  -- Quadratic polar form `Bq` on `E₁` for `q(x) := G (x, 0)`.
  let q : E₁ → ZMod 2 := fun x => G (x, 0)
  let Bq : E₁ →ₗ[ZMod 2] (E₁ →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun a =>
        { toFun := fun x => BG (a, 0) (x, 0)
          map_add' := fun x₁ x₂ => by
            have h := map_add (BG (a, (0 : E₂))) (x₁, (0 : E₂)) (x₂, (0 : E₂))
            simpa [Prod.mk_add_mk] using h
          map_smul' := fun c x => by
            have h := map_smul (BG (a, (0 : E₂))) c (x, (0 : E₂))
            simpa [Prod.smul_mk] using h }
      map_add' := fun a₁ a₂ => LinearMap.ext fun x => by
        have h := map_add BG (a₁, (0 : E₂)) (a₂, (0 : E₂))
        simpa [Prod.mk_add_mk] using LinearMap.congr_fun h (x, 0)
      map_smul' := fun c a => LinearMap.ext fun x => by
        have h := map_smul BG c (a, (0 : E₂))
        simpa [Prod.smul_mk] using LinearMap.congr_fun h (x, 0) }
  have hBq_pf : ∀ a x, Bq a x = polarForm q a x := fun a x => by
    change BG (a, 0) (x, 0) = _
    rw [hBG (a, 0) (x, 0)]
    simp [polarForm, q]; rfl
  have hBq_alt : ∀ a, Bq a a = 0 := fun a => by rw [hBq_pf, polarForm_self]
  have hBq_even : Even (finrank (ZMod 2) (LinearMap.range Bq)) :=
    even_finrank_range_alternating d₁ rfl Bq hBq_alt
  rcases hBq_even with ⟨r, hr_eq⟩
  let K : Submodule (ZMod 2) E₁ := LinearMap.ker Bq
  have hrn_Bq := LinearMap.finrank_range_add_finrank_ker Bq
  have hK_dim : finrank (ZMod 2) K = d₁ - 2 * r := by
    change finrank (ZMod 2) (LinearMap.range Bq) + finrank (ZMod 2) K = d₁ at hrn_Bq
    omega
  have hr_le : 2 * r ≤ d₁ := by omega
  -- Linear functional `ℓq : K →ₗ 𝔽₂` given by `a ↦ q a + q 0`.
  let ℓq : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a => q a.1 + q 0
      map_add' := fun a b => by
        have h0 : Bq a.1 b.1 = 0 := LinearMap.congr_fun a.2 b.1
        rw [hBq_pf] at h0
        unfold polarForm at h0
        calc q (a.1 + b.1) + q 0
            = (q (a.1 + b.1) + q a.1 + q b.1 + q 0) + (q a.1 + q 0) + (q b.1 + q 0) := by
                calc q (a.1 + b.1) + q 0
                    = q (a.1 + b.1) + q 0 + (q a.1 + q a.1) + (q b.1 + q b.1) + (q 0 + q 0) := by
                        simp [zmod2_add_self]
                  _ = _ := by ring
          _ = (q a.1 + q 0) + (q b.1 + q 0) := by rw [h0, zero_add]
      map_smul' := fun c a => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp [zmod2_add_self]
        · simp }
  let res : (E₁ →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun α => α.comp K.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  let ψ : E₂ →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) := res.comp φ
  -- Coset Walsh evaluation: for every `y : E₂`, compute `(walshZ2 (fun x => F (x, y))) ^ 2`.
  have hcoset_sq : ∀ y : E₂,
      (walshZ2 (fun x : E₁ => F (x, y))) ^ 2 =
        (2 ^ d₁ : ℤ) * ∑ a : K, z2Sign (ℓq a + ψ y a) := by
    intro y
    rw [walshZ2_sq_eq_sum_deriv]
    have hderiv : ∀ a x : E₁, f2Deriv a (fun z => F (z, y)) x = (q a + q 0 + φ y a) + Bq a x := by
      intro a x
      have hG_xy : ∀ z : E₁, G (z, y) = q z + φ y z + G (0, y) + G (0, 0) := fun z => by
        have h := hBG (z, 0) (0, y)
        simp only [polarForm, Prod.mk_add_mk, add_zero, zero_add] at h
        have hφ : φ y z = G (z, y) + G (z, 0) + G (0, y) + G (0, 0) := by
          change BG (z, 0) (0, y) = G (z, y) + G (z, 0) + G (0, y) + G (0, 0)
          exact h
        calc G (z, y) = (G (z, y) + G (z, 0) + G (0, y) + G (0, 0)) + G (z, 0) + G (0, y) + G (0, 0) := by
              calc G (z, y) = G (z, y) + (G (z, 0) + G (z, 0)) + (G (0, y) + G (0, y)) + (G (0, 0) + G (0, 0)) := by
                      simp [zmod2_add_self]
                _ = _ := by ring
          _ = q z + φ y z + G (0, y) + G (0, 0) := by rw [← hφ]; dsimp only [q]; ring
      dsimp only [f2Deriv]
      rw [hF (x + a) y, hF x y, hG_xy (x + a), hG_xy x, map_add (φ y) x a, hBq_pf a x, polarForm_symm]
      unfold polarForm
      calc q (x + a) + (φ y x + φ y a) + G (0, y) + G (0, 0) + H y +
            (q x + φ y x + G (0, y) + G (0, 0) + H y)
          = q (x + a) + q x + φ y a +
            (φ y x + φ y x) + (G (0, y) + G (0, y)) + (G (0, 0) + G (0, 0)) + (H y + H y) := by ring
        _ = q (x + a) + q x + φ y a := by simp [zmod2_add_self]
        _ = q (x + a) + q x + φ y a + (q a + q a) + (q 0 + q 0) := by simp [zmod2_add_self]
        _ = (q a + q 0 + φ y a) + (q (x + a) + q x + q a + q 0) := by ring
    have hterm : ∀ a : E₁, walshZ2 (f2Deriv a (fun z => F (z, y))) =
        if a ∈ K then (2 ^ d₁ : ℤ) * z2Sign (q a + q 0 + φ y a) else 0 := by
      intro a
      have hfact : walshZ2 (f2Deriv a (fun z => F (z, y))) =
          z2Sign (q a + q 0 + φ y a) * ∑ x : E₁, z2Sign (Bq a x) := by
        unfold walshZ2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hderiv a x, z2Sign_add]
      rw [hfact]
      by_cases ha : a ∈ K
      · simp only [ha, ↓reduceIte]
        have hBa : Bq a = 0 := ha
        have hsum : ∑ x : E₁, z2Sign (Bq a x) = (2 ^ d₁ : ℤ) := by
          simp [hBa, z2Sign_zero, hcard1]
        rw [hsum, mul_comm]
      · simp only [ha, ↓reduceIte]
        have hne : Bq a ≠ 0 := ha
        rw [sum_z2Sign_linear_eq_zero (Bq a) hne, mul_zero]
    calc ∑ a : E₁, walshZ2 (f2Deriv a (fun z => F (z, y)))
        = ∑ a : E₁, (if a ∈ K then (2 ^ d₁ : ℤ) * z2Sign (q a + q 0 + φ y a) else 0) :=
            Finset.sum_congr rfl fun a _ => hterm a
      _ = ∑ a ∈ Finset.univ.filter (fun a : E₁ => a ∈ K), (2 ^ d₁ : ℤ) * z2Sign (q a + q 0 + φ y a) := by
            rw [Finset.sum_filter]
      _ = ∑ a : K, (2 ^ d₁ : ℤ) * z2Sign (ℓq a + ψ y a) := by
            refine Finset.sum_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
            · intro a _; exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
            · intro a _; rfl
      _ = (2 ^ d₁ : ℤ) * ∑ a : K, z2Sign (ℓq a + ψ y a) := by rw [Finset.mul_sum]
  -- Define the affine fiber `S = {y | ψ y = ℓq}`.
  let S : Finset E₂ := Finset.univ.filter (fun y : E₂ => ψ y = ℓq)
  have hcoset_le : ∀ y : E₂,
      walshZ2 (fun x : E₁ => F (x, y)) ≤ if y ∈ S then (2 ^ (d₁ - r) : ℤ) else 0 := by
    intro y
    have hsq := hcoset_sq y
    by_cases hy : y ∈ S
    · simp only [hy, ↓reduceIte]
      have hψy : ψ y = ℓq := (Finset.mem_filter.mp hy).2
      have hsumK : ∑ a : K, z2Sign (ℓq a + ψ y a) = (2 ^ (d₁ - 2 * r) : ℤ) := by
        have hpt : ∀ a : K, z2Sign (ℓq a + ψ y a) = 1 := fun a => by
          rw [hψy, zmod2_add_self]; rfl
        rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_const, Finset.card_univ,
          card_submodule_zmod2 K, hK_dim, nsmul_eq_mul, mul_one]
        push_cast; rfl
      rw [hsumK] at hsq
      have hsq_eq : (walshZ2 (fun x : E₁ => F (x, y))) ^ 2 = ((2 ^ (d₁ - r) : ℤ)) ^ 2 := by
        rw [hsq, ← pow_add, sq, ← pow_add]
        congr 1; omega
      have hnn : (0 : ℤ) ≤ (2 ^ (d₁ - r) : ℤ) := by positivity
      nlinarith
    · simp only [hy, ↓reduceIte]
      have hne : ψ y ≠ ℓq := fun heq => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      have hLne : ℓq + ψ y ≠ 0 := by
        intro h0
        apply hne; ext a
        have ha : ℓq a + ψ y a = 0 := LinearMap.congr_fun h0 a
        calc ψ y a = (ℓq a + ψ y a) + ℓq a := by
              calc ψ y a = ψ y a + (ℓq a + ℓq a) := by rw [zmod2_add_self, add_zero]
                _ = _ := by ring
          _ = ℓq a := by rw [ha, zero_add]
      have hsum0 : ∑ a : K, z2Sign (ℓq a + ψ y a) = 0 :=
        sum_z2Sign_linear_eq_zero (ℓq + ψ y) hLne
      rw [hsum0, mul_zero] at hsq
      have hw0 : walshZ2 (fun x : E₁ => F (x, y)) = 0 := sq_eq_zero_iff.mp hsq
      omega
  -- Sum over `y : E₂` to upper-bound `walshZ2 F`.
  have hwalsh_le : walshZ2 F ≤ (S.card : ℤ) * (2 ^ (d₁ - r) : ℤ) := by
    have hsplit : walshZ2 F = ∑ y : E₂, walshZ2 (fun x : E₁ => F (x, y)) := by
      unfold walshZ2
      rw [Fintype.sum_prod_type_right]
    rw [hsplit]
    calc ∑ y : E₂, walshZ2 (fun x : E₁ => F (x, y))
        ≤ ∑ y : E₂, (if y ∈ S then (2 ^ (d₁ - r) : ℤ) else 0) :=
          Finset.sum_le_sum fun y _ => hcoset_le y
      _ = (S.card : ℤ) * (2 ^ (d₁ - r) : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have : (Finset.univ.filter (fun y : E₂ => y ∈ S)) = S := by ext y; simp
          rw [this]
  -- Lower-bound `2 * walshZ2 F ≥ 2 ^ (d₁ + d₂)` from quarter-weight.
  have hwalsh_ge : (2 ^ (d₁ + d₂) : ℤ) ≤ 2 * walshZ2 F := by
    have hweq := walshZ2_eq_card_sub_two_wt F
    have hcard_prod : Fintype.card (E₁ × E₂) = 2 ^ (d₁ + d₂) := by
      rw [Fintype.card_prod, hcard1, hcard2, ← pow_add]
    rw [hcard_prod] at hweq hwt
    have hwtZ : 4 * (wtZ2 F : ℤ) ≤ (2 ^ (d₁ + d₂) : ℤ) := by exact_mod_cast hwt
    have hweq' : walshZ2 F = (2 ^ (d₁ + d₂) : ℤ) - 2 * (wtZ2 F : ℤ) := by exact_mod_cast hweq
    omega
  -- Hence `S` is nonempty, and `|S| ≤ |ker ψ| = 2 ^ (d₂ - finrank (range ψ))`!
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hSc : S.card = 0 := by omega
    rw [hSc] at hwalsh_le
    simp only [Nat.cast_zero, zero_mul] at hwalsh_le
    have hpos : (0 : ℤ) < (2 ^ (d₁ + d₂) : ℤ) := by positivity
    omega
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hS_pos
  have hy₀_eq : ψ y₀ = ℓq := (Finset.mem_filter.mp hy₀).2
  have hS_le_ker : S.card ≤ 2 ^ finrank (ZMod 2) (LinearMap.ker ψ) := by
    rw [← card_submodule_zmod2 (LinearMap.ker ψ)]
    let f_inj : { y : E₂ // y ∈ S } → LinearMap.ker ψ := fun y =>
      ⟨y.1 + y₀, by
        change ψ (y.1 + y₀) = 0
        rw [map_add, (Finset.mem_filter.mp y.2).2, hy₀_eq]
        ext a; exact zmod2_add_self (ℓq a)⟩
    have hf_inj : Function.Injective f_inj := by
      intro y₁ y₂ h
      have hval : y₁.1 + y₀ = y₂.1 + y₀ := congrArg Subtype.val h
      exact Subtype.ext (add_right_cancel hval)
    have hcard_le := Fintype.card_le_of_injective f_inj hf_inj
    simpa [Fintype.card_coe] using hcard_le
  set s : ℕ := finrank (ZMod 2) (LinearMap.ker ψ)
  set t : ℕ := finrank (ZMod 2) (LinearMap.range ψ)
  have hrn_ψ : t + s = d₂ := LinearMap.finrank_range_add_finrank_ker ψ
  -- Power-of-2 comparison yields `r + t ≤ 1`!
  have hrt_le : r + t ≤ 1 := by
    have h2_le : (2 ^ (d₁ + d₂) : ℤ) ≤ (2 ^ (1 + s + (d₁ - r)) : ℤ) := by
      have hSZ : (S.card : ℤ) ≤ (2 ^ s : ℤ) := by exact_mod_cast hS_le_ker
      calc (2 ^ (d₁ + d₂) : ℤ)
          ≤ 2 * ((S.card : ℤ) * (2 ^ (d₁ - r) : ℤ)) := by omega
        _ ≤ 2 * ((2 ^ s : ℤ) * (2 ^ (d₁ - r) : ℤ)) := by
              have hnn : (0 : ℤ) ≤ (2 ^ (d₁ - r) : ℤ) := by positivity
              nlinarith
        _ = (2 ^ (1 + s + (d₁ - r)) : ℤ) := by
              rw [pow_add, pow_add, pow_one]; ring
    have h2_nat : 2 ^ (d₁ + d₂) ≤ 2 ^ (1 + s + (d₁ - r)) := by exact_mod_cast h2_le
    have hexp : d₁ + d₂ ≤ 1 + s + (d₁ - r) :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2_nat
    omega
  -- Rank-nullity on `res` restricted to `range φ` yields `finrank (range φ) ≤ 2 * r + t ≤ 2`!
  have hrk_φ : finrank (ZMod 2) (LinearMap.range φ) ≤ 2 := by
    have : Module.Free (ZMod 2) (LinearMap.range φ) :=
      Module.Free.of_divisionRing (ZMod 2) (LinearMap.range φ)
    let eS := (Module.finBasis (ZMod 2) (LinearMap.range φ)).equivFun
    let res_on : (Fin (finrank (ZMod 2) (LinearMap.range φ)) → ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
      res.comp ((LinearMap.range φ).subtype.comp eS.symm.toLinearMap)
    have hrn_on := LinearMap.finrank_range_add_finrank_ker res_on
    rw [Module.finrank_fin_fun] at hrn_on
    have hrg_on : LinearMap.range res_on ≤ LinearMap.range ψ := by
      rintro α ⟨v, rfl⟩
      rcases (eS.symm v).2 with ⟨y, hy⟩
      exact ⟨y, by change res (φ y) = res (eS.symm v).1; rw [hy]⟩
    have hrg_le : finrank (ZMod 2) (LinearMap.range res_on) ≤ t := Submodule.finrank_mono hrg_on
    -- `ker res_on` injects into `ker res`, and `finrank (ker res) = 2 * r`!
    let inclKer : LinearMap.ker res_on →ₗ[ZMod 2] LinearMap.ker res :=
      { toFun := fun x => ⟨(eS.symm x.1).1, x.2⟩
        map_add' := fun x₁ x₂ => Subtype.ext (by simp [map_add])
        map_smul' := fun c x => Subtype.ext (by simp [map_smul]) }
    have hincl_inj : Function.Injective inclKer := fun x₁ x₂ h => by
      have h1 : (eS.symm x₁.1).1 = (eS.symm x₂.1).1 :=
        congrArg (Subtype.val : LinearMap.ker res → (E₁ →ₗ[ZMod 2] ZMod 2)) h
      exact Subtype.ext (eS.symm.injective (Subtype.ext h1))
    have hker_le : finrank (ZMod 2) (LinearMap.ker res_on) ≤ finrank (ZMod 2) (LinearMap.ker res) :=
      LinearMap.finrank_le_finrank_of_injective hincl_inj
    have hres_surj : Function.Surjective res := dual_restrict_surjective K
    have hrn_res := LinearMap.finrank_range_add_finrank_ker res
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top,
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, hK_dim] at hrn_res
    have hker_res : finrank (ZMod 2) (LinearMap.ker res) = 2 * r := by omega
    omega
  obtain ⟨u, v, huv⟩ := bilinear_hetero_separable_of_finrank_range_le φ hrk_φ
  exact ⟨u, v, fun x y => by rw [hpfF_eq_φ x y, huv x y]⟩

/-- Symmetric `A`-anchored Rank-Nullity split over EVERY field `K`:
`finrank V_A' + finrank V_B' = finrank V`, `(A, Λ' A) ∈ V`, and `(0, B) ∈ V`. -/
theorem polarized_rank_nullity_split_A {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    ∃ (V_A' V_B' : Submodule K (Matrix (Fin n) (Fin n) K))
      (Λ' : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K),
      finrank K V_A' + finrank K V_B' = finrank K V ∧
      (∀ A ∈ V_A', (A, Λ' A) ∈ V) ∧
      (∀ B ∈ V_B', ((0 : Matrix (Fin n) (Fin n) K), B) ∈ V) := by
  let swap : (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) ≃ₗ[K]
      (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
    LinearEquiv.prodComm K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)
  let V' := V.map swap.toLinearMap
  obtain ⟨V_B', V_A', Λ', hsum, hVB', hVA'⟩ := polarized_rank_nullity_split V'
  rw [swap.finrank_map_eq] at hsum
  refine ⟨V_A', V_B', Λ', by omega, fun A hA => ?_, fun B hB => ?_⟩
  · rcases hVA' A hA with ⟨p, hp, hpeq⟩
    have h1 : p.2 = Λ' A := congrArg Prod.fst hpeq
    have h2 : p.1 = A := congrArg Prod.snd hpeq
    have hp_eq : p = (A, Λ' A) := Prod.ext h2 h1
    rwa [← hp_eq]
  · rcases hVB' B hB with ⟨p, hp, hpeq⟩
    have h1 : p.2 = B := congrArg Prod.fst hpeq
    have h2 : p.1 = 0 := congrArg Prod.snd hpeq
    have hp_eq : p = (0, B) := Prod.ext h2 h1
    rwa [← hp_eq]

/-- **`[COSET DICKSON ON COUPLED SUBSPACE — B-ANCHORED]`:**
For ANY subspace `V ≤ 𝔽₂^{2n²}` with ANY `B`-anchored coupled Rank-Nullity split `(V_A, V_B, Λ)`
(`p₁(A₁) = (A₁, 0)`, `p₂(B₂) = (Λ B₂, B₂)`, arbitrary `Λ ≠ 0`), EVERY quarter-weight function
`f ∈ degLeSubmodule V 2 ⊔ pureBSubmodule V` has cross-polar rank `≤ 2` on `V_A × V_B` with ZERO cuts! -/
theorem coset_dickson_coupled_B {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) [Fintype V]
    (V_A V_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hsum : finrank (ZMod 2) V_A + finrank (ZMod 2) V_B = finrank (ZMod 2) V)
    (hVA : ∀ A ∈ V_A, packMatPair n (A, 0) ∈ V)
    (hVB : ∀ B ∈ V_B, packMatPair n (Λ B, B) ∈ V)
    {f : V → ZMod 2}
    (hf_mem : f ∈ degLeSubmodule V 2 ⊔ pureBSubmodule V)
    (hwt : 4 * wtZ2 f ≤ Fintype.card V) :
    ∃ (u : Fin 2 → V_A → ZMod 2) (v : Fin 2 → V_B → ZMod 2),
      ∀ (A : V_A) (B : V_B),
        polarForm f ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
          ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ =
        ∑ r : Fin 2, u r A * v r B := by
  classical
  -- Linear isomorphism `e : V_A × V_B ≃ₗ[ZMod 2] V` sending `(A, B) ↦ (A + Λ B, B)`.
  let eFun : (V_A × V_B) →ₗ[ZMod 2] V :=
    { toFun := fun p => ⟨packMatPair n (p.1.1 + Λ p.2.1, p.2.1), by
        have h1 := hVA p.1.1 p.1.2
        have h2 := hVB p.2.1 p.2.2
        have hadd := V.add_mem h1 h2
        have heq : packMatPair n (p.1.1, 0) + packMatPair n (Λ p.2.1, p.2.1) =
            packMatPair n (p.1.1 + Λ p.2.1, p.2.1) := by
          rw [← map_add]; simp
        rwa [← heq]⟩
      map_add' := fun p q => Subtype.ext (by
        change packMatPair n ((p.1.1 + q.1.1) + Λ (p.2.1 + q.2.1), p.2.1 + q.2.1) =
          packMatPair n (p.1.1 + Λ p.2.1, p.2.1) + packMatPair n (q.1.1 + Λ q.2.1, q.2.1)
        rw [← map_add, map_add Λ]; congr 1; simp only [Prod.mk_add_mk]; apply Prod.ext <;> abel_nf)
      map_smul' := fun c p => Subtype.ext (by
        change packMatPair n (c • p.1.1 + Λ (c • p.2.1), c • p.2.1) =
          c • packMatPair n (p.1.1 + Λ p.2.1, p.2.1)
        rw [← map_smul, map_smul Λ, Prod.smul_mk, smul_add]) }
  have heInj : Function.Injective eFun := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hval : packMatPair n (p.1.1 + Λ p.2.1, p.2.1) = 0 := congrArg Subtype.val hp
    have hpair : (p.1.1 + Λ p.2.1, p.2.1) = (0, 0) :=
      (packMatPair n).injective (hval.trans (map_zero (packMatPair n)).symm)
    have hB0 : p.2.1 = 0 := congrArg Prod.snd hpair
    have hA0 : p.1.1 = 0 := by
      have h1 : p.1.1 + Λ p.2.1 = 0 := congrArg Prod.fst hpair
      rw [hB0, map_zero, add_zero] at h1; exact h1
    exact Prod.ext (Subtype.ext hA0) (Subtype.ext hB0)
  have heDim : finrank (ZMod 2) (V_A × V_B) = finrank (ZMod 2) V := by
    rw [Module.finrank_prod]; exact hsum
  let e : (V_A × V_B) ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofBijective eFun ⟨heInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heDim).mp heInj⟩
  rcases Submodule.mem_sup.mp hf_mem with ⟨g, hg, hb, ⟨hB_fn, hB_eq⟩, hfg⟩
  let F : V_A × V_B → ZMod 2 := fun p => f (e p)
  let G : V_A × V_B → ZMod 2 := fun p => g (e p)
  let H : V_B → ZMod 2 := fun B => hB_fn B.1
  have hG_deg : IsDegLe 2 G := isDegLe_comp_linear e.toLinearMap hg
  have hF_eq : ∀ (A : V_A) (B : V_B), F (A, B) = G (A, B) + H B := fun A B => by
    have hpt : f (e (A, B)) = g (e (A, B)) + hb (e (A, B)) := by
      rw [← hfg]; rfl
    rw [show F (A, B) = f (e (A, B)) from rfl, hpt, hB_eq (e (A, B))]
    have hsnd : ((packMatPair n).symm (e (A, B)).1).2 = B.1 := by
      change ((packMatPair n).symm (packMatPair n (A.1 + Λ B.1, B.1))).2 = B.1
      rw [LinearEquiv.symm_apply_apply]
    rw [hsnd]
  have hwt_F : 4 * wtZ2 F ≤ Fintype.card (V_A × V_B) := by
    have hcard_eq : Fintype.card (V_A × V_B) = Fintype.card V := Fintype.card_congr e.toEquiv
    have hwt_eq : wtZ2 F = wtZ2 f := by
      unfold wtZ2
      refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact e.injective h
      · intro z hz; refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        change f (e (e.symm z)) = 1; rwa [e.apply_symm_apply]
    rw [hwt_eq, hcard_eq]; exact hwt
  obtain ⟨u, v, huv⟩ := coset_dickson_cross_polar_rank_le_two hG_deg hF_eq hwt_F
  refine ⟨u, v, fun A B => ?_⟩
  have heA : e (A, 0) = ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩ := by
    apply Subtype.ext; change packMatPair n (A.1 + Λ 0, 0) = packMatPair n (A.1, 0)
    rw [map_zero, add_zero]
  have heB : e (0, B) = ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ := by
    apply Subtype.ext; change packMatPair n (0 + Λ B.1, B.1) = packMatPair n (Λ B.1, B.1)
    rw [zero_add]
  have hpf_eq : polarForm F (A, 0) (0, B) =
      polarForm f ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩ ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ := by
    unfold polarForm
    change f (e ((A, 0) + (0, B))) + f (e (A, 0)) + f (e (0, B)) + f (e 0) = _
    rw [map_add e, map_zero e, heA, heB]
  rw [← hpf_eq]; exact huv A B

/-- **`[COSET DICKSON ON COUPLED SUBSPACE — A-ANCHORED SYMMETRIC]`:**
Symmetric `A`-anchored version: for ANY subspace `V ≤ 𝔽₂^{2n²}` with ANY `A`-anchored split
`(V_A', V_B', Λ')` (`(A, Λ' A) ∈ V`, `(0, B) ∈ V`), EVERY quarter-weight function
`f ∈ degLeSubmodule V 2 ⊔ pureASubmodule V` has cross-polar rank `≤ 2` on `V_A' × V_B'` with ZERO cuts! -/
theorem coset_dickson_coupled_A {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) [Fintype V]
    (V_A' V_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hsum : finrank (ZMod 2) V_A' + finrank (ZMod 2) V_B' = finrank (ZMod 2) V)
    (hVA' : ∀ A ∈ V_A', packMatPair n (A, Λ' A) ∈ V)
    (hVB' : ∀ B ∈ V_B', packMatPair n (0, B) ∈ V)
    {f : V → ZMod 2}
    (hf_mem : f ∈ degLeSubmodule V 2 ⊔ pureASubmodule V)
    (hwt : 4 * wtZ2 f ≤ Fintype.card V) :
    ∃ (u : Fin 2 → V_A' → ZMod 2) (v : Fin 2 → V_B' → ZMod 2),
      ∀ (A : V_A') (B : V_B'),
        polarForm f ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
          ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ =
        ∑ r : Fin 2, u r A * v r B := by
  classical
  -- Linear isomorphism `e : V_B' × V_A' ≃ₗ[ZMod 2] V` sending `(B, A) ↦ (A, B + Λ' A)`.
  let eFun : (V_B' × V_A') →ₗ[ZMod 2] V :=
    { toFun := fun p => ⟨packMatPair n (p.2.1, p.1.1 + Λ' p.2.1), by
        have h1 := hVB' p.1.1 p.1.2
        have h2 := hVA' p.2.1 p.2.2
        have hadd := V.add_mem h1 h2
        have heq : packMatPair n (0, p.1.1) + packMatPair n (p.2.1, Λ' p.2.1) =
            packMatPair n (p.2.1, p.1.1 + Λ' p.2.1) := by
          rw [← map_add]; simp
        rwa [← heq]⟩
      map_add' := fun p q => Subtype.ext (by
        change packMatPair n (p.2.1 + q.2.1, (p.1.1 + q.1.1) + Λ' (p.2.1 + q.2.1)) =
          packMatPair n (p.2.1, p.1.1 + Λ' p.2.1) + packMatPair n (q.2.1, q.1.1 + Λ' q.2.1)
        rw [← map_add, map_add Λ']; congr 1; simp only [Prod.mk_add_mk]; apply Prod.ext <;> abel_nf)
      map_smul' := fun c p => Subtype.ext (by
        change packMatPair n (c • p.2.1, c • p.1.1 + Λ' (c • p.2.1)) =
          c • packMatPair n (p.2.1, p.1.1 + Λ' p.2.1)
        rw [← map_smul, map_smul Λ', Prod.smul_mk, smul_add]) }
  have heInj : Function.Injective eFun := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hval : packMatPair n (p.2.1, p.1.1 + Λ' p.2.1) = 0 := congrArg Subtype.val hp
    have hpair : (p.2.1, p.1.1 + Λ' p.2.1) = (0, 0) :=
      (packMatPair n).injective (hval.trans (map_zero (packMatPair n)).symm)
    have hA0 : p.2.1 = 0 := congrArg Prod.fst hpair
    have hB0 : p.1.1 = 0 := by
      have h1 : p.1.1 + Λ' p.2.1 = 0 := congrArg Prod.snd hpair
      rw [hA0, map_zero, add_zero] at h1; exact h1
    exact Prod.ext (Subtype.ext hB0) (Subtype.ext hA0)
  have heDim : finrank (ZMod 2) (V_B' × V_A') = finrank (ZMod 2) V := by
    rw [Module.finrank_prod]; omega
  let e : (V_B' × V_A') ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofBijective eFun ⟨heInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heDim).mp heInj⟩
  rcases Submodule.mem_sup.mp hf_mem with ⟨g, hg, ha, ⟨hA_fn, hA_eq⟩, hfg⟩
  let F : V_B' × V_A' → ZMod 2 := fun p => f (e p)
  let G : V_B' × V_A' → ZMod 2 := fun p => g (e p)
  let H : V_A' → ZMod 2 := fun A => hA_fn A.1
  have hG_deg : IsDegLe 2 G := isDegLe_comp_linear e.toLinearMap hg
  have hF_eq : ∀ (B : V_B') (A : V_A'), F (B, A) = G (B, A) + H A := fun B A => by
    have hpt : f (e (B, A)) = g (e (B, A)) + ha (e (B, A)) := by
      rw [← hfg]; rfl
    rw [show F (B, A) = f (e (B, A)) from rfl, hpt, hA_eq (e (B, A))]
    have hfst : ((packMatPair n).symm (e (B, A)).1).1 = A.1 := by
      change ((packMatPair n).symm (packMatPair n (A.1, B.1 + Λ' A.1))).1 = A.1
      rw [LinearEquiv.symm_apply_apply]
    rw [hfst]
  have hwt_F : 4 * wtZ2 F ≤ Fintype.card (V_B' × V_A') := by
    have hcard_eq : Fintype.card (V_B' × V_A') = Fintype.card V := Fintype.card_congr e.toEquiv
    have hwt_eq : wtZ2 F = wtZ2 f := by
      unfold wtZ2
      refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact e.injective h
      · intro z hz; refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        change f (e (e.symm z)) = 1; rwa [e.apply_symm_apply]
    rw [hwt_eq, hcard_eq]; exact hwt
  obtain ⟨v, u, hvu⟩ := coset_dickson_cross_polar_rank_le_two hG_deg hF_eq hwt_F
  refine ⟨u, v, fun A B => ?_⟩
  have heB : e (B, 0) = ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ := by
    apply Subtype.ext; change packMatPair n (0, B.1 + Λ' 0) = packMatPair n (0, B.1)
    rw [map_zero, add_zero]
  have heA : e (0, A) = ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩ := by
    apply Subtype.ext; change packMatPair n (A.1, 0 + Λ' A.1) = packMatPair n (A.1, Λ' A.1)
    rw [zero_add]
  have hpf_eq : polarForm F (B, 0) (0, A) =
      polarForm f ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩ ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ := by
    rw [polarForm_symm f]
    unfold polarForm
    change f (e ((B, 0) + (0, A))) + f (e (B, 0)) + f (e (0, A)) + f (e 0) = _
    rw [map_add e, map_zero e, heB, heA]
  rw [← hpf_eq, hvu B A]
  refine Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- **Zero-Cut Pure-`B` Cross-Polar Vanishing (Arbitrary Degree, Arbitrary Coupling `Λ`):**
Every arbitrary-degree pure-`B` function has cross-polar form identically `0` on `((A₁, 0), (Λ B₂, B₂))`. -/
theorem pureB_cross_polar_zero {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    {f : V → ZMod 2} (hf : IsPureB V f)
    {A₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : packMatPair n (A₁, 0) ∈ V) (hB : packMatPair n (Λ B₂, B₂) ∈ V) :
    polarForm f ⟨packMatPair n (A₁, 0), hA⟩ ⟨packMatPair n (Λ B₂, B₂), hB⟩ = 0 := by
  rcases hf with ⟨h, heq⟩
  unfold polarForm
  have hadd : (⟨packMatPair n (A₁, 0), hA⟩ + ⟨packMatPair n (Λ B₂, B₂), hB⟩ : V).1 =
      packMatPair n (A₁ + Λ B₂, B₂) := by
    change packMatPair n (A₁, 0) + packMatPair n (Λ B₂, B₂) = _
    rw [← map_add]; simp
  have h0 : ((0 : V).1) = packMatPair n (0, 0) := (map_zero _).symm
  rw [heq, heq, heq, heq, hadd, h0]
  simp only [LinearEquiv.symm_apply_apply]
  calc h B₂ + h 0 + h B₂ + h 0 = (h B₂ + h B₂) + (h 0 + h 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

/-- **Zero-Cut Pure-`A` Cross-Polar Vanishing (Arbitrary Degree, Arbitrary `A`-Coupling `Λ'`):** -/
theorem pureA_cross_polar_zero {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    {f : V → ZMod 2} (hf : IsPureA V f)
    {A₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : packMatPair n (A₁, Λ' A₁) ∈ V) (hB : packMatPair n (0, B₂) ∈ V) :
    polarForm f ⟨packMatPair n (A₁, Λ' A₁), hA⟩ ⟨packMatPair n (0, B₂), hB⟩ = 0 := by
  rcases hf with ⟨h, heq⟩
  unfold polarForm
  have hadd : (⟨packMatPair n (A₁, Λ' A₁), hA⟩ + ⟨packMatPair n (0, B₂), hB⟩ : V).1 =
      packMatPair n (A₁, Λ' A₁ + B₂) := by
    change packMatPair n (A₁, Λ' A₁) + packMatPair n (0, B₂) = _
    rw [← map_add]; simp
  have h0 : ((0 : V).1) = packMatPair n (0, 0) := (map_zero _).symm
  rw [heq, heq, heq, heq, hadd, h0]
  simp only [LinearEquiv.symm_apply_apply]
  calc h A₁ + h A₁ + h 0 + h 0 = (h A₁ + h A₁) + (h 0 + h 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

/-- **Zero-Cut Rank-`≤ 1` Bound for Individual `Aff(A, B) · Pure_B` Gates (Arbitrary Degree `g(B)`, Arbitrary `Λ`):**
For ANY affine function `u : V → 𝔽₂` (`IsDegLe 1 u`, in particular any `ℓ(A)`) and ANY arbitrary-degree
pure-`B` function `v` (`IsPureB V v`), the single product gate `u * v` has cross-polar rank `≤ 1`
on `((A₁, 0), (Λ B₂, B₂))` with ZERO cuts! -/
theorem aff_mul_pureB_cross_polar_rank_le_one {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (V_A V_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA : ∀ A ∈ V_A, packMatPair n (A, 0) ∈ V)
    (hVB : ∀ B ∈ V_B, packMatPair n (Λ B, B) ∈ V)
    {u v : V → ZMod 2} (hu : IsDegLe 1 u) (hv : IsPureB V v) :
    ∃ (G : V_A → ZMod 2) (H : V_B → ZMod 2),
      ∀ (A : V_A) (B : V_B),
        polarForm (fun z => u z * v z)
          ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
          ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ = G A * H B := by
  obtain ⟨L, c, haff⟩ := (isDegLe_one_iff_affine u).mp hu
  rcases hv with ⟨h, hveq⟩
  refine ⟨fun A => L ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩, fun B => h B.1 + h 0, fun A B => ?_⟩
  let pA : V := ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
  let pB : V := ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩
  have hadd : (pA + pB).1 = packMatPair n (A.1 + Λ B.1, B.1) := by
    change packMatPair n (A.1, 0) + packMatPair n (Λ B.1, B.1) = _
    rw [← map_add]; simp
  have h0 : ((0 : V).1) = packMatPair n (0, 0) := (map_zero _).symm
  have hv_add : v (pA + pB) = h B.1 := by rw [hveq, hadd, LinearEquiv.symm_apply_apply]
  have hv_A : v pA = h 0 := by rw [hveq]; simp [pA]
  have hv_B : v pB = h B.1 := by rw [hveq]; simp [pB]
  have hv_0 : v 0 = h 0 := by rw [hveq, h0, LinearEquiv.symm_apply_apply]
  change u (pA + pB) * v (pA + pB) + u pA * v pA + u pB * v pB + u 0 * v 0 = L pA * (h B.1 + h 0)
  rw [hv_add, hv_A, hv_B, hv_0, haff, haff, haff, haff, map_add, map_zero, zero_add]
  calc (L pA + L pB + c) * h B.1 + (L pA + c) * h 0 + (L pB + c) * h B.1 + c * h 0
      = L pA * (h B.1 + h 0) + ((L pB + c) * h B.1 + (L pB + c) * h B.1) + (c * h 0 + c * h 0) := by ring
    _ = L pA * (h B.1 + h 0) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

/-- Symmetric `A`-anchored zero-cut rank-`≤ 1` bound for individual `Aff(A, B) · Pure_A` gates. -/
theorem aff_mul_pureA_cross_polar_rank_le_one {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (V_A' V_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA' : ∀ A ∈ V_A', packMatPair n (A, Λ' A) ∈ V)
    (hVB' : ∀ B ∈ V_B', packMatPair n (0, B) ∈ V)
    {u v : V → ZMod 2} (hu : IsDegLe 1 u) (hv : IsPureA V v) :
    ∃ (G : V_A' → ZMod 2) (H : V_B' → ZMod 2),
      ∀ (A : V_A') (B : V_B'),
        polarForm (fun z => u z * v z)
          ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
          ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ = G A * H B := by
  obtain ⟨L, c, haff⟩ := (isDegLe_one_iff_affine u).mp hu
  rcases hv with ⟨h, hveq⟩
  refine ⟨fun A => h A.1 + h 0, fun B => L ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩, fun A B => ?_⟩
  let pA : V := ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
  let pB : V := ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩
  have hadd : (pA + pB).1 = packMatPair n (A.1, Λ' A.1 + B.1) := by
    change packMatPair n (A.1, Λ' A.1) + packMatPair n (0, B.1) = _
    rw [← map_add]; simp
  have h0 : ((0 : V).1) = packMatPair n (0, 0) := (map_zero _).symm
  have hv_add : v (pA + pB) = h A.1 := by rw [hveq, hadd, LinearEquiv.symm_apply_apply]
  have hv_A : v pA = h A.1 := by rw [hveq]; simp [pA]
  have hv_B : v pB = h 0 := by rw [hveq]; simp [pB]
  have hv_0 : v 0 = h 0 := by rw [hveq, h0, LinearEquiv.symm_apply_apply]
  change u (pA + pB) * v (pA + pB) + u pA * v pA + u pB * v pB + u 0 * v 0 = (h A.1 + h 0) * L pB
  rw [hv_add, hv_A, hv_B, hv_0, haff, haff, haff, haff, map_add, map_zero, zero_add]
  calc (L pA + L pB + c) * h A.1 + (L pA + c) * h A.1 + (L pB + c) * h 0 + c * h 0
      = (h A.1 + h 0) * L pB + ((L pA + c) * h A.1 + (L pA + c) * h A.1) + (c * h 0 + c * h 0) := by ring
    _ = (h A.1 + h 0) * L pB := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

/-- **Affine-Shifted `B`-Anchored Cross-Polar Bridge (Rectangular `MM_{p, k, q}`):**
Given any affine subspace `V + s` and ANY `B`-anchored coupled extraction
`(ΦA, ΦB, Λ, P, Q)` embedding `MM_{p, k, q}` inside `Vmat = V.comap (packMatPair n)`,
if every wire's shifted cross-polar form on `(ΦA X, 0)` and `(Λ (ΦB Y), ΦB Y)` lies in a
separable span of dimension `R`, then `mmRectTensorRank (ZMod 2) p k q ≤ R`!
Notice the affine shift `s = (A₀, B₀)` cancels identically in `polarForm`! -/
theorem cross_polar_rect_tensor_rank_le_B {n p k q R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (s : Fin (n * n + n * n) → ZMod 2)
    (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (Q : Matrix (Fin n) (Fin q) (ZMod 2))
    (hA_in : ∀ X, packMatPair n (ΦA X, 0) ∈ V)
    (hB_in : ∀ Y, packMatPair n (Λ (ΦB Y), ΦB Y) ∈ V)
    (hEx : ∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y)
    (G : Fin R → Matrix (Fin p) (Fin k) (ZMod 2) → ZMod 2)
    (H : Fin R → Matrix (Fin k) (Fin q) (ZMod 2) → ZMod 2)
    (hspan : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin R → ZMod 2,
      ∀ X Y,
        polarForm (fun z : V => C.program.wireZ2 w (z.1 + s))
          ⟨packMatPair n (ΦA X, 0), hA_in X⟩
          ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩ =
        ∑ r : Fin R, coeff r * (G r X * H r Y)) :
    mmRectTensorRank (ZMod 2) p k q ≤ R := by
  classical
  choose coeff hcoeff using hspan
  let outCoeff : Fin n → Fin n → Fin R → ZMod 2 := fun i j r =>
    ∑ w : Fin (n * n + n * n + C.mcSize),
      boolToZ2 ((C.outputs (matIdx i j)).mask w) * coeff w r
  let p₁ : Matrix (Fin p) (Fin k) (ZMod 2) → V := fun X => ⟨packMatPair n (ΦA X, 0), hA_in X⟩
  let p₂ : Matrix (Fin k) (Fin q) (ZMod 2) → V := fun Y => ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩
  have hout_pf : ∀ (i j : Fin n) X Y,
      polarForm (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) i j) (p₁ X) (p₂ Y) =
        ∑ r : Fin R, outCoeff i j r * (G r X * H r Y) := by
    intro i j X Y
    have hfun : (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) i j) =
        fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s) := by
      funext z
      have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm (z.1 + s)).1
        ((packMatPair n).symm (z.1 + s)).2 i j
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [← h1]
      have h2 := congrFun (hcomp (fun t => z2ToBool ((z.1 + s) t))) (matIdx i j)
      rw [← h2]
      change boolToZ2 ((C.outputs (matIdx i j)).eval
        (C.program.allWires (fun t => z2ToBool ((z.1 + s) t)))) = _
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
    rw [hfun]
    have hsplit : (fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s)) =
        (fun _ : V => boolToZ2 (C.outputs (matIdx i j)).const) +
        (fun z : V => ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s)) := rfl
    rw [hsplit, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    calc ∑ w : Fin (n * n + n * n + C.mcSize),
            polarForm (fun z : V => boolToZ2 ((C.outputs (matIdx i j)).mask w) *
              C.program.wireZ2 w (z.1 + s)) (p₁ X) (p₂ Y)
        = ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * ∑ r : Fin R, coeff w r * (G r X * H r Y) :=
            Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hcoeff w X Y]
      _ = ∑ r : Fin R, outCoeff i j r * (G r X * H r Y) := by
            dsimp only [outCoeff]
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
  -- Affine shift `s = (A₀, B₀)` cancels identically in `polarForm (A * B)`!
  set A₀ : Matrix (Fin n) (Fin n) (ZMod 2) := ((packMatPair n).symm s).1
  set B₀ : Matrix (Fin n) (Fin n) (ZMod 2) := ((packMatPair n).symm s).2
  have hpf_entry : ∀ (u t : Fin n) X Y,
      polarForm (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) u t) (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) u t := by
    intro u t X Y
    have hs_eq : (packMatPair n).symm s = (A₀, B₀) := rfl
    have h1 : (packMatPair n).symm ((p₁ X + p₂ Y).1 + s) = (ΦA X + Λ (ΦB Y) + A₀, ΦB Y + B₀) := by
      rw [map_add, hs_eq]
      have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X + Λ (ΦB Y), ΦB Y) := by
        change packMatPair n (ΦA X, 0) + packMatPair n (Λ (ΦB Y), ΦB Y) = _
        rw [← map_add]; simp
      rw [hadd, LinearEquiv.symm_apply_apply]; rfl
    have h2 : (packMatPair n).symm ((p₁ X).1 + s) = (ΦA X + A₀, B₀) := by
      rw [map_add, hs_eq]; change (packMatPair n).symm (packMatPair n (ΦA X, 0)) + (A₀, B₀) = _
      rw [LinearEquiv.symm_apply_apply]; simp
    have h3 : (packMatPair n).symm ((p₂ Y).1 + s) = (Λ (ΦB Y) + A₀, ΦB Y + B₀) := by
      rw [map_add, hs_eq]; change (packMatPair n).symm (packMatPair n (Λ (ΦB Y), ΦB Y)) + (A₀, B₀) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    have h4 : (packMatPair n).symm ((0 : V).1 + s) = (A₀, B₀) := by
      change (packMatPair n).symm (0 + s) = (A₀, B₀); rw [zero_add]
    dsimp only [polarForm]
    rw [h1, h2, h3, h4]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
    set M1 := (ΦA X * ΦB Y) u t
    set M2 := (ΦA X * B₀) u t
    set M3 := (Λ (ΦB Y) * ΦB Y) u t
    set M4 := (Λ (ΦB Y) * B₀) u t
    set M5 := (A₀ * ΦB Y) u t
    set M6 := (A₀ * B₀) u t
    calc (M1 + M3 + M5 + (M2 + M4 + M6)) + (M2 + M6) + (M3 + M5 + (M4 + M6)) + M6
        = M1 + (M2 + M2) + (M3 + M3) + (M4 + M4) + (M5 + M5) + (M6 + M6) + (M6 + M6) := by ring
      _ = M1 := by simp [zmod2_add_self]
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (Matrix.single a b 1)
      V := fun r c' d => H r (Matrix.single c' d 1)
      W := fun r i j => ∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin p) (Fin k) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin k) (Fin q) (ZMod 2) := Matrix.single c' d 1
        have hLHS : ∑ r : Fin R, G r X * H r Y *
              (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r X * H r Y *
                (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j)
              = ∑ u : Fin n, ∑ t : Fin n, P i u *
                  (∑ r : Fin R, outCoeff u t r * (G r X * H r Y)) * Q t j := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  refine Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ u : Fin n, ∑ t : Fin n, P i u * (ΦA X * ΦB Y) u t * Q t j := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
                  rw [← hout_pf u t X Y, hpf_entry u t X Y]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
        rw [hLHS, hEx X Y, Matrix.mul_apply]
        by_cases hcond : i = a ∧ b = c' ∧ d = j
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [X, Y, Matrix.single]
          · intro r _ hrb; simp [X, Y, Matrix.single, hrb.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [X, Y, Matrix.single, Matrix.of_apply]
          by_cases h1 : a = i ∧ b = r
          · by_cases h2 : c' = r ∧ d = j
            · exact absurd ⟨h1.1.symm, h1.2.trans h2.1.symm, h2.2⟩ hcond
            · simp [h2]
          · simp [h1] }

/-- **Affine-Shifted `A`-Anchored Cross-Polar Bridge (Square `MM_c`):**
Symmetric `A`-anchored version with `p₁(X) = (ΦA X, Λ' (ΦA X))` and `p₂(Y) = (0, ΦB Y)`. -/
theorem cross_polar_rect_tensor_rank_le_A {n p k q R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (s : Fin (n * n + n * n) → ZMod 2)
    (ΦA : Matrix (Fin p) (Fin k) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (ΦB : Matrix (Fin k) (Fin q) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (Q : Matrix (Fin n) (Fin q) (ZMod 2))
    (hA_in : ∀ X, packMatPair n (ΦA X, Λ' (ΦA X)) ∈ V)
    (hB_in : ∀ Y, packMatPair n (0, ΦB Y) ∈ V)
    (hEx : ∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y)
    (G : Fin R → Matrix (Fin p) (Fin k) (ZMod 2) → ZMod 2)
    (H : Fin R → Matrix (Fin k) (Fin q) (ZMod 2) → ZMod 2)
    (hspan : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin R → ZMod 2,
      ∀ X Y,
        polarForm (fun z : V => C.program.wireZ2 w (z.1 + s))
          ⟨packMatPair n (ΦA X, Λ' (ΦA X)), hA_in X⟩
          ⟨packMatPair n (0, ΦB Y), hB_in Y⟩ =
        ∑ r : Fin R, coeff r * (G r X * H r Y)) :
    mmRectTensorRank (ZMod 2) p k q ≤ R := by
  classical
  choose coeff hcoeff using hspan
  let outCoeff : Fin n → Fin n → Fin R → ZMod 2 := fun i j r =>
    ∑ w : Fin (n * n + n * n + C.mcSize),
      boolToZ2 ((C.outputs (matIdx i j)).mask w) * coeff w r
  let p₁ : Matrix (Fin p) (Fin k) (ZMod 2) → V := fun X => ⟨packMatPair n (ΦA X, Λ' (ΦA X)), hA_in X⟩
  let p₂ : Matrix (Fin k) (Fin q) (ZMod 2) → V := fun Y => ⟨packMatPair n (0, ΦB Y), hB_in Y⟩
  have hout_pf : ∀ (i j : Fin n) X Y,
      polarForm (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) i j) (p₁ X) (p₂ Y) =
        ∑ r : Fin R, outCoeff i j r * (G r X * H r Y) := by
    intro i j X Y
    have hfun : (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) i j) =
        fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s) := by
      funext z
      have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm (z.1 + s)).1
        ((packMatPair n).symm (z.1 + s)).2 i j
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [← h1]
      have h2 := congrFun (hcomp (fun t => z2ToBool ((z.1 + s) t))) (matIdx i j)
      rw [← h2]
      change boolToZ2 ((C.outputs (matIdx i j)).eval
        (C.program.allWires (fun t => z2ToBool ((z.1 + s) t)))) = _
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
    rw [hfun]
    have hsplit : (fun z : V => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s)) =
        (fun _ : V => boolToZ2 (C.outputs (matIdx i j)).const) +
        (fun z : V => ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w (z.1 + s)) := rfl
    rw [hsplit, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    calc ∑ w : Fin (n * n + n * n + C.mcSize),
            polarForm (fun z : V => boolToZ2 ((C.outputs (matIdx i j)).mask w) *
              C.program.wireZ2 w (z.1 + s)) (p₁ X) (p₂ Y)
        = ∑ w : Fin (n * n + n * n + C.mcSize),
            boolToZ2 ((C.outputs (matIdx i j)).mask w) * ∑ r : Fin R, coeff w r * (G r X * H r Y) :=
            Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hcoeff w X Y]
      _ = ∑ r : Fin R, outCoeff i j r * (G r X * H r Y) := by
            dsimp only [outCoeff]
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
  set A₀ : Matrix (Fin n) (Fin n) (ZMod 2) := ((packMatPair n).symm s).1
  set B₀ : Matrix (Fin n) (Fin n) (ZMod 2) := ((packMatPair n).symm s).2
  have hpf_entry : ∀ (u t : Fin n) X Y,
      polarForm (fun z : V => (((packMatPair n).symm (z.1 + s)).1 *
          ((packMatPair n).symm (z.1 + s)).2) u t) (p₁ X) (p₂ Y) = (ΦA X * ΦB Y) u t := by
    intro u t X Y
    have hs_eq : (packMatPair n).symm s = (A₀, B₀) := rfl
    have h1 : (packMatPair n).symm ((p₁ X + p₂ Y).1 + s) = (ΦA X + A₀, Λ' (ΦA X) + ΦB Y + B₀) := by
      rw [map_add, hs_eq]
      have hadd : (p₁ X + p₂ Y).1 = packMatPair n (ΦA X, Λ' (ΦA X) + ΦB Y) := by
        change packMatPair n (ΦA X, Λ' (ΦA X)) + packMatPair n (0, ΦB Y) = _
        rw [← map_add]; simp
      rw [hadd, LinearEquiv.symm_apply_apply]; rfl
    have h2 : (packMatPair n).symm ((p₁ X).1 + s) = (ΦA X + A₀, Λ' (ΦA X) + B₀) := by
      rw [map_add, hs_eq]; change (packMatPair n).symm (packMatPair n (ΦA X, Λ' (ΦA X))) + (A₀, B₀) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
    have h3 : (packMatPair n).symm ((p₂ Y).1 + s) = (A₀, ΦB Y + B₀) := by
      rw [map_add, hs_eq]; change (packMatPair n).symm (packMatPair n (0, ΦB Y)) + (A₀, B₀) = _
      rw [LinearEquiv.symm_apply_apply]; simp
    have h4 : (packMatPair n).symm ((0 : V).1 + s) = (A₀, B₀) := by
      change (packMatPair n).symm (0 + s) = (A₀, B₀); rw [zero_add]
    dsimp only [polarForm]
    rw [h1, h2, h3, h4]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply]
    set M1 := (ΦA X * ΦB Y) u t
    set M2 := (ΦA X * Λ' (ΦA X)) u t
    set M3 := (ΦA X * B₀) u t
    set M4 := (A₀ * Λ' (ΦA X)) u t
    set M5 := (A₀ * ΦB Y) u t
    set M6 := (A₀ * B₀) u t
    calc (M2 + M4 + (M1 + M5) + (M3 + M6)) + (M2 + M4 + (M3 + M6)) + (M5 + M6) + M6
        = M1 + (M2 + M2) + (M3 + M3) + (M4 + M4) + (M5 + M5) + (M6 + M6) + (M6 + M6) := by ring
      _ = M1 := by simp [zmod2_add_self]
  exact mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r (Matrix.single a b 1)
      V := fun r c' d => H r (Matrix.single c' d 1)
      W := fun r i j => ∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j
      spec := fun i j a b c' d => by
        let X : Matrix (Fin p) (Fin k) (ZMod 2) := Matrix.single a b 1
        let Y : Matrix (Fin k) (Fin q) (ZMod 2) := Matrix.single c' d 1
        have hLHS : ∑ r : Fin R, G r X * H r Y *
              (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j) =
            (P * (ΦA X * ΦB Y) * Q) i j := by
          calc ∑ r : Fin R, G r X * H r Y *
                (∑ u : Fin n, ∑ t : Fin n, P i u * outCoeff u t r * Q t j)
              = ∑ u : Fin n, ∑ t : Fin n, P i u *
                  (∑ r : Fin R, outCoeff u t r * (G r X * H r Y)) * Q t j := by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun u _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  refine Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ u : Fin n, ∑ t : Fin n, P i u * (ΦA X * ΦB Y) u t * Q t j := by
                  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
                  rw [← hout_pf u t X Y, hpf_entry u t X Y]
            _ = (P * (ΦA X * ΦB Y) * Q) i j := by
                  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  rw [Finset.sum_comm]
        rw [hLHS, hEx X Y, Matrix.mul_apply]
        by_cases hcond : i = a ∧ b = c' ∧ d = j
        · rcases hcond with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [X, Y, Matrix.single]
          · intro r _ hrb; simp [X, Y, Matrix.single, hrb.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          simp only [X, Y, Matrix.single, Matrix.of_apply]
          by_cases h1 : a = i ∧ b = r
          · by_cases h2 : c' = r ∧ d = j
            · exact absurd ⟨h1.1.symm, h1.2.trans h2.1.symm, h2.2⟩ hcond
            · simp [h2]
          · simp [h1] }

/-- **`[AFFINE-SHIFTED UNIVERSAL SEPARABLE POLAR-FORM BRIDGE]`:**
Extends Track 23's `separable_polarForm_span_tensor_rank_le` to arbitrary affine subspaces `V + s`! -/
theorem separable_polarForm_affine_tensor_rank_le {n h R : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (s : Fin (n * n + n * n) → ZMod 2)
    (hcodim : (n * n + n * n) - finrank (ZMod 2) V ≤ h)
    (G H : Fin R → V → ZMod 2)
    (hspan : ∀ w : Fin (n * n + n * n + C.mcSize), ∃ coeff : Fin R → ZMod 2,
      ∀ x y : V, polarForm (fun z : V => C.program.wireZ2 w (z.1 + s)) x y =
        ∑ r : Fin R, coeff r * (G r x * H r y)) :
    f2MMTensorRank (n - Nat.sqrt h) ≤ R := by
  let Vmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    V.comap (packMatPair n).toLinearMap
  have hVmat_dim : finrank (ZMod 2) Vmat = finrank (ZMod 2) V := by
    have heq : Vmat.map (packMatPair n).toLinearMap = V := by
      ext z; simp only [Submodule.mem_map, Vmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Vmat ≤ h := by rw [hVmat_dim]; exact hcodim
  obtain ⟨ΦA, ΦB, Λ, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Vmat hcodim_mat
  have hA_in : ∀ X, packMatPair n (ΦA X, 0) ∈ V := fun X => by
    have h : (ΦA X, (0 : Matrix (Fin n) (Fin n) (ZMod 2))) ∈ Vmat := by simpa [map_zero] using hMem X 0
    exact h
  have hB_in : ∀ Y, packMatPair n (Λ (ΦB Y), ΦB Y) ∈ V := fun Y => by
    have h : (Λ (ΦB Y), ΦB Y) ∈ Vmat := by simpa [map_zero] using hMem 0 Y
    exact h
  exact cross_polar_rect_tensor_rank_le_B C hcomp V s ΦA ΦB Λ P Q hA_in hB_in hEx
    (fun r X => G r ⟨packMatPair n (ΦA X, 0), hA_in X⟩)
    (fun r Y => H r ⟨packMatPair n (Λ (ΦB Y), ΦB Y), hB_in Y⟩)
    (fun w => by
      obtain ⟨coeff, hc⟩ := hspan w
      exact ⟨coeff, fun X Y => hc _ _⟩)

/-- Exact `A`-anchored square polarized extraction over EVERY field `K` (from transpose swap!). -/
theorem polarized_sharp_square_extraction_A {K : Type*} [Field K] {n h : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hcodim : (n * n + n * n) - finrank K V ≤ h) :
    let c := n - Nat.sqrt h
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ' : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, (ΦA X, Λ' (ΦA X)) ∈ V) ∧
      (∀ Y, ((0 : Matrix (Fin n) (Fin n) K), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  intro c
  let tswap : (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) ≃ₗ[K]
      (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
    { toFun := fun p => (p.2ᵀ, p.1ᵀ)
      invFun := fun p => (p.2ᵀ, p.1ᵀ)
      map_add' := fun _ _ => Prod.ext (Matrix.transpose_add _ _) (Matrix.transpose_add _ _)
      map_smul' := fun _ _ => Prod.ext (Matrix.transpose_smul _ _) (Matrix.transpose_smul _ _)
      left_inv := fun _ => Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _)
      right_inv := fun _ => Prod.ext (Matrix.transpose_transpose _) (Matrix.transpose_transpose _) }
  let V' := V.map tswap.toLinearMap
  have hcodim' : (n * n + n * n) - finrank K V' ≤ h := by
    rw [tswap.finrank_map_eq]; exact hcodim
  obtain ⟨ΨA, ΨB, Λ, P', Q', hMem', hEx'⟩ := polarized_sharp_square_extraction V' hcodim'
  let ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => (ΨB Xᵀ)ᵀ
      map_add' := fun _ _ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun _ _ => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  let ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => (ΨA Yᵀ)ᵀ
      map_add' := fun _ _ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun _ _ => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  let Λ' : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun A => (Λ Aᵀ)ᵀ
      map_add' := fun _ _ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun _ _ => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  refine ⟨ΦA, ΦB, Λ', Q'ᵀ, P'ᵀ, fun X => ?_, fun Y => ?_, fun X Y => ?_⟩
  · have h := hMem' 0 Xᵀ
    simp only [map_zero, zero_add] at h
    rcases h with ⟨p, hp, hpeq⟩
    have hp1 : p.2ᵀ = Λ (ΨB Xᵀ) := congrArg Prod.fst hpeq
    have hp2 : p.1ᵀ = ΨB Xᵀ := congrArg Prod.snd hpeq
    have hpeq' : p = (ΦA X, Λ' (ΦA X)) := Prod.ext
      (by calc p.1 = (p.1ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
            _ = (ΨB Xᵀ)ᵀ := by rw [hp2])
      (by calc p.2 = (p.2ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
            _ = (Λ (ΨB Xᵀ))ᵀ := by rw [hp1]
            _ = (Λ ((ΨB Xᵀ)ᵀ)ᵀ)ᵀ := by rw [Matrix.transpose_transpose])
    rwa [← hpeq']
  · have h := hMem' Yᵀ 0
    simp only [map_zero, add_zero] at h
    rcases h with ⟨p, hp, hpeq⟩
    have hp1 : p.2ᵀ = ΨA Yᵀ := congrArg Prod.fst hpeq
    have hp2 : p.1ᵀ = 0 := congrArg Prod.snd hpeq
    have hpeq' : p = (0, ΦB Y) := Prod.ext
      (by calc p.1 = (p.1ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
            _ = (0 : Matrix (Fin n) (Fin n) K)ᵀ := by rw [hp2]
            _ = 0 := Matrix.transpose_zero)
      (by calc p.2 = (p.2ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
            _ = (ΨA Yᵀ)ᵀ := by rw [hp1])
    rwa [← hpeq']
  · calc Q'ᵀ * (ΦA X * ΦB Y) * P'ᵀ
        = Q'ᵀ * ((ΨB Xᵀ)ᵀ * (ΨA Yᵀ)ᵀ) * P'ᵀ := rfl
      _ = (P' * (ΨA Yᵀ * ΨB Xᵀ) * Q')ᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (Yᵀ * Xᵀ)ᵀ := by rw [hEx' Yᵀ Xᵀ]
      _ = X * Y := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

end CosetDicksonAndBridges

/-! ## Section 2: Front A — End-to-End `d_mix` Sharpening, Arbitrary-Degree `Pure_B` Preprocessing, & Explicit `≥ n²` Separation Circuit -/

section FrontADMix

open Module

lemma mixedCubicSpanDimB_le_cubicSpanDim {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    mixedCubicSpanDimB P ≤ cubicSpanDim P := by
  let V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2) := ⊤
  let S2 := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := degLeSubmodule V 2) (fun x : V => P.wireZ2 i x.1))
  let SB := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1))
  let qmap : ((V → ZMod 2) ⧸ degLeSubmodule V 2) →ₗ[ZMod 2] ((V → ZMod 2) ⧸ deg2PureBSubmodule V) :=
    Submodule.mapQ (degLeSubmodule V 2) (deg2PureBSubmodule V) LinearMap.id
      (fun f hf => Submodule.mem_sup_left hf)
  have hmap_eq : S2.map qmap = SB := by
    dsimp only [S2, SB]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  change finrank (ZMod 2) SB ≤ finrank (ZMod 2) S2
  rw [← hmap_eq]
  exact Submodule.finrank_map_le qmap S2

lemma d_mix_le_cubicSpanDim {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    d_mix P ≤ cubicSpanDim P :=
  le_trans (Nat.min_le_left _ _) (mixedCubicSpanDimB_le_cubicSpanDim P)

lemma mixedCubicSpanDimOnB_strict_drop_span {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
    (f : V → ZMod 2)
    (hmem : Submodule.Quotient.mk (p := deg2PureBSubmodule V) f ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) =>
          Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1)))
    (hnot : f ∉ deg2PureBSubmodule V)
    (hyes : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ deg2PureBSubmodule V₁) :
    mixedCubicSpanDimOnB P V₁ + 1 ≤ mixedCubicSpanDimOnB P V := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1))
  let S_V₁ := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureBSubmodule V₁) (fun x : V₁ => P.wireZ2 i x.1))
  let res : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun g x => g (Submodule.inclusion hle x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_le : deg2PureBSubmodule V ≤ (deg2PureBSubmodule V₁).comap res := by
    intro g hg
    rcases Submodule.mem_sup.mp hg with ⟨g1, hg1, g2, ⟨h2, hg2⟩, rfl⟩
    refine Submodule.add_mem _ (Submodule.mem_sup_left (isDegLe_comp_linear (Submodule.inclusion hle) hg1))
      (Submodule.mem_sup_right ⟨h2, fun x => hg2 (Submodule.inclusion hle x)⟩)
  let qmap : ((V → ZMod 2) ⧸ deg2PureBSubmodule V) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ deg2PureBSubmodule V₁) :=
    Submodule.mapQ (deg2PureBSubmodule V) (deg2PureBSubmodule V₁) res hres_le
  have hmap_eq : S_V.map qmap = S_V₁ := by
    dsimp only [S_V, S_V₁]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  let φ : S_V →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ deg2PureBSubmodule V₁) := qmap.comp S_V.subtype
  have hrg : LinearMap.range φ = S_V₁ := by
    rw [← hmap_eq]; ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  let qf : S_V := ⟨Submodule.Quotient.mk (p := deg2PureBSubmodule V) f, hmem⟩
  have hqf_ne : qf ≠ 0 := by
    intro h0
    have hval : Submodule.Quotient.mk (p := deg2PureBSubmodule V) f = 0 := congrArg Subtype.val h0
    rw [Submodule.Quotient.mk_eq_zero] at hval
    exact hnot hval
  have hqf_ker : qf ∈ LinearMap.ker φ := by
    change qmap (Submodule.Quotient.mk (p := deg2PureBSubmodule V) f) = 0
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hyes
  have hker_pos : 1 ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
    have hne_bot : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; rw [hbot] at hqf_ker; exact hqf_ne hqf_ker
    have h0 : finrank (ZMod 2) (LinearMap.ker φ) ≠ 0 := fun hz =>
      hne_bot (Submodule.finrank_eq_zero.mp hz)
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg] at hrn
  change finrank (ZMod 2) S_V₁ + 1 ≤ finrank (ZMod 2) S_V
  omega

lemma mixedCubicSpanDimOnA_strict_drop_span {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
    (f : V → ZMod 2)
    (hmem : Submodule.Quotient.mk (p := deg2PureASubmodule V) f ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) =>
          Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1)))
    (hnot : f ∉ deg2PureASubmodule V)
    (hyes : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ deg2PureASubmodule V₁) :
    mixedCubicSpanDimOnA P V₁ + 1 ≤ mixedCubicSpanDimOnA P V := by
  let S_V := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1))
  let S_V₁ := Submodule.span (ZMod 2)
    (Set.range fun i : Fin (n * n + n * n + m) =>
      Submodule.Quotient.mk (p := deg2PureASubmodule V₁) (fun x : V₁ => P.wireZ2 i x.1))
  let res : (V → ZMod 2) →ₗ[ZMod 2] (V₁ → ZMod 2) :=
    { toFun := fun g x => g (Submodule.inclusion hle x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_le : deg2PureASubmodule V ≤ (deg2PureASubmodule V₁).comap res := by
    intro g hg
    rcases Submodule.mem_sup.mp hg with ⟨g1, hg1, g2, ⟨h2, hg2⟩, rfl⟩
    refine Submodule.add_mem _ (Submodule.mem_sup_left (isDegLe_comp_linear (Submodule.inclusion hle) hg1))
      (Submodule.mem_sup_right ⟨h2, fun x => hg2 (Submodule.inclusion hle x)⟩)
  let qmap : ((V → ZMod 2) ⧸ deg2PureASubmodule V) →ₗ[ZMod 2]
      ((V₁ → ZMod 2) ⧸ deg2PureASubmodule V₁) :=
    Submodule.mapQ (deg2PureASubmodule V) (deg2PureASubmodule V₁) res hres_le
  have hmap_eq : S_V.map qmap = S_V₁ := by
    dsimp only [S_V, S_V₁]
    rw [Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  let φ : S_V →ₗ[ZMod 2] ((V₁ → ZMod 2) ⧸ deg2PureASubmodule V₁) := qmap.comp S_V.subtype
  have hrg : LinearMap.range φ = S_V₁ := by
    rw [← hmap_eq]; ext y; simp [φ, LinearMap.mem_range, Submodule.mem_map]
  let qf : S_V := ⟨Submodule.Quotient.mk (p := deg2PureASubmodule V) f, hmem⟩
  have hqf_ne : qf ≠ 0 := by
    intro h0
    have hval : Submodule.Quotient.mk (p := deg2PureASubmodule V) f = 0 := congrArg Subtype.val h0
    rw [Submodule.Quotient.mk_eq_zero] at hval
    exact hnot hval
  have hqf_ker : qf ∈ LinearMap.ker φ := by
    change qmap (Submodule.Quotient.mk (p := deg2PureASubmodule V) f) = 0
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hyes
  have hker_pos : 1 ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
    have hne_bot : LinearMap.ker φ ≠ ⊥ := by
      intro hbot; rw [hbot] at hqf_ker; exact hqf_ne hqf_ker
    have h0 : finrank (ZMod 2) (LinearMap.ker φ) ≠ 0 := fun hz =>
      hne_bot (Submodule.finrank_eq_zero.mp hz)
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrg] at hrn
  change finrank (ZMod 2) S_V₁ + 1 ≤ finrank (ZMod 2) S_V
  omega

lemma affine_wire_comb_mem_mixedQuotB_span {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (c : ZMod 2) (coeff : Fin (n * n + n * n + m) → ZMod 2) :
    Submodule.Quotient.mk (p := deg2PureBSubmodule V)
        (fun x : V => c + ∑ j : Fin (n * n + n * n + m), coeff j * P.wireZ2 j x.1) ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) =>
          Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1)) := by
  have hsplit : (fun x : V => c + ∑ j : Fin (n * n + n * n + m), coeff j * P.wireZ2 j x.1) =
      (fun _ : V => c) + ∑ j : Fin (n * n + n * n + m), coeff j • (fun x : V => P.wireZ2 j x.1) := by
    funext x; simp [Finset.sum_apply, smul_eq_mul]
  rw [hsplit, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun _ : V => c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left (isDegLe_const 2 c))
  rw [hc0, zero_add]
  change (deg2PureBSubmodule V).mkQ (∑ j, coeff j • (fun x : V => P.wireZ2 j x.1)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma affine_wire_comb_mem_mixedQuotA_span {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (c : ZMod 2) (coeff : Fin (n * n + n * n + m) → ZMod 2) :
    Submodule.Quotient.mk (p := deg2PureASubmodule V)
        (fun x : V => c + ∑ j : Fin (n * n + n * n + m), coeff j * P.wireZ2 j x.1) ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (n * n + n * n + m) =>
          Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1)) := by
  have hsplit : (fun x : V => c + ∑ j : Fin (n * n + n * n + m), coeff j * P.wireZ2 j x.1) =
      (fun _ : V => c) + ∑ j : Fin (n * n + n * n + m), coeff j • (fun x : V => P.wireZ2 j x.1) := by
    funext x; simp [Finset.sum_apply, smul_eq_mul]
  rw [hsplit, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun _ : V => c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left (isDegLe_const 2 c))
  rw [hc0, zero_add]
  change (deg2PureASubmodule V).mkQ (∑ j, coeff j • (fun x : V => P.wireZ2 j x.1)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma isDegLe_restrict_fast {N d : ℕ}
    {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V)
    (g : (Fin N → ZMod 2) → ZMod 2) (hg : IsDegLe d (fun x : V => g x.1)) :
    IsDegLe d (fun x : V₁ => g x.1) := fun dirs x => by
  have h := f2DerivIter_comp_linear (Submodule.inclusion hle) dirs (fun y : V => g y.1) x
  change f2DerivIter dirs (fun z : V₁ => g (Submodule.inclusion hle z).1) x = 0
  rw [h]; exact hg _ _

lemma isDeg3OrPureBPrepOn_restrict {n m : ℕ} {P : MCProgram (n * n + n * n) m}
    {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
    (h : IsDeg3OrPureBPrepOn P V) : IsDeg3OrPureBPrepOn P V₁ := by
  intro g
  rcases h g with ⟨hB, heq⟩ | ⟨u, v, huv, hu1, ⟨hB, hvB⟩⟩ | ⟨L₁, L₂, hgate, hw3, hu3, hv3⟩
  · exact Or.inl ⟨hB, fun x => heq (Submodule.inclusion hle x)⟩
  · exact Or.inr (Or.inl ⟨fun x => u (Submodule.inclusion hle x), fun x => v (Submodule.inclusion hle x),
      fun x => huv (Submodule.inclusion hle x),
      isDegLe_comp_linear (Submodule.inclusion hle) hu1,
      ⟨hB, fun x => hvB (Submodule.inclusion hle x)⟩⟩)
  · refine Or.inr (Or.inr ⟨L₁, L₂, fun x => hgate (Submodule.inclusion hle x), ?_, ?_, ?_⟩)
    · exact isDegLe_restrict_fast hle (fun z => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z) hw3
    · exact isDegLe_restrict_fast hle
        (fun z => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z) hu3
    · exact isDegLe_restrict_fast hle
        (fun z => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z) hv3

lemma isDeg3OrPureAPrepOn_restrict {n m : ℕ} {P : MCProgram (n * n + n * n) m}
    {V₁ V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)} (hle : V₁ ≤ V)
    (h : IsDeg3OrPureAPrepOn P V) : IsDeg3OrPureAPrepOn P V₁ := by
  intro g
  rcases h g with ⟨hA, heq⟩ | ⟨u, v, huv, hu1, ⟨hA, hvA⟩⟩ | ⟨L₁, L₂, hgate, hw3, hu3, hv3⟩
  · exact Or.inl ⟨hA, fun x => heq (Submodule.inclusion hle x)⟩
  · exact Or.inr (Or.inl ⟨fun x => u (Submodule.inclusion hle x), fun x => v (Submodule.inclusion hle x),
      fun x => huv (Submodule.inclusion hle x),
      isDegLe_comp_linear (Submodule.inclusion hle) hu1,
      ⟨hA, fun x => hvA (Submodule.inclusion hle x)⟩⟩)
  · refine Or.inr (Or.inr ⟨L₁, L₂, fun x => hgate (Submodule.inclusion hle x), ?_, ?_, ?_⟩)
    · exact isDegLe_restrict_fast hle (fun z => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ z) hw3
    · exact isDegLe_restrict_fast hle
        (fun z => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z) hu3
    · exact isDegLe_restrict_fast hle
        (fun z => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z) hv3

lemma isDeg3OrPureBPrep_of_isDegLeProgram {n m : ℕ} {P : MCProgram (n * n + n * n) m}
    (hdeg3 : IsDegLeProgram 3 P) : IsDeg3OrPureBPrep P := by
  intro g
  obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g.1 g.isLt
  have hall : ∀ i : Fin (n * n + n * n + m),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => P.wireZ2 i x.1) :=
    fun i => isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)).subtype (hdeg3 i)
  refine Or.inr (Or.inr ⟨L₁, L₂, fun x => hgate x.1, hall ⟨n * n + n * n + g.1, by omega⟩, ?_, ?_⟩)
  · exact isDegLe_affine_wire_comb P ⊤ (boolToZ2 L₁.const) (n * n + n * n + g.1) (by omega)
      (fun j => boolToZ2 (L₁.mask j)) (fun j => hall ⟨j.1, by omega⟩)
  · exact isDegLe_affine_wire_comb P ⊤ (boolToZ2 L₂.const) (n * n + n * n + g.1) (by omega)
      (fun j => boolToZ2 (L₂.mask j)) (fun j => hall ⟨j.1, by omega⟩)

lemma isDeg3OrPureAPrep_of_isDegLeProgram {n m : ℕ} {P : MCProgram (n * n + n * n) m}
    (hdeg3 : IsDegLeProgram 3 P) : IsDeg3OrPureAPrep P := by
  intro g
  obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g.1 g.isLt
  have hall : ∀ i : Fin (n * n + n * n + m),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => P.wireZ2 i x.1) :=
    fun i => isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)).subtype (hdeg3 i)
  refine Or.inr (Or.inr ⟨L₁, L₂, fun x => hgate x.1, hall ⟨n * n + n * n + g.1, by omega⟩, ?_, ?_⟩)
  · exact isDegLe_affine_wire_comb P ⊤ (boolToZ2 L₁.const) (n * n + n * n + g.1) (by omega)
      (fun j => boolToZ2 (L₁.mask j)) (fun j => hall ⟨j.1, by omega⟩)
  · exact isDegLe_affine_wire_comb P ⊤ (boolToZ2 L₂.const) (n * n + n * n + g.1) (by omega)
      (fun j => boolToZ2 (L₂.mask j)) (fun j => hall ⟨j.1, by omega⟩)

/-- Helper: pad a rank-`≤ 2` (or `≤ 1`) separable cross-polar decomposition to `Fin 3150`. -/
private lemma pad_separable_to_3150 {α β : Type*} {k : ℕ} (hk : k ≤ 3150)
    (u : Fin k → α → ZMod 2) (v : Fin k → β → ZMod 2) :
    ∃ (G : Fin 3150 → α → ZMod 2) (H : Fin 3150 → β → ZMod 2),
      ∀ x y, ∑ r : Fin 3150, G r x * H r y = ∑ j : Fin k, u j x * v j y := by
  let G : Fin 3150 → α → ZMod 2 := fun r x => if h : r.1 < k then u ⟨r.1, h⟩ x else 0
  let H : Fin 3150 → β → ZMod 2 := fun r y => if h : r.1 < k then v ⟨r.1, h⟩ y else 0
  refine ⟨G, H, fun x y => ?_⟩
  calc ∑ r : Fin 3150, G r x * H r y
      = ∑ r ∈ Finset.univ.filter (fun r : Fin 3150 => r.1 < k), G r x * H r y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp [G, hr]
    _ = ∑ j : Fin k, u j x * v j y := by
        refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _; exact ⟨⟨j.1, lt_of_lt_of_le j.isLt hk⟩, by simp [j.isLt], Fin.ext rfl⟩
        · intro r hr; have hlt : r.1 < k := (Finset.mem_filter.mp hr).2; simp [G, H, hlt]

/-- **`[COSET DICKSON ONE-CUT PEELING — B-ANCHORED]`:**
On ANY subspace `V ≤ 𝔽₂^{2n²}` where `IsDeg3OrPureBPrepOn P V` holds, there exists `W ≤ V` with
`finrank V - finrank W ≤ mixedCubicSpanDimOnB P V` such that for ANY `B`-anchored coupled split
`(W_A, W_B, Λ)` of `W`, EVERY wire's cross-polar form on `W_A × W_B` lies in a `3150 * m`-dimensional
separable span! -/
theorem deg3_pureB_coset_dickson_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnB P V = k →
      IsDeg3OrPureBPrepOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          finrank (ZMod 2) W_A + finrank (ZMod 2) W_B = finrank (ZMod 2) W →
          (hWA : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W) →
          (hWB : ∀ B ∈ W_B, packMatPair n (Λ B, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A → ZMod 2) (H : Fin (3150 * m) → W_B → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk hprep
      by_cases hcut : ∃ V₁ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2), V₁ ≤ V ∧
          finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
          mixedCubicSpanDimOnB P V₁ + 1 ≤ mixedCubicSpanDimOnB P V
      · obtain ⟨V₁, hle1, hcodim1, hdrop⟩ := hcut
        obtain ⟨W, hleW, hcodimW, hsplit⟩ :=
          ih (mixedCubicSpanDimOnB P V₁) (by omega) V₁ rfl (isDeg3OrPureBPrepOn_restrict hle1 hprep)
        have hV1_le : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hle1
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hle1, by omega, hsplit⟩
      · -- No 1-cut drops `mixedCubicSpanDimOnB`: assemble `3150 * m` cross-polar factors on `V`!
        refine ⟨V, le_refl V, by omega, ?_⟩
        intro W_A W_B Λ hsum hWA hWB
        classical
        set d := finrank (ZMod 2) V
        let eV : V ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
        let N := n * n + n * n
        -- For every gate `g : Fin m`, produce either a direct rank-≤ 3150 cross-polar decomposition
        -- (for `Pure_B` or `Aff · Pure_B`) OR a shifted fiber `(u + a)(v + b)` with rank ≤ 3150!
        have hgate_choice : ∀ g : Fin m,
            (∃ (Gg : Fin 3150 → W_A → ZMod 2) (Hg : Fin 3150 → W_B → ZMod 2),
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B) ∨
            (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2)
              (Gg : Fin 3150 → W_A → ZMod 2) (Hg : Fin 3150 → W_B → ZMod 2),
              (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
              (∀ (A : W_A) (B : W_B),
                polarForm (fun z : V =>
                  ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                  ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B)) := by
          intro g
          rcases hprep g with hpureB | ⟨u, v, huv, hu1, hvB⟩ | ⟨L₁, L₂, hgate, hw3, hu3, hv3⟩
          · left
            refine ⟨fun _ _ => 0, fun _ _ => 0, fun A B => ?_⟩
            rw [pureB_cross_polar_zero V Λ hpureB (hWA A.1 A.2) (hWB B.1 B.2)]
            simp
          · left
            obtain ⟨G1, H1, hGH1⟩ := aff_mul_pureB_cross_polar_rank_le_one V W_A W_B Λ hWA hWB hu1 hvB
            obtain ⟨Gg, Hg, hpad⟩ := pad_separable_to_3150 (by omega : 1 ≤ 3150) (fun _ => G1) (fun _ => H1)
            refine ⟨Gg, Hg, fun A B => ?_⟩
            have hfn : (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) = fun z => u z * v z :=
              funext huv
            rw [hfn, hGH1 A B, hpad A B]; simp
          · right
            let u : V → ZMod 2 := fun z =>
              boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let v : V → ZMod 2 := fun z =>
              boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            obtain ⟨a, b, hwt'⟩ := exists_quarter_weight_fiber (fun t => u (eV.symm t)) (fun t => v (eV.symm t))
            let f : V → ZMod 2 := fun z => (u z + a) * (v z + b)
            let f' : (Fin d → ZMod 2) → ZMod 2 := fun t => (u (eV.symm t) + a) * (v (eV.symm t) + b)
            have hf_eq_f' : ∀ z : V, f z = f' (eV z) := fun z => by
              change (u z + a) * (v z + b) = (u (eV.symm (eV z)) + a) * (v (eV.symm (eV z)) + b)
              rw [eV.symm_apply_apply]
            have hwt_V : 4 * wtZ2 f ≤ Fintype.card V := by
              have hcard_eq : Fintype.card V = 2 ^ d := by
                rw [Fintype.card_congr eV.toEquiv, card_fin_fun_zmod2]
              have hwt_eq : wtZ2 f = wtZ2 f' := by
                unfold wtZ2
                refine Finset.card_bij (fun z _ => eV z) ?_ ?_ ?_
                · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                  rwa [← hf_eq_f' z]
                · intro z₁ _ z₂ _ h; exact eV.injective h
                · intro t ht; refine ⟨eV.symm t, ?_, eV.apply_symm_apply t⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                  rw [hf_eq_f', eV.apply_symm_apply]; exact ht
              rw [hwt_eq, hcard_eq]; exact hwt'
            by_cases hf_in : f ∈ deg2PureBSubmodule V
            · -- Coset Dickson gives cross-polar rank ≤ 2 ≤ 3150 with ZERO cuts!
              obtain ⟨G2, H2, hGH2⟩ := coset_dickson_coupled_B V W_A W_B Λ hsum hWA hWB hf_in hwt_V
              obtain ⟨Gg, Hg, hpad⟩ := pad_separable_to_3150 (by omega : 2 ≤ 3150) G2 H2
              exact ⟨L₁, L₂, a, b, Gg, Hg, hgate, fun A B => by rw [hpad A B, ← hGH2 A B]⟩
            · -- `f ∉ Deg_≤2 + Pure_B`: `f'` is `IsDegLe 3` + quarter-weight -> apply `rm3_quarter_weight_dichotomy`!
              have hf_expand : ∀ z : V, f z = P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := fun z => by
                change (u z + a) * (v z + b) = _
                rw [hgate z]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
              have hf_deg3 : IsDegLe 3 f := by
                have hfn : f = fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b :=
                  funext hf_expand
                rw [hfn]
                exact isDegLe_add_fun (isDegLe_add_fun (isDegLe_add_fun hw3
                  (isDegLe_smul b hu3)) (isDegLe_smul a hv3)) (isDegLe_const 3 (a * b))
              have hf'_deg3 : IsDegLe 3 f' := fun dirs x => by
                have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
                change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
                rw [h]; exact hf_deg3 _ _
              rcases rm3_quarter_weight_dichotomy hf'_deg3 hwt' with ⟨L', hL'⟩ | ⟨G', H', hGH'⟩
              · -- Contradicts `hcut`!
                exfalso; apply hcut
                let L_V : V →ₗ[ZMod 2] ZMod 2 := L'.comp eV.toLinearMap
                let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L_V).map V.subtype
                have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
                have hcodim1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
                  have hdim_eq : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L_V) :=
                    Submodule.finrank_map_subtype_eq V (LinearMap.ker L_V)
                  have hrn := LinearMap.finrank_range_add_finrank_ker L_V
                  have hrg_le : finrank (ZMod 2) (LinearMap.range L_V) ≤ 1 := by
                    have := Submodule.finrank_le (LinearMap.range L_V)
                    rwa [Module.finrank_self] at this
                  omega
                have hf_on_V1 : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ deg2PureBSubmodule V₁ := by
                  refine Submodule.mem_sup_left ?_
                  let φ : V₁ →ₗ[ZMod 2] LinearMap.ker L' :=
                    { toFun := fun x => ⟨eV (Submodule.inclusion hle x), by
                        rcases x.2 with ⟨z, hz, hzx⟩
                        have hzeq : Submodule.inclusion hle x = z := Subtype.ext hzx.symm
                        rw [hzeq]; exact hz⟩
                      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
                      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
                  intro dirs x
                  have hfun : (fun z : V₁ => f (Submodule.inclusion hle z)) =
                      fun z => (fun y : LinearMap.ker L' => f' y.1) (φ z) := by
                    funext z; exact hf_eq_f' (Submodule.inclusion hle z)
                  rw [hfun, f2DerivIter_comp_linear φ dirs (fun y : LinearMap.ker L' => f' y.1) x]
                  exact hL' _ _
                have hf_mem : Submodule.Quotient.mk (p := deg2PureBSubmodule V) f ∈
                    Submodule.span (ZMod 2)
                      (Set.range fun i : Fin (N + m) =>
                        Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1)) := by
                  let c0 : ZMod 2 := b * boolToZ2 L₁.const + a * boolToZ2 L₂.const + a * b
                  let coeff : Fin (N + m) → ZMod 2 := fun i =>
                    (if i.1 = N + g.1 then (1 : ZMod 2) else 0) +
                    (if h : i.1 < N + g.1 then b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0)
                  have hcomb : f = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 := by
                    funext z; rw [hf_expand z]
                    have hsum_split : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                        P.wireZ2 ⟨N + g.1, by omega⟩ z.1 +
                        (b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                         a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := by
                      have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                          (∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1) +
                          (∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                            b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1) := by
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
                      rw [h1]
                      have hleft : ∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                          P.wireZ2 ⟨N + g.1, by omega⟩ z.1 := by
                        have heq : ∀ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                            if i = ⟨N + g.1, by omega⟩ then P.wireZ2 i z.1 else 0 := fun i => by
                          by_cases hi : i = ⟨N + g.1, by omega⟩
                          · subst hi; simp
                          · have hne : i.1 ≠ N + g.1 := fun h => hi (Fin.ext h); simp [hi, hne]
                        simp_rw [heq]; simp
                      have hright : ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                            b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 =
                          b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                          a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                        calc ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                                b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1
                            = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g.1),
                                (if h : i.1 < N + g.1 then
                                  b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 := by
                              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
                          _ = ∑ j : Fin (N + g.1),
                                (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                              refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                              · intro _ _; exact Finset.mem_univ _
                              · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                              · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                              · intro i hi; have hlt : i.1 < N + g.1 := (Finset.mem_filter.mp hi).2; simp [hlt]
                          _ = b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                              a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                              refine Finset.sum_congr rfl fun j _ => by ring
                      rw [hleft, hright]
                    rw [hsum_split]; dsimp only [c0, u, v]; ring
                  rw [hcomb]; exact affine_wire_comb_mem_mixedQuotB_span P V c0 coeff
                exact ⟨V₁, hle, hcodim1, mixedCubicSpanDimOnB_strict_drop_span P hle f hf_mem hf_in hf_on_V1⟩
              · refine ⟨L₁, L₂, a, b,
                  fun r A => G' r (eV ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩),
                  fun r B => H' r (eV ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩),
                  hgate, fun A B => ?_⟩
                have hpf : polarForm f ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                    ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                    polarForm f' (eV ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩)
                      (eV ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩) := by
                  simp only [polarForm, hf_eq_f', map_add, map_zero]
                change polarForm f _ _ = _
                rw [hpf, hGH']
        -- Extract uniform `(Gg, Hg)` per gate `g : Fin m` and pack into `Fin (3150 * m)`!
        have hgate_pack : ∀ g : Fin m,
            ∃ (Gg : Fin 3150 → W_A → ZMod 2) (Hg : Fin 3150 → W_B → ZMod 2),
              (∀ (A : W_A) (B : W_B),
                polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B) ∨
              (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2),
                (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                  (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                  (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
                (∀ (A : W_A) (B : W_B),
                  polarForm (fun z : V =>
                    ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                    ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
                    ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                    ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                  ∑ q : Fin 3150, Gg q A * Hg q B)) := fun g => by
          rcases hgate_choice g with ⟨Gg, Hg, hdir⟩ | ⟨L₁, L₂, a, b, Gg, Hg, hgt, hpf⟩
          · exact ⟨Gg, Hg, Or.inl hdir⟩
          · exact ⟨Gg, Hg, Or.inr ⟨L₁, L₂, a, b, hgt, hpf⟩⟩
        choose Gg Hg hspec using hgate_pack
        let eIdx : Fin 3150 × Fin m ≃ Fin (3150 * m) := finProdFinEquiv
        let G : Fin (3150 * m) → W_A → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
        let H : Fin (3150 * m) → W_B → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
        refine ⟨G, H, ?_⟩
        -- Strong induction on wire index `idx < N + m`!
        have hwire_span : ∀ idx : ℕ, (hidx : idx < N + m) →
            ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
          intro idx
          induction idx using Nat.strong_induction_on with
          | ind idx ih_w =>
              intro hidx
              by_cases hin : idx < N
              · refine ⟨fun _ => 0, fun A B => ?_⟩
                have hlin : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z => (coordLin ⟨idx, hin⟩).comp V.subtype z := by
                  funext z; exact mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
                rw [hlin, polarForm_linear]; simp
              · let g : Fin m := ⟨idx - N, by omega⟩
                have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
                let c_f : Fin (3150 * m) → ZMod 2 := fun r => if (eIdx.symm r).2 = g then 1 else 0
                have hcf_sum : ∀ (A : W_A) (B : W_B),
                    ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
                  intro A B
                  rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
                  calc ∑ q : Fin 3150, ∑ g' : Fin m,
                          c_f (eIdx (q, g')) * (G (eIdx (q, g')) A * H (eIdx (q, g')) B)
                      = ∑ q : Fin 3150, ∑ g' : Fin m,
                          (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q A * Hg g' q B) :=
                        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g' _ => by simp [c_f, G, H]
                    _ = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
                        refine Finset.sum_congr rfl fun q _ => ?_
                        have : ∀ g' : Fin m, (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q A * Hg g' q B) =
                            if g' = g then Gg g' q A * Hg g' q B else 0 := fun g' => by split_ifs <;> simp
                        simp_rw [this]; simp
                rcases hspec g with hdir | ⟨L₁, L₂, a, b, hgt, hpf⟩
                · refine ⟨c_f, fun A B => ?_⟩
                  have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                  rw [hidx_eq, hdir A B, ← hcf_sum A B]
                · have hprev : ∀ j : Fin (N + g.1), ∃ c : Fin (3150 * m) → ZMod 2,
                      ∀ (A : W_A) (B : W_B),
                        polarForm (fun z : V => P.wireZ2 ⟨j.1, by omega⟩ z.1)
                          ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                          ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                        ∑ r : Fin (3150 * m), c r * (G r A * H r B) := fun j =>
                    ih_w j.1 (by omega) (by omega)
                  choose cprev hcprev using hprev
                  let c_u : Fin (3150 * m) → ZMod 2 := fun r =>
                    ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * cprev j r
                  let c_v : Fin (3150 * m) → ZMod 2 := fun r =>
                    ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * cprev j r
                  refine ⟨fun r => c_f r + b * c_u r + a * c_v r, fun A B => ?_⟩
                  let pA : V := ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  let pB : V := ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩
                  let u_g : V → ZMod 2 := fun z =>
                    boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                  let v_g : V → ZMod 2 := fun z =>
                    boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                  let f_g : V → ZMod 2 := fun z => (u_g z + a) * (v_g z + b)
                  have hpf_u : polarForm u_g pA pB = ∑ r : Fin (3150 * m), c_u r * (G r A * H r B) := by
                    have hsp : u_g = (fun _ : V => boolToZ2 L₁.const) +
                        (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                    rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                    calc ∑ j : Fin (N + g.1),
                            polarForm (fun z : V => boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) pA pB
                        = ∑ j : Fin (N + g.1),
                            boolToZ2 (L₁.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                          Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                      _ = ∑ r : Fin (3150 * m), c_u r * (G r A * H r B) := by
                          dsimp only [c_u]; simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
                  have hpf_v : polarForm v_g pA pB = ∑ r : Fin (3150 * m), c_v r * (G r A * H r B) := by
                    have hsp : v_g = (fun _ : V => boolToZ2 L₂.const) +
                        (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                    rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                    calc ∑ j : Fin (N + g.1),
                            polarForm (fun z : V => boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) pA pB
                        = ∑ j : Fin (N + g.1),
                            boolToZ2 (L₂.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                          Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                      _ = ∑ r : Fin (3150 * m), c_v r * (G r A * H r B) := by
                          dsimp only [c_v]; simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
                  have hpf_f : polarForm f_g pA pB = ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) := by
                    rw [hcf_sum A B]; exact hpf A B
                  have hw_eq : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                      fun z : V => f_g z + b * u_g z + a * v_g z + a * b := by
                    funext z
                    have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                    rw [hidx_eq, hgt z]
                    dsimp only [f_g, u_g, v_g]
                    have hmul : (u_g z + a) * (v_g z + b) = u_g z * v_g z + b * u_g z + a * v_g z + a * b := by ring
                    rw [hmul]
                    calc u_g z * v_g z
                        = u_g z * v_g z + (b * u_g z + b * u_g z) + (a * v_g z + a * v_g z) + (a * b + a * b) := by
                          simp [zmod2_add_self]
                      _ = _ := by ring
                  rw [hw_eq]
                  have hsp1 : (fun z : V => f_g z + b * u_g z + a * v_g z + a * b) =
                      ((f_g + fun z => b * u_g z) + fun z => a * v_g z) + fun _ => a * b := rfl
                  rw [hsp1, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
                    polarForm_smul_fn, polarForm_smul_fn, hpf_f, hpf_u, hpf_v]
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ => by ring
        exact fun w => hwire_span w.1 w.2

/-- Symmetric `A`-anchored Coset Dickson one-cut peeling (`deg3_pureA_coset_dickson_peeling`). -/
theorem deg3_pureA_coset_dickson_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnA P V = k →
      IsDeg3OrPureAPrepOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A' W_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          finrank (ZMod 2) W_A' + finrank (ZMod 2) W_B' = finrank (ZMod 2) W →
          (hWA' : ∀ A ∈ W_A', packMatPair n (A, Λ' A) ∈ W) →
          (hWB' : ∀ B ∈ W_B', packMatPair n (0, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A' → ZMod 2) (H : Fin (3150 * m) → W_B' → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A') (B : W_B'),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk hprep
      by_cases hcut : ∃ V₁ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2), V₁ ≤ V ∧
          finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
          mixedCubicSpanDimOnA P V₁ + 1 ≤ mixedCubicSpanDimOnA P V
      · obtain ⟨V₁, hle1, hcodim1, hdrop⟩ := hcut
        obtain ⟨W, hleW, hcodimW, hsplit⟩ :=
          ih (mixedCubicSpanDimOnA P V₁) (by omega) V₁ rfl (isDeg3OrPureAPrepOn_restrict hle1 hprep)
        have hV1_le : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hle1
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hle1, by omega, hsplit⟩
      · refine ⟨V, le_refl V, by omega, ?_⟩
        intro W_A' W_B' Λ' hsum hWA' hWB'
        classical
        set d := finrank (ZMod 2) V
        let eV : V ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
        let N := n * n + n * n
        have hgate_choice : ∀ g : Fin m,
            (∃ (Gg : Fin 3150 → W_A' → ZMod 2) (Hg : Fin 3150 → W_B' → ZMod 2),
              ∀ (A : W_A') (B : W_B'),
                polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B) ∨
            (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2)
              (Gg : Fin 3150 → W_A' → ZMod 2) (Hg : Fin 3150 → W_B' → ZMod 2),
              (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
              (∀ (A : W_A') (B : W_B'),
                polarForm (fun z : V =>
                  ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                  ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B)) := by
          intro g
          rcases hprep g with hpureA | ⟨u, v, huv, hu1, hvA⟩ | ⟨L₁, L₂, hgate, hw3, hu3, hv3⟩
          · left
            refine ⟨fun _ _ => 0, fun _ _ => 0, fun A B => ?_⟩
            rw [pureA_cross_polar_zero V Λ' hpureA (hWA' A.1 A.2) (hWB' B.1 B.2)]
            simp
          · left
            obtain ⟨G1, H1, hGH1⟩ := aff_mul_pureA_cross_polar_rank_le_one V W_A' W_B' Λ' hWA' hWB' hu1 hvA
            obtain ⟨Gg, Hg, hpad⟩ := pad_separable_to_3150 (by omega : 1 ≤ 3150) (fun _ => G1) (fun _ => H1)
            refine ⟨Gg, Hg, fun A B => ?_⟩
            have hfn : (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1) = fun z => u z * v z :=
              funext huv
            rw [hfn, hGH1 A B, hpad A B]; simp
          · right
            let u : V → ZMod 2 := fun z =>
              boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            let v : V → ZMod 2 := fun z =>
              boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
            obtain ⟨a, b, hwt'⟩ := exists_quarter_weight_fiber (fun t => u (eV.symm t)) (fun t => v (eV.symm t))
            let f : V → ZMod 2 := fun z => (u z + a) * (v z + b)
            let f' : (Fin d → ZMod 2) → ZMod 2 := fun t => (u (eV.symm t) + a) * (v (eV.symm t) + b)
            have hf_eq_f' : ∀ z : V, f z = f' (eV z) := fun z => by
              change (u z + a) * (v z + b) = (u (eV.symm (eV z)) + a) * (v (eV.symm (eV z)) + b)
              rw [eV.symm_apply_apply]
            have hwt_V : 4 * wtZ2 f ≤ Fintype.card V := by
              have hcard_eq : Fintype.card V = 2 ^ d := by
                rw [Fintype.card_congr eV.toEquiv, card_fin_fun_zmod2]
              have hwt_eq : wtZ2 f = wtZ2 f' := by
                unfold wtZ2
                refine Finset.card_bij (fun z _ => eV z) ?_ ?_ ?_
                · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                  rwa [← hf_eq_f' z]
                · intro z₁ _ z₂ _ h; exact eV.injective h
                · intro t ht; refine ⟨eV.symm t, ?_, eV.apply_symm_apply t⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
                  rw [hf_eq_f', eV.apply_symm_apply]; exact ht
              rw [hwt_eq, hcard_eq]; exact hwt'
            by_cases hf_in : f ∈ deg2PureASubmodule V
            · obtain ⟨G2, H2, hGH2⟩ := coset_dickson_coupled_A V W_A' W_B' Λ' hsum hWA' hWB' hf_in hwt_V
              obtain ⟨Gg, Hg, hpad⟩ := pad_separable_to_3150 (by omega : 2 ≤ 3150) G2 H2
              exact ⟨L₁, L₂, a, b, Gg, Hg, hgate, fun A B => by rw [hpad A B, ← hGH2 A B]⟩
            · have hf_expand : ∀ z : V, f z = P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := fun z => by
                change (u z + a) * (v z + b) = _
                rw [hgate z]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
              have hf_deg3 : IsDegLe 3 f := by
                have hfn : f = fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b :=
                  funext hf_expand
                rw [hfn]
                exact isDegLe_add_fun (isDegLe_add_fun (isDegLe_add_fun hw3
                  (isDegLe_smul b hu3)) (isDegLe_smul a hv3)) (isDegLe_const 3 (a * b))
              have hf'_deg3 : IsDegLe 3 f' := fun dirs x => by
                have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
                change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
                rw [h]; exact hf_deg3 _ _
              rcases rm3_quarter_weight_dichotomy hf'_deg3 hwt' with ⟨L', hL'⟩ | ⟨G', H', hGH'⟩
              · exfalso; apply hcut
                let L_V : V →ₗ[ZMod 2] ZMod 2 := L'.comp eV.toLinearMap
                let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L_V).map V.subtype
                have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
                have hcodim1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
                  have hdim_eq : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L_V) :=
                    Submodule.finrank_map_subtype_eq V (LinearMap.ker L_V)
                  have hrn := LinearMap.finrank_range_add_finrank_ker L_V
                  have hrg_le : finrank (ZMod 2) (LinearMap.range L_V) ≤ 1 := by
                    have := Submodule.finrank_le (LinearMap.range L_V)
                    rwa [Module.finrank_self] at this
                  omega
                have hf_on_V1 : (fun x : V₁ => f (Submodule.inclusion hle x)) ∈ deg2PureASubmodule V₁ := by
                  refine Submodule.mem_sup_left ?_
                  let φ : V₁ →ₗ[ZMod 2] LinearMap.ker L' :=
                    { toFun := fun x => ⟨eV (Submodule.inclusion hle x), by
                        rcases x.2 with ⟨z, hz, hzx⟩
                        have hzeq : Submodule.inclusion hle x = z := Subtype.ext hzx.symm
                        rw [hzeq]; exact hz⟩
                      map_add' := fun _ _ => Subtype.ext (by simp [map_add])
                      map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
                  intro dirs x
                  have hfun : (fun z : V₁ => f (Submodule.inclusion hle z)) =
                      fun z => (fun y : LinearMap.ker L' => f' y.1) (φ z) := by
                    funext z; exact hf_eq_f' (Submodule.inclusion hle z)
                  rw [hfun, f2DerivIter_comp_linear φ dirs (fun y : LinearMap.ker L' => f' y.1) x]
                  exact hL' _ _
                have hf_mem : Submodule.Quotient.mk (p := deg2PureASubmodule V) f ∈
                    Submodule.span (ZMod 2)
                      (Set.range fun i : Fin (N + m) =>
                        Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1)) := by
                  let c0 : ZMod 2 := b * boolToZ2 L₁.const + a * boolToZ2 L₂.const + a * b
                  let coeff : Fin (N + m) → ZMod 2 := fun i =>
                    (if i.1 = N + g.1 then (1 : ZMod 2) else 0) +
                    (if h : i.1 < N + g.1 then b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0)
                  have hcomb : f = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 := by
                    funext z; rw [hf_expand z]
                    have hsum_split : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                        P.wireZ2 ⟨N + g.1, by omega⟩ z.1 +
                        (b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                         a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := by
                      have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                          (∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1) +
                          (∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                            b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1) := by
                        rw [← Finset.sum_add_distrib]
                        refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
                      rw [h1]
                      have hleft : ∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                          P.wireZ2 ⟨N + g.1, by omega⟩ z.1 := by
                        have heq : ∀ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                            if i = ⟨N + g.1, by omega⟩ then P.wireZ2 i z.1 else 0 := fun i => by
                          by_cases hi : i = ⟨N + g.1, by omega⟩
                          · subst hi; simp
                          · have hne : i.1 ≠ N + g.1 := fun h => hi (Fin.ext h); simp [hi, hne]
                        simp_rw [heq]; simp
                      have hright : ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                            b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 =
                          b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                          a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                        calc ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                                b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1
                            = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g.1),
                                (if h : i.1 < N + g.1 then
                                  b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 := by
                              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
                          _ = ∑ j : Fin (N + g.1),
                                (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                              refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                              · intro _ _; exact Finset.mem_univ _
                              · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                              · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                              · intro i hi; have hlt : i.1 < N + g.1 := (Finset.mem_filter.mp hi).2; simp [hlt]
                          _ = b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                              a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                              refine Finset.sum_congr rfl fun j _ => by ring
                      rw [hleft, hright]
                    rw [hsum_split]; dsimp only [c0, u, v]; ring
                  rw [hcomb]; exact affine_wire_comb_mem_mixedQuotA_span P V c0 coeff
                exact ⟨V₁, hle, hcodim1, mixedCubicSpanDimOnA_strict_drop_span P hle f hf_mem hf_in hf_on_V1⟩
              · refine ⟨L₁, L₂, a, b,
                  fun r A => G' r (eV ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩),
                  fun r B => H' r (eV ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩),
                  hgate, fun A B => ?_⟩
                have hpf : polarForm f ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                    ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                    polarForm f' (eV ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩)
                      (eV ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩) := by
                  simp only [polarForm, hf_eq_f', map_add, map_zero]
                change polarForm f _ _ = _
                rw [hpf, hGH']
        have hgate_pack : ∀ g : Fin m,
            ∃ (Gg : Fin 3150 → W_A' → ZMod 2) (Hg : Fin 3150 → W_B' → ZMod 2),
              (∀ (A : W_A') (B : W_B'),
                polarForm (fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ q : Fin 3150, Gg q A * Hg q B) ∨
              (∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2),
                (∀ x : V, P.wireZ2 ⟨N + g.1, by omega⟩ x.1 =
                  (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
                  (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
                (∀ (A : W_A') (B : W_B'),
                  polarForm (fun z : V =>
                    ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                    ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b))
                    ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                    ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                  ∑ q : Fin 3150, Gg q A * Hg q B)) := fun g => by
          rcases hgate_choice g with ⟨Gg, Hg, hdir⟩ | ⟨L₁, L₂, a, b, Gg, Hg, hgt, hpf⟩
          · exact ⟨Gg, Hg, Or.inl hdir⟩
          · exact ⟨Gg, Hg, Or.inr ⟨L₁, L₂, a, b, hgt, hpf⟩⟩
        choose Gg Hg hspec using hgate_pack
        let eIdx : Fin 3150 × Fin m ≃ Fin (3150 * m) := finProdFinEquiv
        let G : Fin (3150 * m) → W_A' → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
        let H : Fin (3150 * m) → W_B' → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
        refine ⟨G, H, ?_⟩
        have hwire_span : ∀ idx : ℕ, (hidx : idx < N + m) →
            ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A') (B : W_B'),
                polarForm (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
          intro idx
          induction idx using Nat.strong_induction_on with
          | ind idx ih_w =>
              intro hidx
              by_cases hin : idx < N
              · refine ⟨fun _ => 0, fun A B => ?_⟩
                have hlin : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z => (coordLin ⟨idx, hin⟩).comp V.subtype z := by
                  funext z; exact mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
                rw [hlin, polarForm_linear]; simp
              · let g : Fin m := ⟨idx - N, by omega⟩
                have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
                let c_f : Fin (3150 * m) → ZMod 2 := fun r => if (eIdx.symm r).2 = g then 1 else 0
                have hcf_sum : ∀ (A : W_A') (B : W_B'),
                    ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
                  intro A B
                  rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
                  calc ∑ q : Fin 3150, ∑ g' : Fin m,
                          c_f (eIdx (q, g')) * (G (eIdx (q, g')) A * H (eIdx (q, g')) B)
                      = ∑ q : Fin 3150, ∑ g' : Fin m,
                          (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q A * Hg g' q B) :=
                        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g' _ => by simp [c_f, G, H]
                    _ = ∑ q : Fin 3150, Gg g q A * Hg g q B := by
                        refine Finset.sum_congr rfl fun q _ => ?_
                        have : ∀ g' : Fin m, (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q A * Hg g' q B) =
                            if g' = g then Gg g' q A * Hg g' q B else 0 := fun g' => by split_ifs <;> simp
                        simp_rw [this]; simp
                rcases hspec g with hdir | ⟨L₁, L₂, a, b, hgt, hpf⟩
                · refine ⟨c_f, fun A B => ?_⟩
                  have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                  rw [hidx_eq, hdir A B, ← hcf_sum A B]
                · have hprev : ∀ j : Fin (N + g.1), ∃ c : Fin (3150 * m) → ZMod 2,
                      ∀ (A : W_A') (B : W_B'),
                        polarForm (fun z : V => P.wireZ2 ⟨j.1, by omega⟩ z.1)
                          ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                          ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                        ∑ r : Fin (3150 * m), c r * (G r A * H r B) := fun j =>
                    ih_w j.1 (by omega) (by omega)
                  choose cprev hcprev using hprev
                  let c_u : Fin (3150 * m) → ZMod 2 := fun r =>
                    ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * cprev j r
                  let c_v : Fin (3150 * m) → ZMod 2 := fun r =>
                    ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * cprev j r
                  refine ⟨fun r => c_f r + b * c_u r + a * c_v r, fun A B => ?_⟩
                  let pA : V := ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  let pB : V := ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩
                  let u_g : V → ZMod 2 := fun z =>
                    boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                  let v_g : V → ZMod 2 := fun z =>
                    boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                  let f_g : V → ZMod 2 := fun z => (u_g z + a) * (v_g z + b)
                  have hpf_u : polarForm u_g pA pB = ∑ r : Fin (3150 * m), c_u r * (G r A * H r B) := by
                    have hsp : u_g = (fun _ : V => boolToZ2 L₁.const) +
                        (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                    rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                    calc ∑ j : Fin (N + g.1),
                            polarForm (fun z : V => boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) pA pB
                        = ∑ j : Fin (N + g.1),
                            boolToZ2 (L₁.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                          Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                      _ = ∑ r : Fin (3150 * m), c_u r * (G r A * H r B) := by
                          dsimp only [c_u]; simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
                  have hpf_v : polarForm v_g pA pB = ∑ r : Fin (3150 * m), c_v r * (G r A * H r B) := by
                    have hsp : v_g = (fun _ : V => boolToZ2 L₂.const) +
                        (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                    rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                    calc ∑ j : Fin (N + g.1),
                            polarForm (fun z : V => boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) pA pB
                        = ∑ j : Fin (N + g.1),
                            boolToZ2 (L₂.mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r A * H r B) :=
                          Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j A B]
                      _ = ∑ r : Fin (3150 * m), c_v r * (G r A * H r B) := by
                          dsimp only [c_v]; simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
                  have hpf_f : polarForm f_g pA pB = ∑ r : Fin (3150 * m), c_f r * (G r A * H r B) := by
                    rw [hcf_sum A B]; exact hpf A B
                  have hw_eq : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                      fun z : V => f_g z + b * u_g z + a * v_g z + a * b := by
                    funext z
                    have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                    rw [hidx_eq, hgt z]
                    dsimp only [f_g, u_g, v_g]
                    have hmul : (u_g z + a) * (v_g z + b) = u_g z * v_g z + b * u_g z + a * v_g z + a * b := by ring
                    rw [hmul]
                    calc u_g z * v_g z
                        = u_g z * v_g z + (b * u_g z + b * u_g z) + (a * v_g z + a * v_g z) + (a * b + a * b) := by
                          simp [zmod2_add_self]
                      _ = _ := by ring
                  rw [hw_eq]
                  have hsp1 : (fun z : V => f_g z + b * u_g z + a * v_g z + a * b) =
                      ((f_g + fun z => b * u_g z) + fun z => a * v_g z) + fun _ => a * b := rfl
                  rw [hsp1, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
                    polarForm_smul_fn, polarForm_smul_fn, hpf_f, hpf_u, hpf_v]
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ => by ring
        exact fun w => hwire_span w.1 w.2

/-- Canonical `B`-anchored Rank-Nullity split exposing exact membership characterizations for `V_A` and `V_B`. -/
lemma polarized_rank_nullity_split_canonical {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    ∃ (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K))
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K),
      finrank K V_A + finrank K V_B = finrank K V ∧
      (∀ A, A ∈ V_A ↔ (A, (0 : Matrix (Fin n) (Fin n) K)) ∈ V) ∧
      (∀ B, B ∈ V_B ↔ ∃ A, (A, B) ∈ V) ∧
      (∀ B ∈ V_B, (Λ B, B) ∈ V) := by
  let φ₂ : V →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp V.subtype
  let V_B : Submodule K (Matrix (Fin n) (Fin n) K) := LinearMap.range φ₂
  let V_A : Submodule K (Matrix (Fin n) (Fin n) K) :=
    V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
  let eKer : V_A ≃ₗ[K] LinearMap.ker φ₂ :=
    { toFun := fun A => ⟨⟨(A.1, 0), A.2⟩, rfl⟩
      invFun := fun x => ⟨x.1.1.1, by
        change (x.1.1.1, (0 : Matrix (Fin n) (Fin n) K)) ∈ V
        have h0 : x.1.1.2 = 0 := x.2
        have hx : (x.1.1.1, x.1.1.2) ∈ V := x.1.2
        rwa [h0] at hx⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero _).symm))
      map_smul' := fun c _ => Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero c).symm))
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext rfl x.2.symm)) }
  have hsum : finrank K V_A + finrank K V_B = finrank K V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ₂
    rw [← eKer.finrank_eq] at hrn
    change finrank K V_B + finrank K V_A = finrank K V at hrn
    omega
  have hφ₂_surj : Function.Surjective φ₂.rangeRestrict := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  obtain ⟨secB, hsecB⟩ := LinearMap.exists_rightInverse_of_surjective φ₂.rangeRestrict
    (LinearMap.range_eq_top.mpr hφ₂_surj)
  let Λsub : V_B →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.fst K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp
      (V.subtype.comp secB)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl V_B
  let Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    Λsub.comp (Submodule.projectionOnto V_B C hC)
  refine ⟨V_A, V_B, Λ, hsum, fun A => Iff.rfl, fun B => ?_, fun B hB => ?_⟩
  · constructor
    · rintro ⟨⟨⟨A, B'⟩, hmem⟩, rfl⟩; exact ⟨A, hmem⟩
    · rintro ⟨A, hmem⟩; exact ⟨⟨(A, B), hmem⟩, rfl⟩
  · have hproj : Submodule.projectionOnto V_B C hC B = ⟨B, hB⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨B, hB⟩
    have hΛB : Λ B = (secB ⟨B, hB⟩).1.1 := by
      change Λsub (Submodule.projectionOnto V_B C hC B) = (secB ⟨B, hB⟩).1.1
      rw [hproj]; rfl
    have hsec_snd : (secB ⟨B, hB⟩).1.2 = B :=
      congrArg Subtype.val (LinearMap.congr_fun hsecB ⟨B, hB⟩)
    have hmem : ((secB ⟨B, hB⟩).1.1, (secB ⟨B, hB⟩).1.2) ∈ V := (secB ⟨B, hB⟩).2
    rwa [← hΛB, hsec_snd] at hmem

/-- Canonical `A`-anchored Rank-Nullity split exposing exact membership characterizations for `V_A'` and `V_B'`. -/
lemma polarized_rank_nullity_split_canonical_A {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    ∃ (V_A' V_B' : Submodule K (Matrix (Fin n) (Fin n) K))
      (Λ' : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K),
      finrank K V_A' + finrank K V_B' = finrank K V ∧
      (∀ A, A ∈ V_A' ↔ ∃ B, (A, B) ∈ V) ∧
      (∀ B, B ∈ V_B' ↔ ((0 : Matrix (Fin n) (Fin n) K), B) ∈ V) ∧
      (∀ A ∈ V_A', (A, Λ' A) ∈ V) := by
  let swap : (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) ≃ₗ[K]
      (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
    LinearEquiv.prodComm K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)
  let V' := V.map swap.toLinearMap
  obtain ⟨V_B', V_A', Λ', hsum, hVB', hVA', hΛ'⟩ := polarized_rank_nullity_split_canonical V'
  rw [swap.finrank_map_eq] at hsum
  refine ⟨V_A', V_B', Λ', by omega, fun A => ?_, fun B => ?_, fun A hA => ?_⟩
  · rw [hVA']; constructor
    · rintro ⟨B, ⟨p, hp, hpeq⟩⟩
      have h1 : p.2 = B := congrArg Prod.fst hpeq
      have h2 : p.1 = A := congrArg Prod.snd hpeq
      have hpeq' : p = (A, B) := Prod.ext h2 h1
      exact ⟨B, by rwa [← hpeq']⟩
    · rintro ⟨B, hAB⟩; exact ⟨B, ⟨(A, B), hAB, rfl⟩⟩
  · rw [hVB']; constructor
    · rintro ⟨p, hp, hpeq⟩
      have h1 : p.2 = B := congrArg Prod.fst hpeq
      have h2 : p.1 = 0 := congrArg Prod.snd hpeq
      have hpeq' : p = (0, B) := Prod.ext h2 h1
      rwa [← hpeq']
    · intro h0B; exact ⟨(0, B), h0B, rfl⟩
  · rcases hΛ' A hA with ⟨p, hp, hpeq⟩
    have h1 : p.2 = Λ' A := congrArg Prod.fst hpeq
    have h2 : p.1 = A := congrArg Prod.snd hpeq
    have hpeq' : p = (A, Λ' A) := Prod.ext h2 h1
    rwa [← hpeq']

/-- **`[FRONT A HEADLINE 1 — ONE-SIDED ARBITRARY-DEGREE PURE-B PREPROCESSING + AFF·PURE_B + DEG-3]`:**
For EVERY `n : ℕ` and EVERY `MCCircuit C` computing `f2MM n` satisfying `IsDeg3OrPureBPrep C.program`
(allowing arbitrarily many arbitrary-degree pure-`B` preprocessing gates, individual `Aff(A, B) · Pure_B`
gates with zero-cut rank-`≤ 1` cross-polar decompositions, and deg-3 gates with deg-`≤ 3` operands;
note mixed `Aff · Pure_B` wires such as `a₀ b₀ b₁` may still contribute to `mixedCubicSpanDimB`):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{\mathrm{mixedCubicSpanDimB}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$ -/
theorem track30_pureB_prep_mc_f2mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureBPrep C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hsplit⟩ :=
    deg3_pureB_coset_dickson_peeling C.program (mixedCubicSpanDimB C.program) ⊤ rfl hprep
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let Wmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    W.comap (packMatPair n).toLinearMap
  have hWmat_dim : finrank (ZMod 2) Wmat = finrank (ZMod 2) W := by
    have heq : Wmat.map (packMatPair n).toLinearMap = W := by
      ext z; simp only [Submodule.mem_map, Wmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimB C.program := by
    rw [hWmat_dim]; exact hcodimW
  obtain ⟨ΦA, ΦB, Λ_ex, P, Q, hMem, hEx⟩ := polarized_sharp_square_extraction Wmat hcodim_mat
  obtain ⟨W_A, W_B, Λ_rn, hsum_rn, hWA_iff, hWB_iff, hΛ_rn⟩ := polarized_rank_nullity_split_canonical Wmat
  rw [hWmat_dim] at hsum_rn
  have hWA_mem : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W := fun A hA => (hWA_iff A).mp hA
  have hWB_mem : ∀ B ∈ W_B, packMatPair n (Λ_rn B, B) ∈ W := fun B hB => hΛ_rn B hB
  obtain ⟨G, H, hspan⟩ := hsplit W_A W_B Λ_rn hsum_rn hWA_mem hWB_mem
  have hΦA_in : ∀ X, ΦA X ∈ W_A := fun X =>
    (hWA_iff (ΦA X)).mpr (by simpa [map_zero] using hMem X 0)
  have hΦB_in : ∀ Y, ΦB Y ∈ W_B := fun Y =>
    (hWB_iff (ΦB Y)).mpr ⟨Λ_ex (ΦB Y), by simpa [map_zero] using hMem 0 Y⟩
  have hA_W : ∀ X, packMatPair n (ΦA X, 0) ∈ W := fun X => hWA_mem (ΦA X) (hΦA_in X)
  have hB_W : ∀ Y, packMatPair n (Λ_rn (ΦB Y), ΦB Y) ∈ W := fun Y => hWB_mem (ΦB Y) (hΦB_in Y)
  exact cross_polar_rect_tensor_rank_le_B C hcomp W 0 ΦA ΦB Λ_rn P Q hA_W hB_W hEx
    (fun r X => G r ⟨ΦA X, hΦA_in X⟩)
    (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
    (fun w => by
      obtain ⟨coeff, hc⟩ := hspan w
      refine ⟨coeff, fun X Y => ?_⟩
      simpa only [add_zero] using hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩)

/-- Symmetric `A`-side headline theorem (`IsDeg3OrPureAPrep`). -/
theorem track30_pureA_prep_mc_f2mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureAPrep C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hsplit⟩ :=
    deg3_pureA_coset_dickson_peeling C.program (mixedCubicSpanDimA C.program) ⊤ rfl hprep
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let Wmat : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) :=
    W.comap (packMatPair n).toLinearMap
  have hWmat_dim : finrank (ZMod 2) Wmat = finrank (ZMod 2) W := by
    have heq : Wmat.map (packMatPair n).toLinearMap = W := by
      ext z; simp only [Submodule.mem_map, Wmat, Submodule.mem_comap]
      exact ⟨fun ⟨p, hp, hpz⟩ => hpz ▸ hp, fun hz => ⟨(packMatPair n).symm z, by simpa using hz, by simp⟩⟩
    rw [← heq, (packMatPair n).finrank_map_eq]
  have hcodim_mat : (n * n + n * n) - finrank (ZMod 2) Wmat ≤ mixedCubicSpanDimA C.program := by
    rw [hWmat_dim]; exact hcodimW
  obtain ⟨ΦA, ΦB, Λ_ex', P, Q, hMemA, hMemB, hEx⟩ := polarized_sharp_square_extraction_A Wmat hcodim_mat
  obtain ⟨W_A', W_B', Λ_rn', hsum_rn, hWA_iff, hWB_iff, hΛ_rn'⟩ := polarized_rank_nullity_split_canonical_A Wmat
  rw [hWmat_dim] at hsum_rn
  have hWA_mem : ∀ A ∈ W_A', packMatPair n (A, Λ_rn' A) ∈ W := fun A hA => hΛ_rn' A hA
  have hWB_mem : ∀ B ∈ W_B', packMatPair n (0, B) ∈ W := fun B hB => (hWB_iff B).mp hB
  obtain ⟨G, H, hspan⟩ := hsplit W_A' W_B' Λ_rn' hsum_rn hWA_mem hWB_mem
  have hΦA_in : ∀ X, ΦA X ∈ W_A' := fun X => (hWA_iff (ΦA X)).mpr ⟨Λ_ex' (ΦA X), hMemA X⟩
  have hΦB_in : ∀ Y, ΦB Y ∈ W_B' := fun Y => (hWB_iff (ΦB Y)).mpr (hMemB Y)
  have hA_W : ∀ X, packMatPair n (ΦA X, Λ_rn' (ΦA X)) ∈ W := fun X => hWA_mem (ΦA X) (hΦA_in X)
  have hB_W : ∀ Y, packMatPair n (0, ΦB Y) ∈ W := fun Y => hWB_mem (ΦB Y) (hΦB_in Y)
  exact cross_polar_rect_tensor_rank_le_A C hcomp W 0 ΦA ΦB Λ_rn' P Q hA_W hB_W hEx
    (fun r X => G r ⟨ΦA X, hΦA_in X⟩)
    (fun r Y => H r ⟨ΦB Y, hΦB_in Y⟩)
    (fun w => by
      obtain ⟨coeff, hc⟩ := hspan w
      refine ⟨coeff, fun X Y => ?_⟩
      simpa only [add_zero] using hc ⟨ΦA X, hΦA_in X⟩ ⟨ΦB Y, hΦB_in Y⟩)

/-- **`[FRONT A HEADLINE 2 — SHARPENED TRACK 23 WITH d_mix = min(d_B, d_A)]`:**
Unconditionally for EVERY `n : ℕ` and EVERY arbitrary-depth degree-3 circuit `C` computing `f2MM n`:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_{\mathrm{mix}}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C), $$
preserving BOTH the full `1/2 → 1` ceiling AND the constant `3150`, while strictly sharpening
`cubicSpanDim C.program` to `d_mix C.program = min(mixedCubicSpanDimB, mixedCubicSpanDimA)`! -/
theorem track30_deg3_mc_f2mm_d_mix {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize := by
  unfold d_mix
  rcases le_total (mixedCubicSpanDimB C.program) (mixedCubicSpanDimA C.program) with hle | hle
  · rw [min_eq_left hle]
    exact track30_pureB_prep_mc_f2mm C hcomp (isDeg3OrPureBPrep_of_isDegLeProgram hdeg3)
  · rw [min_eq_right hle]
    exact track30_pureA_prep_mc_f2mm C hcomp (isDeg3OrPureAPrep_of_isDegLeProgram hdeg3)


end FrontADMix

end QuotientDimDeg5Koszul.Proofs
