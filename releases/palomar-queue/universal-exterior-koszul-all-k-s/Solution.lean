module

public import UniversalKoszul

/-!
# Solution Module for `universal-exterior-koszul-all-k-s`

Exports complete, kernel-checked proofs of all 21 headline theorems stated in `Challenge.lean`
under the exact same declaration names and syntactically identical types in namespace
`UniversalKoszul`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UniversalKoszul

open scoped BigOperators Matrix
open Module Submodule

/-! ### Section 1 — Coordinate Exterior Algebra Bridge -/

/-- Graded algebra morphism between coordinate-free `wedgeAlt` on `𝔽₂^N` and multiplication in `ExtAlg N`. -/
theorem toExtAlg_wedgeAlt {N p q : ℕ}
    (α : AltFormOn (Fin N → ZMod 2) p) (β : AltFormOn (Fin N → ZMod 2) q) :
    toExtAlg (wedgeAlt α β) = toExtAlg α * toExtAlg β :=
  Proofs.toExtAlg_wedgeAlt α β

/-! ### Section 2 — Front A: Universal All-(s, k) Exterior Symplectic Koszul Rigidity Dichotomy (2ks + 2 vs 2ks) -/

/-- Universal `q`-fold exterior symplectic Koszul rigidity in `ExtAlg N`:
for every `s, q, m` with `1 ≤ q` and minimum nonzero symplectic rank `≥ 2(q + m - 1)s + 2`,
every homogeneous degree-`m` `q`-fold syzygy lies in `trivQFoldSubmodule q m`. -/
theorem exterior_qfold_koszul_rigidity_ext_fin :
    ∀ (D : ℕ) {N s q m : ℕ}, 1 ≤ q → q + m ≤ D →
      ∀ (ω : Fin s → Alt2FormOn (Fin N → ZMod 2)),
        (∀ c : Fin s → ZMod 2, c ≠ 0 →
          2 * (q + m - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) →
        ∀ (C : QSet s q → ExtAlg N),
          (∀ I, ExtAlg.IsHomog m (C I)) →
          qfoldWedge (fun i => toExtAlg (alt2ToAltForm (ω i))) C = 0 →
          C ∈ trivQFoldSubmodule q m (fun i => toExtAlg (alt2ToAltForm (ω i))) :=
  Proofs.exterior_qfold_koszul_rigidity_ext_fin

/-- Universal all-`(s, k)` exterior symplectic Koszul rigidity over `𝔽₂`:
for every finite-dimensional `𝔽₂`-vector space `E`, every `s ≥ 1`, and every `k ≥ 1`,
if every nonzero `𝔽₂`-linear combination of `ω_0, …, ω_{s-1}` has rank `≥ 2ks + 2` and
`∑ i, ω_i ∧ τ_i = 0` in `Λ^{k+2}(E)`, then `k = 1 → ∀ i, τ_i = 0` and for `k ≥ 2` there exist
symmetric `(k - 2)`-forms `A i j = A j i` with `τ_i = ∑ j, A i j ∧ ω_j`. -/
theorem exterior_kform_koszul_rigidity_all_s_k
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (τ : Fin s → AltFormOn E k)
    (hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) :
    (k = 1 → ∀ i, τ i = 0) ∧
    (∀ (hk2 : 2 ≤ k), ∃ A : Fin s → Fin s → AltFormOn E (k - 2),
      (∀ i j, A i j = A j i) ∧
      ∀ i : Fin s, τ i =
        (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (Nat.sub_add_cancel hk2))) :=
  Proofs.exterior_kform_koszul_rigidity_all_s_k hs hk ω hrk τ hsyz

/-- Exact `s = 1` symplectic Koszul kernel recurrence: whenever `rank(ω) ≥ 2(k + 2) + 2`,
`dim ker(ω ∧ · on Λ^{k+2}) + dim ker(ω ∧ · on Λ^k) = C(dim E, k)`. -/
theorem finrank_ker_wedgeLeftAlt2_add_two
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) (k : ℕ)
    (hrk : 2 * (k + 2) + 2 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin)) :
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω (k + 2))) +
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k)) =
      Nat.choose (finrank (ZMod 2) E) k :=
  Proofs.finrank_ker_wedgeLeftAlt2_add_two ω k hrk

/-- Exact all-`k` alternating kernel dimension formula at `s = 1`:
whenever `rank(ω) ≥ 2k + 2`, `dim ker(ω ∧ · on Λ^k) = ∑_{j=1}^{⌊k/2⌋} (-1)^{j-1} C(dim E, k - 2j)`. -/
theorem finrank_ker_wedgeLeftAlt2_eq_alt_sum
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) :
    ∀ k : ℕ, 2 * k + 2 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) →
      (finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k)) : ℤ) =
        ∑ j ∈ Finset.Icc 1 (k / 2), (-1 : ℤ) ^ (j - 1) * (Nat.choose (finrank (ZMod 2) E) (k - 2 * j) : ℤ) :=
  Proofs.finrank_ker_wedgeLeftAlt2_eq_alt_sum ω

/-- Pointwise sharpness for all `s ≥ 1` and `k ≥ 1`: on `𝔽₂^{2ks}` there exist `ω_0, …, ω_{s-1}`
whose every nonzero `𝔽₂`-linear combination has exact rank `2ks` and `k`-forms `τ_0, …, τ_{s-1}`
satisfying `∑ i, ω_i ∧ τ_i = 0` that are not Koszul-trivial. -/
theorem galois_kform_obstruction_family_all_s_k (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∃ (ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2))
      (τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) ∧
      (k = 1 → ∃ i, τ i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) (k - 2),
        ∀ i : Fin s, τ i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (Nat.sub_add_cancel hk2))) :=
  Proofs.galois_kform_obstruction_family_all_s_k s k hs hk

/-- Exact all-`(s, k)` exterior symplectic Koszul threshold dichotomy (`2ks + 2` vs `2ks`):
positive Koszul rigidity for all `min_rank ≥ 2ks + 2` paired with a non-Koszul syzygy at exact
`min_rank = 2ks` for every `s ≥ 1` and `k ≥ 1`. -/
theorem exterior_kform_koszul_exact_dichotomy_all_s_k (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (∀ {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (ω : Fin s → Alt2FormOn E)
      (_hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
        2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
      (τ : Fin s → AltFormOn E k)
      (_hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0),
      (k = 1 → ∀ i, τ i = 0) ∧
      (∀ (hk2 : 2 ≤ k), ∃ A : Fin s → Fin s → AltFormOn E (k - 2),
        (∀ i j, A i j = A j i) ∧
        ∀ i : Fin s, τ i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (Nat.sub_add_cancel hk2)))) ∧
    (∃ (ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2))
      (τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) ∧
      (k = 1 → ∃ i, τ i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) (k - 2),
        ∀ i : Fin s, τ i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (Nat.sub_add_cancel hk2)))) :=
  Proofs.exterior_kform_koszul_exact_dichotomy_all_s_k s k hs hk

/-! ### Section 3 — Front B: All-Degree Boolean Bridge & Constant-Degree-D Unstructured (2, d - 2) Collapse -/

/-- Exact all-degree `(p, q)` Boolean derivative product law:
for every `p, q : ℕ`, `f ∈ IsDegLe p`, `g ∈ IsDegLe q`,
`f2DerivIter dirs (f * g) x = wedgeAlt (topFormOn p f hf) (topFormOn q g hg) dirs`. -/
theorem f2DerivIter_mul_eq_wedgeAlt {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {p q : ℕ} {f g : E → ZMod 2} (hf : IsDegLe p f) (hg : IsDegLe q g)
    (dirs : Fin (p + q) → E) (x : E) :
    f2DerivIter dirs (fun z => f z * g z) x =
      wedgeAlt (topFormOn p f hf) (topFormOn q g hg) dirs :=
  Proofs.f2DerivIter_mul_eq_wedgeAlt hf hg dirs x

/-- Surjective realization of alternating `m`-forms: every `A : AltFormOn E m` on a
finite-dimensional `𝔽₂`-vector space `E` arises as `topFormOn m f hf = A` for some `f ∈ IsDegLe m`. -/
theorem exists_isDegLe_with_topFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (m : ℕ) (A : AltFormOn E m) :
    ∃ (f : E → ZMod 2) (hf : IsDegLe m f), topFormOn m f hf = A :=
  Proofs.exists_isDegLe_with_topFormOn m A

/-- Uniqueness of affine-times-quadratic representations under `min_rank ≥ 2s + 2`:
if `∑ i, (L_i x + d_i) * q_i x = 0` identically, then every `L_i = 0` and every `d_i = 0`. -/
theorem linear_quad_sum_unique {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (q : Fin s → E → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s → Alt2FormOn E) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (L : Fin s → E →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2)
    (h0 : ∀ x : E, ∑ i : Fin s, (L i x + d i) * q i x = 0) :
    (∀ i, L i = 0) ∧ (∀ i, d i = 0) :=
  Proofs.linear_quad_sum_unique q hq ω hω hrk L d h0

/-- Zero-cut downward all-degree Koszul collapse:
under `min_rank(ω) ≥ 2(D - 2)s + 2`, any `IsDegLe 3` sum `∑ i, q_i * P_i` with `q_i ∈ IsDegLe 2`
and `P_i ∈ IsDegLe k` (`k ≤ D - 2`) equals `∑ i, (L_i + d_i) * q_i` for linear `L_i` and scalar `d_i`. -/
theorem downward_koszul_collapse_to_deg3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s D : ℕ}
    (q : Fin s → E → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s → Alt2FormOn E) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * (D - 2) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    ∀ (k : ℕ), k ≤ D - 2 →
      ∀ (P : Fin s → E → ZMod 2), (∀ i, IsDegLe k (P i)) →
        IsDegLe 3 (fun x => ∑ i : Fin s, q i x * P i x) →
        ∃ (L : Fin s → E →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2),
          ∀ x : E, ∑ i : Fin s, q i x * P i x = ∑ i : Fin s, (L i x + d i) * q i x :=
  Proofs.downward_koszul_collapse_to_deg3 q hq ω hω hrk

/-- Constant-degree-`D` unstructured `(2, d - 2)` circuit collapse to degree `≤ 3`:
for any `D ≥ 4`, `IsDeg3OrUnstructured2DProgram D P`, and `nonDeg3GateCount P ≤ t`, there exist a
subspace `W₂ ≤ 𝔽₂^N` of codimension `≤ (D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t` and a program
`P'` of equal gate count whose wires all have degree `≤ 3` on `W₂`, with `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`,
reproducing every globally `IsDegLe 3` affine wire combination of `P` on `W₂`. -/
theorem unstructured_const_deg_D_collapse_to_deg3 {N m D t : ℕ} (hD : 4 ≤ D)
    (P : MCProgram N m) (h2D : IsDeg3OrUnstructured2DProgram D P) (hcnt : nonDeg3GateCount P ≤ t) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₂ ≤ (D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) :=
  Proofs.unstructured_const_deg_D_collapse_to_deg3 hD P h2D hcnt

/-- Constant-degree-`D` unstructured `(2, d - 2)` `MM_n` tensor-rank extraction bound. -/
theorem track39_const_deg_D_unstructured_mm {n D t : ℕ} (hD : 4 ≤ D)
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (h2D : IsDeg3OrUnstructured2DProgram D C.program) (hcnt : nonDeg3GateCount C.program ≤ t) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤
      3150 * C.mcSize :=
  Proofs.track39_const_deg_D_unstructured_mm hD C hcomp h2D hcnt

/-- Constant-degree-`D` unstructured `(2, d - 2)` binary matrix squaring `f2MatSq n`
tensor-rank extraction bound. -/
theorem track39_const_deg_D_unstructured_matsq_quarter_nsq {n D t : ℕ} (hD : 4 ≤ D)
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (h2D : IsDeg3OrUnstructured2DProgram D C.program) (hcnt : nonDeg3GateCount C.program ≤ t) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤
      3150 * C.mcSize :=
  Proofs.track39_const_deg_D_unstructured_matsq_quarter_nsq hD C hcomp h2D hcnt

/-! ### Section 4 — Front C: Cubic × Cubic Degree-6 Rigidity (Λ³ ∧ Λ³ → Λ⁶) -/

/-- Exact `(3, 3)` degree-6 Boolean derivative bridge for products of degree-`≤ 3` functions. -/
theorem f2DerivIter_six_cubic_mul_cubic {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f g : E → ZMod 2} (hf : IsDegLe 3 f) (hg : IsDegLe 3 g) (dirs : Fin 6 → E) (x : E) :
    f2DerivIter dirs (fun z => f z * g z) x = wedgeAlt (topFormOn 3 f hf) (topFormOn 3 g hg) dirs :=
  Proofs.f2DerivIter_six_cubic_mul_cubic hf hg dirs x

/-- Universal `4 ≤ N ≤ 9` cubic × cubic impossibility wall: for every `4 ≤ N ≤ 9` and every
nonzero `τ ∈ Λ³(𝔽₂^N)`, `2 ≤ finrank (ker (τ ∧ ·))`. -/
theorem cubic_wedge_cubic_wall_4_to_9 {N : ℕ} (hN4 : 4 ≤ N) (hN9 : N ≤ 9)
    (τ : AltFormOn (Fin N → ZMod 2) 3) (hτ : τ ≠ 0) :
    2 ≤ finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) :=
  Proofs.cubic_wedge_cubic_wall_4_to_9 hN4 hN9 τ hτ

/-- Existence of a 4-dimensional pairwise wedge-isotropic subspace of alternating 3-forms
in `Λ³(𝔽₂^9)`. -/
theorem ag23_cartan_isotropic_4dim_f2_9 :
    ∃ τ : Fin 4 → AltFormOn (Fin 9 → ZMod 2) 3,
      LinearIndependent (ZMod 2) τ ∧ ∀ a b : Fin 4, wedgeAlt (τ a) (τ b) = 0 :=
  Proofs.ag23_cartan_isotropic_4dim_f2_9

/-- Universal cubic × cubic contraction-rank Koszul rigidity (`Λ³ ∧ Λ³ → Λ⁶`):
if `τ ∈ Λ³(E)` is nonzero and `22 ≤ rank(ι_v τ)` for every nonzero `v ∈ E`, then every `u ∈ Λ³(E)`
with `τ ∧ u = 0` satisfies `u = 0 ∨ u = τ`, and `finrank (ker (τ ∧ ·)) = 1`. -/
theorem cubic_wedge_cubic_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ : AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) :
    (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 :=
  Proofs.cubic_wedge_cubic_koszul_rigidity τ hτ hrk

/-- Boolean degree-6 cubic × cubic rigidity corollary: if `c₁, c₂ ∈ IsDegLe 3` and every nonzero
contraction of `topFormOn 3 c₁` has rank `≥ 22`, then `IsDegLe 5 (c₁ * c₂)` implies
`IsDegLe 2 c₂ ∨ IsDegLe 2 (c₁ + c₂)`. -/
theorem cubic_mul_cubic_deg5_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {c₁ c₂ : E → ZMod 2} (hc₁ : IsDegLe 3 c₁) (hc₂ : IsDegLe 3 c₂)
    (hτne : topFormOn 3 c₁ hc₁ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (topFormOn 3 c₁ hc₁) v).bilin))
    (h5 : IsDegLe 5 (fun x => c₁ x * c₂ x)) :
    IsDegLe 2 c₂ ∨ IsDegLe 2 (fun x => c₁ x + c₂ x) :=
  Proofs.cubic_mul_cubic_deg5_koszul_rigidity hc₁ hc₂ hτne hrk h5

/-- Existence of an alternating 3-form on `𝔽₂^{3m}` (`m ≥ 1`) whose interior contraction
along every nonzero vector has exact symplectic rank `2m`. -/
theorem galois_det3_contraction_rank_exact (m : ℕ) (hm : 1 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
      ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m :=
  Proofs.galois_det3_contraction_rank_exact m hm

/-- Infinite non-vacuous rigidity family (`m ≥ 11`, `N = 3m ≥ 33`):
for every `m ≥ 11`, there exists `τ ∈ Λ³(𝔽₂^{3m})` with uniform nonzero contraction rank `2m`
satisfying `τ ∧ u = 0 → u = 0 ∨ u = τ` and `finrank (ker (τ ∧ ·)) = 1`. -/
theorem galois_det3_koszul_rigidity_all_m_ge_11 (m : ℕ) (hm : 11 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
      (∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m) ∧
      (∀ u : AltFormOn (Fin (3 * m) → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 :=
  Proofs.galois_det3_koszul_rigidity_all_m_ge_11 m hm

end UniversalKoszul
