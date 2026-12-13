module

public import B2FourNFloor.CircuitCore
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Finite-Field Algebraic Engine: Linear Cauchy–Davenport, Char-2 Moore Determinant, and `W`-Fold Discrete Derivative (`B2FourNFloor.FiniteFieldAlgebra`)
-/

@[expose] public section

set_option maxRecDepth 32768

namespace B2FourNFloor

open scoped BigOperators

/-! ## Section 1: Linear Cauchy–Davenport over Prime-Degree Extensions of `𝔽_2` -/

section LinearCauchyDavenport

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- Characteristic 2 holds in any `ZMod 2`-algebra field `K`. -/
lemma charTwo_of_zmod2_algebra : CharP K 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2).mp (ZMod.charP 2)

lemma add_self_eq_zero_K (x : K) : x + x = 0 := by
  have := charTwo_of_zmod2_algebra (K := K)
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc x + x = (2 : K) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

lemma neg_eq_self_K (x : K) : -x = x :=
  (eq_neg_of_add_eq_zero_left (add_self_eq_zero_K x)).symm

lemma neg_one_eq_one_K : (-1 : K) = 1 := neg_eq_self_K 1

lemma add_pow_two_K (x y : K) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have := charTwo_of_zmod2_algebra (K := K)
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc (x + y) ^ 2 = x ^ 2 + (2 : K) * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + 0 * (x * y) + y ^ 2 := by rw [h2]
    _ = x ^ 2 + y ^ 2 := by ring

lemma add_pow_two_pow_K (x y : K) (k : ℕ) : (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_two_K]

lemma sum_pow_two_pow_K {ι : Type*} (s : Finset ι) (f : ι → K) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [zero_pow (pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0))]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow_K, ih]

lemma smul_zmod2_pow_two_pow_K (c : ZMod 2) (x : K) (k : ℕ) :
    (c • x) ^ (2 ^ k) = c • (x ^ (2 ^ k)) := by
  have hne : (2 ^ k : ℕ) ≠ 0 := pow_ne_zero k (by norm_num)
  fin_cases c
  · change ((0 : ZMod 2) • x) ^ (2 ^ k) = (0 : ZMod 2) • (x ^ (2 ^ k))
    rw [zero_smul, zero_smul, zero_pow hne]
  · change ((1 : ZMod 2) • x) ^ (2 ^ k) = (1 : ZMod 2) • (x ^ (2 ^ k))
    rw [one_smul, one_smul]

/-- The `ZMod 2`-linear span of pairwise products `{a * b | a ∈ A, b ∈ B}`. -/
def subspaceMul (A B : Submodule (ZMod 2) K) : Submodule (ZMod 2) K :=
  Submodule.span (ZMod 2) {z : K | ∃ a ∈ A, ∃ b ∈ B, z = a * b}

/-- Scaling a `ZMod 2`-subspace `A ≤ K` by a field element `e : K`. -/
def scaleSubspace (e : K) (A : Submodule (ZMod 2) K) : Submodule (ZMod 2) K :=
  A.map (LinearMap.mulLeft (ZMod 2) e)

lemma mem_scaleSubspace_iff {e : K} {A : Submodule (ZMod 2) K} {x : K} :
    x ∈ scaleSubspace e A ↔ ∃ a ∈ A, e * a = x := Iff.rfl

lemma mem_scaleSubspace_inv_iff {e : K} (he : e ≠ 0) {A : Submodule (ZMod 2) K} {x : K} :
    x ∈ scaleSubspace e⁻¹ A ↔ e * x ∈ A := by
  rw [mem_scaleSubspace_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← mul_assoc, mul_inv_cancel₀ he, one_mul]
    exact ha
  · intro h
    exact ⟨e * x, h, by rw [← mul_assoc, inv_mul_cancel₀ he, one_mul]⟩

lemma finrank_scaleSubspace [Fintype K] {e : K} (he : e ≠ 0) (A : Submodule (ZMod 2) K) :
    Module.finrank (ZMod 2) (scaleSubspace e A) = Module.finrank (ZMod 2) A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinj : Function.Injective (LinearMap.mulLeft (ZMod 2) e) :=
    fun x y h => mul_left_cancel₀ he h
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft (ZMod 2) e) hinj A).finrank_eq.symm

lemma mul_mem_subspaceMul {A B : Submodule (ZMod 2) K} {a b : K} (ha : a ∈ A) (hb : b ∈ B) :
    a * b ∈ subspaceMul A B :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

lemma subspaceMul_comm (A B : Submodule (ZMod 2) K) : subspaceMul A B = subspaceMul B A := by
  unfold subspaceMul
  congr 1
  ext z
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, mul_comm a b⟩
  · rintro ⟨b, hb, a, ha, rfl⟩; exact ⟨a, ha, b, hb, mul_comm b a⟩

lemma subspaceMul_mono {A₁ A₂ B₁ B₂ : Submodule (ZMod 2) K} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    subspaceMul A₁ B₁ ≤ subspaceMul A₂ B₂ := by
  apply Submodule.span_mono
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, hA ha, b, hB hb, rfl⟩

/-- Multiplicative stabilizer `{x : K | ∀ b ∈ B, x * b ∈ B}` of a `ZMod 2`-subspace `B ≤ K`,
upgraded to a `Subfield K` via finiteness of `K`. -/
def stabSubfield [Fintype K] (B : Submodule (ZMod 2) K) : Subfield K where
  carrier := {x : K | ∀ b ∈ B, x * b ∈ B}
  zero_mem' := fun b _ => by simp
  one_mem' := fun b hb => by simpa using hb
  add_mem' := fun hx hy b hb => by rw [add_mul]; exact B.add_mem (hx b hb) (hy b hb)
  mul_mem' := fun hx hy b hb => by rw [mul_assoc]; exact hx _ (hy b hb)
  neg_mem' := fun hx b hb => by rw [neg_eq_self_K]; exact hx b hb
  inv_mem' := fun {x} hx => by
    by_cases hx0 : x = 0
    · subst hx0; intro b _; simp
    · classical
      let S : Finset K := Finset.univ.filter (fun y : K => ∀ b ∈ B, y * b ∈ B)
      have hmaps : Set.MapsTo (fun y : K => x * y) (S : Set K) (S : Set K) := by
        intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hy ⊢
        intro b hb
        rw [mul_assoc]
        exact hx _ (hy b hb)
      have hinj : Set.InjOn (fun y : K => x * y) (S : Set K) :=
        fun y₁ _ y₂ _ h => mul_left_cancel₀ hx0 h
      have himg_sub : S.image (fun y : K => x * y) ⊆ S := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact hmaps hy
      have himg_card : (S.image (fun y : K => x * y)).card = S.card :=
        Finset.card_image_of_injOn hinj
      have himg_eq : S.image (fun y : K => x * y) = S :=
        Finset.eq_of_subset_of_card_le himg_sub himg_card.ge
      have h1 : (1 : K) ∈ S := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        intro b hb; simpa using hb
      rw [← himg_eq] at h1
      rcases Finset.mem_image.mp h1 with ⟨y, hyS, hxy⟩
      have hinv : x⁻¹ = y := by
        calc x⁻¹ = x⁻¹ * 1 := (mul_one _).symm
          _ = x⁻¹ * (x * y) := by rw [hxy]
          _ = (x⁻¹ * x) * y := (mul_assoc _ _ _).symm
          _ = y := by rw [inv_mul_cancel₀ hx0, one_mul]
      rw [hinv]
      exact (Finset.mem_filter.mp hyS).2

/-- If a subfield `H : Subfield K` contains a `ZMod 2`-subspace `A` of dimension `≥ 2`,
and `n = finrank (ZMod 2) K` is prime, then `H = ⊤` (every element of `K` lies in `H`)! -/
lemma subfield_eq_top_of_prime_finrank [Fintype K]
    (hn : Nat.Prime (Module.finrank (ZMod 2) K))
    (H : Subfield K) (A : Submodule (ZMod 2) K)
    (hA : ∀ x ∈ A, x ∈ H) (hdim : 2 ≤ Module.finrank (ZMod 2) A) :
    ∀ x : K, x ∈ H := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcharK : CharP K 2 := charTwo_of_zmod2_algebra (K := K)
  have hcharH : CharP H 2 :=
    (RingHom.charP_iff_charP H.subtype 2).mpr hcharK
  have : Algebra (ZMod 2) H := ZMod.algebra H 2
  have : Algebra H K := H.subtype.toAlgebra
  have htower : IsScalarTower (ZMod 2) H K :=
    ⟨fun c x y => by
      fin_cases c
      · change ((0 : ZMod 2) • x) • y = (0 : ZMod 2) • (x • y)
        simp
      · change ((1 : ZMod 2) • x) • y = (1 : ZMod 2) • (x • y)
        simp⟩
  have hdvd : Module.finrank (ZMod 2) H ∣ Module.finrank (ZMod 2) K :=
    ⟨Module.finrank H K, (Module.finrank_mul_finrank (ZMod 2) H K).symm⟩
  -- Embed A linearly into H over ZMod 2
  let incl : A →ₗ[ZMod 2] H :=
    { toFun := fun a => ⟨a.val, hA a.val a.property⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => by
        fin_cases c
        · apply Subtype.ext; change ((0 : ZMod 2) • a).val = ((0 : ZMod 2) • (⟨a.val, hA a.val a.property⟩ : H)).val
          simp
        · apply Subtype.ext; change ((1 : ZMod 2) • a).val = ((1 : ZMod 2) • (⟨a.val, hA a.val a.property⟩ : H)).val
          simp }
  have hinj : Function.Injective incl := fun a b h =>
    Subtype.ext (congrArg (fun z : H => z.val) h)
  have hle : Module.finrank (ZMod 2) A ≤ Module.finrank (ZMod 2) H :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hH_eq : Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) K := by
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · omega
    · exact heq
  have hcardH : Fintype.card H = 2 ^ Module.finrank (ZMod 2) H := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := H), ZMod.card]
  have hcardK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K), ZMod.card]
  have hcard_eq : Fintype.card H = Fintype.card K := by rw [hcardH, hcardK, hH_eq]
  have hsurj : Function.Surjective H.subtype :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard_eq)).mp
      Subtype.val_injective
  intro x
  obtain ⟨⟨y, hy⟩, rfl⟩ := hsurj x
  exact hy

/-- **Linear Dyson `e`-Transform:** For any nonzero `e : K`, the transformed subspaces
`A' = A ⊓ e⁻¹ B` and `B' = B ⊔ e A` satisfy `finrank A' + finrank B' = finrank A + finrank B`
and `subspaceMul A' B' ≤ subspaceMul A B`. -/
lemma dyson_e_transform [Fintype K] {e : K} (he : e ≠ 0) (A B : Submodule (ZMod 2) K) :
    Module.finrank (ZMod 2) (A ⊓ scaleSubspace e⁻¹ B : Submodule (ZMod 2) K) +
      Module.finrank (ZMod 2) (B ⊔ scaleSubspace e A : Submodule (ZMod 2) K) =
      Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B ∧
    subspaceMul (A ⊓ scaleSubspace e⁻¹ B) (B ⊔ scaleSubspace e A) ≤ subspaceMul A B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · have hgrass := Submodule.finrank_sup_add_finrank_inf_eq B (scaleSubspace e A)
    have hinf_eq : scaleSubspace e (A ⊓ scaleSubspace e⁻¹ B) = B ⊓ scaleSubspace e A := by
      ext x
      simp only [Submodule.mem_inf, mem_scaleSubspace_iff]
      constructor
      · rintro ⟨a, ⟨haA, haB⟩, rfl⟩
        exact ⟨(mem_scaleSubspace_inv_iff he).mp haB, a, haA, rfl⟩
      · rintro ⟨hxB, a, haA, rfl⟩
        exact ⟨a, ⟨haA, (mem_scaleSubspace_inv_iff he).mpr hxB⟩, rfl⟩
    have h1 : Module.finrank (ZMod 2) (A ⊓ scaleSubspace e⁻¹ B : Submodule (ZMod 2) K) =
        Module.finrank (ZMod 2) (B ⊓ scaleSubspace e A : Submodule (ZMod 2) K) := by
      rw [← hinf_eq, finrank_scaleSubspace he]
    rw [h1, finrank_scaleSubspace he] at *
    omega
  · rw [subspaceMul, Submodule.span_le]
    rintro z ⟨a', ha', b', hb', rfl⟩
    rcases Submodule.mem_inf.mp ha' with ⟨ha'A, ha'B⟩
    have hea' : e * a' ∈ B := (mem_scaleSubspace_inv_iff he).mp ha'B
    rcases Submodule.mem_sup.mp hb' with ⟨b, hbB, y, hy, rfl⟩
    rcases (mem_scaleSubspace_iff.mp hy) with ⟨a, haA, rfl⟩
    have hsplit : a' * (b + e * a) = a' * b + a * (e * a') := by ring
    rw [hsplit]
    exact (subspaceMul A B).add_mem (mul_mem_subspaceMul ha'A hbB) (mul_mem_subspaceMul haA hea')

/-- **Theorem 1 (Linear Cauchy–Davenport over Prime-Degree Extensions of `𝔽_2`):**
If `n = finrank (ZMod 2) K` is prime and `A, B ≤ K` are nonzero `ZMod 2`-subspaces, then
`min n (finrank A + finrank B - 1) ≤ finrank (subspaceMul A B)`. -/
theorem linear_cauchy_davenport [Fintype K] (hn : Nat.Prime (Module.finrank (ZMod 2) K))
    (A B : Submodule (ZMod 2) K)
    (hA : 1 ≤ Module.finrank (ZMod 2) A) (hB : 1 ≤ Module.finrank (ZMod 2) B) :
    min (Module.finrank (ZMod 2) K)
        (Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B - 1) ≤
      Module.finrank (ZMod 2) (subspaceMul A B) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  suffices hstrong : ∀ k : ℕ, 1 ≤ k →
      ∀ (A B : Submodule (ZMod 2) K),
        Module.finrank (ZMod 2) A = k → 1 ≤ Module.finrank (ZMod 2) B →
        min (Module.finrank (ZMod 2) K) (k + Module.finrank (ZMod 2) B - 1) ≤
          Module.finrank (ZMod 2) (subspaceMul A B) by
    exact hstrong (Module.finrank (ZMod 2) A) hA A B rfl hB
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk A B hAk hB
    have hAne : ∃ a₀ ∈ A, a₀ ≠ 0 := by
      by_contra h; push Not at h
      have hbot : A = ⊥ := (Submodule.eq_bot_iff A).mpr h
      rw [hbot, finrank_bot] at hAk; omega
    have hBne : ∃ b₀ ∈ B, b₀ ≠ 0 := by
      by_contra h; push Not at h
      have hbot : B = ⊥ := (Submodule.eq_bot_iff B).mpr h
      rw [hbot, finrank_bot] at hB; omega
    by_cases hk1 : k = 1
    · obtain ⟨a₀, ha₀A, ha₀0⟩ := hAne
      have hsub : scaleSubspace a₀ B ≤ subspaceMul A B := by
        intro z hz
        rcases mem_scaleSubspace_iff.mp hz with ⟨b, hbB, rfl⟩
        exact mul_mem_subspaceMul ha₀A hbB
      have hle : Module.finrank (ZMod 2) B ≤ Module.finrank (ZMod 2) (subspaceMul A B) := by
        rw [← finrank_scaleSubspace ha₀0 B]
        exact Submodule.finrank_mono hsub
      subst hk1
      exact le_trans (min_le_right _ _) (by omega)
    · have hk2 : 2 ≤ k := by omega
      by_cases hsplit : ∃ a₀ ∈ A, a₀ ≠ 0 ∧ ∃ b₀ ∈ B, b₀ ≠ 0 ∧
          ¬(scaleSubspace (b₀ * a₀⁻¹) A ≤ B)
      · obtain ⟨a₀, ha₀A, ha₀0, b₀, hb₀B, hb₀0, hnotle⟩ := hsplit
        let e : K := b₀ * a₀⁻¹
        have he0 : e ≠ 0 := mul_ne_zero hb₀0 (inv_ne_zero ha₀0)
        let A' : Submodule (ZMod 2) K := A ⊓ scaleSubspace e⁻¹ B
        let B' : Submodule (ZMod 2) K := B ⊔ scaleSubspace e A
        obtain ⟨hdim_eq, hmul_le⟩ := dyson_e_transform he0 A B
        have ha₀_mem : a₀ ∈ A' := by
          refine Submodule.mem_inf.mpr ⟨ha₀A, (mem_scaleSubspace_inv_iff he0).mpr ?_⟩
          have : e * a₀ = b₀ := by dsimp only [e]; rw [mul_assoc, inv_mul_cancel₀ ha₀0, mul_one]
          rw [this]; exact hb₀B
        have hA'_pos : 1 ≤ Module.finrank (ZMod 2) A' := by
          by_contra h0
          have hbot : A' = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          have ha₀_zero : a₀ = 0 := by rw [hbot] at ha₀_mem; exact ha₀_mem
          exact ha₀0 ha₀_zero
        have hA'_lt : Module.finrank (ZMod 2) A' < k := by
          have hne : A' ≠ A := by
            intro heq
            apply hnotle
            intro z hz
            rcases mem_scaleSubspace_iff.mp hz with ⟨a, haA, rfl⟩
            have haA' : a ∈ A' := heq.symm ▸ haA
            exact (mem_scaleSubspace_inv_iff he0).mp (Submodule.mem_inf.mp haA').2
          have hlt : Module.finrank (ZMod 2) A' < Module.finrank (ZMod 2) A :=
            Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hne)
          omega
        have hB'_pos : 1 ≤ Module.finrank (ZMod 2) B' :=
          le_trans hB (Submodule.finrank_mono le_sup_left)
        have hrec := ih (Module.finrank (ZMod 2) A') hA'_lt hA'_pos A' B' rfl hB'_pos
        have hsum : Module.finrank (ZMod 2) A' + Module.finrank (ZMod 2) B' =
            k + Module.finrank (ZMod 2) B := by
          change Module.finrank (ZMod 2) (A ⊓ scaleSubspace e⁻¹ B : Submodule (ZMod 2) K) +
              Module.finrank (ZMod 2) (B ⊔ scaleSubspace e A : Submodule (ZMod 2) K) =
              k + Module.finrank (ZMod 2) B
          omega
        rw [hsum] at hrec
        exact le_trans hrec (Submodule.finrank_mono hmul_le)
      · push Not at hsplit
        obtain ⟨a₀, ha₀A, ha₀0⟩ := hAne
        obtain ⟨b₀, hb₀B, hb₀0⟩ := hBne
        let A₁ : Submodule (ZMod 2) K := scaleSubspace a₀⁻¹ A
        have hA₁_dim : 2 ≤ Module.finrank (ZMod 2) A₁ := by
          change 2 ≤ Module.finrank (ZMod 2) (scaleSubspace a₀⁻¹ A)
          rw [finrank_scaleSubspace (inv_ne_zero ha₀0), hAk]; exact hk2
        have hA₁_stab : ∀ x ∈ A₁, x ∈ stabSubfield B := by
          intro x hx b hbB
          rcases mem_scaleSubspace_iff.mp hx with ⟨a, haA, rfl⟩
          by_cases hb0 : b = 0
          · subst hb0; simp
          · have hle := hsplit a₀ ha₀A ha₀0 b hbB hb0
            have hmem : (b * a₀⁻¹) * a ∈ scaleSubspace (b * a₀⁻¹) A :=
              mem_scaleSubspace_iff.mpr ⟨a, haA, rfl⟩
            have hres := hle hmem
            have heq : a₀⁻¹ * a * b = b * a₀⁻¹ * a := by ring
            rw [heq]; exact hres
        have htop : ∀ x : K, x ∈ stabSubfield B :=
          subfield_eq_top_of_prime_finrank hn (stabSubfield B) A₁ hA₁_stab hA₁_dim
        have hB_top : B = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hmem := htop (x * b₀⁻¹) b₀ hb₀B
          have : x * b₀⁻¹ * b₀ = x := by rw [mul_assoc, inv_mul_cancel₀ hb₀0, mul_one]
          rw [this] at hmem; exact hmem
        have hmul_top : subspaceMul A B = ⊤ := by
          rw [eq_top_iff]
          intro x _
          have hbx : a₀⁻¹ * x ∈ B := hB_top ▸ Submodule.mem_top
          have : a₀ * (a₀⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ ha₀0, one_mul]
          rw [← this]
          exact mul_mem_subspaceMul ha₀A hbx
        rw [hmul_top, finrank_top]
        exact min_le_left _ _

/-- `ZMod 2`-linear span of `t`-fold products `{∏ k, v k | ∀ k, v k ∈ Z k}`. -/
def subspaceProd {t : ℕ} (Z : Fin t → Submodule (ZMod 2) K) : Submodule (ZMod 2) K :=
  Submodule.span (ZMod 2) {z : K | ∃ v : Fin t → K, (∀ k, v k ∈ Z k) ∧ z = ∏ k, v k}

lemma subspaceProd_succ {t : ℕ} (Z : Fin (t + 1) → Submodule (ZMod 2) K) :
    subspaceMul (subspaceProd (fun i : Fin t => Z i.castSucc)) (Z (Fin.last t)) ≤
      subspaceProd Z := by
  rw [subspaceMul, Submodule.span_le]
  rintro z ⟨a, ha, b, hb, rfl⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro y ⟨v, hv, rfl⟩
    refine Submodule.subset_span ⟨Fin.snoc v b, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · simpa using hb
      · intro i; simpa using hv i
    · rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_last, Fin.snoc_castSucc]
  · simp
  · intro x y _ _ hx hy
    rw [add_mul]; exact (subspaceProd Z).add_mem hx hy
  · intro c x _ hx
    rw [smul_mul_assoc]; exact (subspaceProd Z).smul_mem c hx

/-- Iterated Linear Cauchy–Davenport for `t ≥ 1` nonzero `ZMod 2`-subspaces of `K` (`finrank K` prime). -/
theorem linear_cauchy_davenport_prod [Fintype K] (hn : Nat.Prime (Module.finrank (ZMod 2) K))
    {t : ℕ} (ht : 1 ≤ t) (Z : Fin t → Submodule (ZMod 2) K)
    (hZ : ∀ k : Fin t, 1 ≤ Module.finrank (ZMod 2) (Z k)) :
    min (Module.finrank (ZMod 2) K)
        ((∑ k : Fin t, (Module.finrank (ZMod 2) (Z k) - 1)) + 1) ≤
      Module.finrank (ZMod 2) (subspaceProd Z) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction t with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      have hsub : Z 0 ≤ subspaceProd Z := by
        intro x hx
        refine Submodule.subset_span ⟨fun _ => x, fun k => ?_, ?_⟩
        · fin_cases k; exact hx
        · simp
      have hle : Module.finrank (ZMod 2) (Z 0) ≤ Module.finrank (ZMod 2) (subspaceProd Z) :=
        Submodule.finrank_mono hsub
      have hpos := hZ 0
      rw [Fin.sum_univ_one]
      exact le_trans (min_le_right _ _) (by omega)
    · have hm1 : 1 ≤ m := by omega
      let Z' : Fin m → Submodule (ZMod 2) K := fun i => Z i.castSucc
      have hZ' : ∀ i : Fin m, 1 ≤ Module.finrank (ZMod 2) (Z' i) := fun i => hZ i.castSucc
      have hrec := ih hm1 Z' hZ'
      have hposP : 1 ≤ Module.finrank (ZMod 2) (subspaceProd Z') := by
        have h1 : 1 ≤ Module.finrank (ZMod 2) K := hn.one_le
        have h2 : 1 ≤ (∑ k : Fin m, (Module.finrank (ZMod 2) (Z' k) - 1)) + 1 := by omega
        exact le_trans (le_min h1 h2) hrec
      have hlcd := linear_cauchy_davenport hn (subspaceProd Z') (Z (Fin.last m)) hposP (hZ (Fin.last m))
      have hmono : Module.finrank (ZMod 2) (subspaceMul (subspaceProd Z') (Z (Fin.last m))) ≤
          Module.finrank (ZMod 2) (subspaceProd Z) :=
        Submodule.finrank_mono (subspaceProd_succ Z)
      have hstep : min (Module.finrank (ZMod 2) K)
          ((∑ k : Fin (m + 1), (Module.finrank (ZMod 2) (Z k) - 1)) + 1) ≤
          min (Module.finrank (ZMod 2) K)
            (Module.finrank (ZMod 2) (subspaceProd Z') + Module.finrank (ZMod 2) (Z (Fin.last m)) - 1) := by
        rw [Fin.sum_univ_castSucc]
        have hlast := hZ (Fin.last m)
        apply le_min (min_le_left _ _)
        by_cases hmin : Module.finrank (ZMod 2) K ≤
            (∑ i : Fin m, (Module.finrank (ZMod 2) (Z' i) - 1)) + 1
        · have hP : Module.finrank (ZMod 2) K ≤ Module.finrank (ZMod 2) (subspaceProd Z') := by
            rwa [min_eq_left hmin] at hrec
          exact le_trans (min_le_left _ _) (by omega)
        · have hP : (∑ i : Fin m, (Module.finrank (ZMod 2) (Z' i) - 1)) + 1 ≤
              Module.finrank (ZMod 2) (subspaceProd Z') := by
            rw [min_eq_right (by omega)] at hrec; exact hrec
          have hsum_eq : (∑ i : Fin m, (Module.finrank (ZMod 2) (Z i.castSucc) - 1)) =
              ∑ i : Fin m, (Module.finrank (ZMod 2) (Z' i) - 1) := rfl
          rw [hsum_eq]
          exact le_trans (min_le_right _ _) (by omega)
      exact le_trans hstep (le_trans hlcd hmono)

/-- For prime degree `[K : 𝔽_2] = n` and `t ≥ 1` nonzero subspaces `Z : Fin t → Submodule (ZMod 2) K`
(`∀ k, 1 ≤ finrank (Z k)`), if `n ≤ ∑ k, (finrank (Z k) - 1) + 1`, then `subspaceProd Z = ⊤`. -/
theorem subspaceProd_eq_top_of_sum_ge [Fintype K] (hn : Nat.Prime (Module.finrank (ZMod 2) K))
    {t : ℕ} (ht : 1 ≤ t) (Z : Fin t → Submodule (ZMod 2) K)
    (hZ : ∀ k : Fin t, 1 ≤ Module.finrank (ZMod 2) (Z k))
    (hsum : Module.finrank (ZMod 2) K ≤
      (∑ k : Fin t, (Module.finrank (ZMod 2) (Z k) - 1)) + 1) :
    subspaceProd Z = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hge := linear_cauchy_davenport_prod hn ht Z hZ
  rw [min_eq_left hsum] at hge
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)

end LinearCauchyDavenport

/-! ## Section 2: Moore Determinant in Char 2 & Exact Linearized Kernel Theorem -/

section MooreDeterminant

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The `w × w` Moore matrix `M_{i, j} = (v i)^(2^j)`. -/
def mooreMatrix {w : ℕ} (v : Fin w → K) : Matrix (Fin w) (Fin w) K :=
  Matrix.of fun i j => v i ^ (2 ^ j.val)

/-- The Moore determinant `det((v i)^(2^j))`. -/
def mooreDet {w : ℕ} (v : Fin w → K) : K :=
  (mooreMatrix v).det

/-- In characteristic 2, `Matrix.det M` equals the unsigned permutation sum (permanent)! -/
lemma det_eq_sum_perm_char2 {w : ℕ} (M : Matrix (Fin w) (Fin w) K) :
    M.det = ∑ σ : Equiv.Perm (Fin w), ∏ j : Fin w, M (σ j) j := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsign : (Equiv.Perm.sign σ : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · simp
    · simpa using neg_one_eq_one_K (K := K)
  rw [Units.smul_def, zsmul_eq_mul, hsign, one_mul]

lemma mooreDet_eq_sum_perm {w : ℕ} (v : Fin w → K) :
    mooreDet v = ∑ σ : Equiv.Perm (Fin w), ∏ j : Fin w, (v (σ j)) ^ (2 ^ j.val) := by
  simpa [mooreDet, mooreMatrix] using det_eq_sum_perm_char2 (mooreMatrix v)

/-- Cofactor of column `j` in the last row of `mooreMatrix (Fin.snoc u z)` (independent of `z`!). -/
def mooreCofactor {w : ℕ} (u : Fin w → K) (j : Fin (w + 1)) : K :=
  (Matrix.of fun (i : Fin w) (c : Fin w) => u i ^ (2 ^ (j.succAbove c).val)).det

/-- Univariate linearized polynomial `P_u(X) = ∑ j, cofactor(u, j) * X^(2^j)` matching `mooreDet (Fin.snoc u X)`. -/
noncomputable def moorePoly {w : ℕ} (u : Fin w → K) : Polynomial K :=
  ∑ j : Fin (w + 1), Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val)

omit [Algebra (ZMod 2) K] in
lemma mooreCofactor_last {w : ℕ} (u : Fin w → K) :
    mooreCofactor u (Fin.last w) = mooreDet u := by
  unfold mooreCofactor mooreDet mooreMatrix
  congr 1; ext i c
  simp [Fin.succAbove_last]

lemma moorePoly_eval {w : ℕ} (u : Fin w → K) (z : K) :
    Polynomial.eval z (moorePoly u) = mooreDet (Fin.snoc u z) := by
  unfold moorePoly mooreDet
  rw [Matrix.det_succ_row (mooreMatrix (Fin.snoc u z)) (Fin.last w)]
  change Polynomial.evalRingHom z (∑ j : Fin (w + 1), Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsign : (-1 : K) ^ ((Fin.last w : ℕ) + (j : ℕ)) = 1 := by
    rw [neg_one_eq_one_K, one_pow]
  rw [hsign, one_mul]
  change Polynomial.eval z (Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val)) = _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hrow : mooreMatrix (Fin.snoc u z) (Fin.last w) j = z ^ (2 ^ j.val) := by
    simp [mooreMatrix, Fin.snoc_last]
  have hsub : (mooreMatrix (Fin.snoc u z)).submatrix (Fin.last w).succAbove j.succAbove =
      Matrix.of (fun (i : Fin w) (c : Fin w) => u i ^ (2 ^ (j.succAbove c).val)) := by
    ext i c
    simp [mooreMatrix, Fin.succAbove_last, Fin.snoc_castSucc]
  rw [hrow, hsub, mul_comm]
  rfl

omit [Algebra (ZMod 2) K] in
lemma moorePoly_coeff_top {w : ℕ} (u : Fin w → K) :
    (moorePoly u).coeff (2 ^ w) = mooreDet u := by
  unfold moorePoly
  change Polynomial.lcoeff K (2 ^ w) (∑ j : Fin (w + 1), Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val)) = _
  rw [map_sum]
  rw [Finset.sum_eq_single (Fin.last w)]
  · change (Polynomial.C (mooreCofactor u (Fin.last w)) * Polynomial.X ^ (2 ^ (Fin.last w).val)).coeff (2 ^ w) = _
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [mooreCofactor_last]
  · intro j _ hne
    change (Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val)).coeff (2 ^ w) = 0
    rw [Polynomial.coeff_C_mul_X_pow]
    have hlt : j.val < w := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hne (Fin.ext h))
    have hne_pow : 2 ^ w ≠ 2 ^ j.val :=
      ne_of_gt (Nat.pow_lt_pow_right (by norm_num) hlt)
    simp [hne_pow]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Algebra (ZMod 2) K] in
lemma moorePoly_natDegree_le {w : ℕ} (u : Fin w → K) :
    (moorePoly u).natDegree ≤ 2 ^ w := by
  unfold moorePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have h1 : (Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val)).natDegree ≤ 2 ^ j.val :=
    le_trans (Polynomial.natDegree_C_mul_le _ _) (Polynomial.natDegree_X_pow_le _)
  exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp j.isLt))

/-- `z ↦ mooreDet (Fin.snoc u z)` as an explicit `ZMod 2`-linear map `K →ₗ[ZMod 2] K`. -/
def mooreSnocLinMap {w : ℕ} (u : Fin w → K) : K →ₗ[ZMod 2] K where
  toFun := fun z => mooreDet (Fin.snoc u z)
  map_add' := fun x y => by
    rw [← moorePoly_eval, ← moorePoly_eval, ← moorePoly_eval]
    unfold moorePoly
    change Polynomial.evalRingHom (x + y) _ = Polynomial.evalRingHom x _ + Polynomial.evalRingHom y _
    simp only [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Polynomial.eval (x + y) (Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val)) =
      Polynomial.eval x (Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val)) +
      Polynomial.eval y (Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      add_pow_two_pow_K, mul_add]
  map_smul' := fun c x => by
    rw [← moorePoly_eval, ← moorePoly_eval]
    unfold moorePoly
    change Polynomial.evalRingHom (c • x) _ = c • Polynomial.evalRingHom x _
    simp only [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Polynomial.eval (c • x) (Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val)) =
      c • Polynomial.eval x (Polynomial.C (mooreCofactor u j) * Polynomial.X ^ (2 ^ j.val))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      smul_zmod2_pow_two_pow_K, Algebra.mul_smul_comm]

lemma mooreDet_snoc_mem_span_eq_zero {w : ℕ} (u : Fin w → K) {z : K}
    (hz : z ∈ Submodule.span (ZMod 2) (Set.range u)) :
    mooreDet (Fin.snoc u z) = 0 := by
  have hmem : z ∈ LinearMap.ker (mooreSnocLinMap u) := by
    refine (Submodule.span_le.mpr ?_) hz
    rintro _ ⟨i, rfl⟩
    change mooreDet (Fin.snoc u (u i)) = 0
    unfold mooreDet
    refine Matrix.det_zero_of_row_eq (i := i.castSucc) (j := Fin.last w)
      (Fin.castSucc_lt_last i).ne ?_
    ext c
    simp [mooreMatrix, Fin.snoc_castSucc, Fin.snoc_last]
  exact hmem

/-- **Theorem 2A (Exact Kernel of Moore Determinant):**
If `u : Fin w → K` is `ZMod 2`-linearly independent, then `mooreDet u ≠ 0` AND
`mooreDet (Fin.snoc u z) = 0 ↔ z ∈ span (ZMod 2) (range u)`! -/
theorem mooreDet_ne_zero_and_ker [Fintype K] {w : ℕ} :
    ∀ (u : Fin w → K), LinearIndependent (ZMod 2) u →
      mooreDet u ≠ 0 ∧
      ∀ z : K, mooreDet (Fin.snoc u z) = 0 ↔ z ∈ Submodule.span (ZMod 2) (Set.range u) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction w with
  | zero =>
    intro u _
    have hdet : mooreDet u = 1 := by
      unfold mooreDet mooreMatrix
      simp
    refine ⟨by rw [hdet]; exact one_ne_zero, fun z => ?_⟩
    have hsnoc : mooreDet (Fin.snoc u z) = z := by
      rw [← moorePoly_eval]
      unfold moorePoly
      simp [mooreCofactor]
    rw [hsnoc, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
  | succ m ih =>
    intro u hu
    let u₀ : Fin m → K := Fin.init u
    have hu₀_li : LinearIndependent (ZMod 2) u₀ :=
      hu.comp Fin.castSucc (Fin.castSucc_injective m)
    obtain ⟨_, hker₀⟩ := ih u₀ hu₀_li
    have hlast_nmem : u (Fin.last m) ∉ Submodule.span (ZMod 2) (Set.range u₀) := by
      intro hmem
      have hlin := hu.notMem_span_image (Finset.notMem_erase (Fin.last m) Finset.univ)
      apply hlin
      have hr : Set.range u₀ ⊆ u '' (Finset.univ.erase (Fin.last m) : Set (Fin (m + 1))) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, by simp [Fin.castSucc_ne_last], rfl⟩
      exact Submodule.span_mono hr hmem
    have hdet_u : mooreDet u ≠ 0 := by
      have hsnoc_eq : Fin.snoc u₀ (u (Fin.last m)) = u := Fin.snoc_init_self u
      rw [← hsnoc_eq]
      exact fun h => hlast_nmem ((hker₀ (u (Fin.last m))).mp h)
    refine ⟨hdet_u, fun z => ?_⟩
    constructor
    · intro hzero
      have hP_ne : moorePoly u ≠ 0 := by
        intro h0
        have htop := moorePoly_coeff_top u
        rw [h0, Polynomial.coeff_zero] at htop
        exact hdet_u htop.symm
      let U : Submodule (ZMod 2) K := Submodule.span (ZMod 2) (Set.range u)
      let Uset : Finset K := Finset.univ.filter (· ∈ U)
      let Rset : Finset K := (moorePoly u).roots.toFinset
      have hU_sub_R : Uset ⊆ Rset := by
        intro x hx
        have hxU : x ∈ U := (Finset.mem_filter.mp hx).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, moorePoly_eval]
        exact mooreDet_snoc_mem_span_eq_zero u hxU
      have hU_card : Uset.card = 2 ^ (m + 1) := by
        have hfin : Module.finrank (ZMod 2) U = m + 1 := by
          rw [finrank_span_eq_card hu, Fintype.card_fin]
        have hcardU : Fintype.card U = 2 ^ (m + 1) := by
          rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card, hfin]
        have hcoe : Uset.card = Fintype.card U := by
          rw [Fintype.card_subtype]
        rw [hcoe, hcardU]
      have hR_le : Rset.card ≤ 2 ^ (m + 1) :=
        le_trans (Multiset.toFinset_card_le _)
          (le_trans (Polynomial.card_roots' (moorePoly u)) (moorePoly_natDegree_le u))
      have hUR_eq : Uset = Rset := Finset.eq_of_subset_of_card_le hU_sub_R (by omega)
      have hzR : z ∈ Rset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, moorePoly_eval]
        exact hzero
      rw [← hUR_eq] at hzR
      exact (Finset.mem_filter.mp hzR).2
    · exact mooreDet_snoc_mem_span_eq_zero u

/-- **Theorem 2B (Moore Determinant Image Dimension):**
Given `Y : Submodule (ZMod 2) K` with `w ≥ 1` and `w ≤ finrank Y`, there exist `w - 1` vectors
`u : Fin (w - 1) → K` in `Y` such that the image subspace `Z = {mooreDet (snoc u y) | y ∈ Y}`
satisfies `finrank Z = finrank Y - w + 1 ≥ 1`! -/
theorem exists_moore_image_subspace [Fintype K] (Y : Submodule (ZMod 2) K) {w : ℕ}
    (hw1 : 1 ≤ w) (hwY : w ≤ Module.finrank (ZMod 2) Y) :
    ∃ (u : Fin (w - 1) → K), (∀ i, u i ∈ Y) ∧
      Module.finrank (ZMod 2) (LinearMap.range ((mooreSnocLinMap u).comp Y.subtype)) =
        Module.finrank (ZMod 2) Y - w + 1 ∧
      1 ≤ Module.finrank (ZMod 2) (LinearMap.range ((mooreSnocLinMap u).comp Y.subtype)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let bY := Module.finBasis (ZMod 2) Y
  have hle : w - 1 ≤ Module.finrank (ZMod 2) Y := by omega
  let uY : Fin (w - 1) → Y := fun i => bY (Fin.castLE hle i)
  let u : Fin (w - 1) → K := fun i => (uY i).val
  have huY_li : LinearIndependent (ZMod 2) uY :=
    bY.linearIndependent.comp (Fin.castLE hle) (Fin.castLE_injective hle)
  have hu_li : LinearIndependent (ZMod 2) u :=
    huY_li.map' Y.subtype Y.ker_subtype
  refine ⟨u, fun i => (uY i).property, ?_⟩
  let f : Y →ₗ[ZMod 2] K := (mooreSnocLinMap u).comp Y.subtype
  have hker : LinearMap.ker f = Submodule.span (ZMod 2) (Set.range uY) := by
    ext y
    change mooreDet (Fin.snoc u y.val) = 0 ↔ y ∈ Submodule.span (ZMod 2) (Set.range uY)
    rw [(mooreDet_ne_zero_and_ker u hu_li).2 y.val]
    have hmap : (Submodule.span (ZMod 2) (Set.range uY)).map Y.subtype =
        Submodule.span (ZMod 2) (Set.range u) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap]
    constructor
    · rintro ⟨y', hy', heq⟩
      exact (Subtype.ext heq : y' = y) ▸ hy'
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker f) = w - 1 := by
    rw [hker, finrank_span_eq_card huY_li, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hker_dim] at hrn
  change Module.finrank (ZMod 2) (LinearMap.range f) = Module.finrank (ZMod 2) Y - w + 1 ∧
    1 ≤ Module.finrank (ZMod 2) (LinearMap.range f)
  omega

end MooreDeterminant

/-! ## Section 3: Monotone Tail-Dominance, Polynomial-Time `O(r·t)` DP Evaluator, & Exact `W`-Fold Discrete Derivative -/

section MonotoneAndDerivative


lemma bskWeight_pos {r : ℕ} (i : Fin r) : 1 ≤ bskWeight r i := by
  unfold bskWeight; have := i.isLt; omega

lemma bskWeight_le {r : ℕ} (i : Fin r) : bskWeight r i ≤ r := Nat.sub_le _ _

lemma bskWeight_strictAnti {r : ℕ} {i j : Fin r} (h : i < j) : bskWeight r j < bskWeight r i := by
  unfold bskWeight; have := i.isLt; have := j.isLt; have : i.val < j.val := h; omega

lemma bskWeight_anti {r : ℕ} {i j : Fin r} (h : i ≤ j) : bskWeight r j ≤ bskWeight r i := by
  unfold bskWeight; have : i.val ≤ j.val := h; omega

lemma bskWeight_inj {r : ℕ} {i j : Fin r} (h : bskWeight r i = bskWeight r j) : i = j := by
  unfold bskWeight at h
  have := i.isLt; have := j.isLt
  exact Fin.ext (by omega)

/-- **Lemma 3 (Monotone Tail-Dominance):**
For two `t`-subsets `I, S ⊆ Fin r`, if the tail-weight sum of `I` dominates that of `S` at
every threshold `s ∈ S`, then `I = S` uniquely! -/
theorem monotone_tail_dominance {r t : ℕ} (I S : Finset (Fin r))
    (hI : I.card = t) (hS : S.card = t)
    (hdom : ∀ s ∈ S,
      ∑ i ∈ S.filter (fun i => s ≤ i), bskWeight r i ≤
        ∑ m ∈ I.filter (fun m => s ≤ m), bskWeight r m) :
    I = S := by
  by_cases ht : t = 0
  · subst ht
    rw [Finset.card_eq_zero.mp hI, Finset.card_eq_zero.mp hS]
  · let sEmb : Fin t ↪o Fin r := S.orderEmbOfFin hS
    let mEmb : Fin t ↪o Fin r := I.orderEmbOfFin hI
    have hs_range : (Finset.univ : Finset (Fin t)).image sEmb = S := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hr : Set.range sEmb = (S : Set (Fin r)) := Finset.range_orderEmbOfFin S hS
      simpa [Set.mem_range] using Set.ext_iff.mp hr x
    have hm_range : (Finset.univ : Finset (Fin t)).image mEmb = I := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hr : Set.range mEmb = (I : Set (Fin r)) := Finset.range_orderEmbOfFin I hI
      simpa [Set.mem_range] using Set.ext_iff.mp hr x
    -- Step 1: Show ∀ q : Fin t, sEmb q ≤ mEmb q!
    have hle_all : ∀ q : Fin t, sEmb q ≤ mEmb q := by
      by_contra hnot
      push Not at hnot
      let bad : Finset (Fin t) := Finset.univ.filter (fun q => mEmb q < sEmb q)
      have hbad_ne : bad.Nonempty := by
        obtain ⟨q, hq⟩ := hnot
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
      let k : Fin t := bad.max' hbad_ne
      have hk_mem : k ∈ bad := Finset.max'_mem bad hbad_ne
      have hk_lt : mEmb k < sEmb k := (Finset.mem_filter.mp hk_mem).2
      have hgt_ge : ∀ q : Fin t, k < q → sEmb q ≤ mEmb q := by
        intro q hkq
        by_contra hlt
        push Not at hlt
        have hq_bad : q ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt⟩
        have hq_le : q ≤ k := Finset.le_max' bad q hq_bad
        exact not_lt_of_ge hq_le hkq
      -- Upper bound on I.filter (sEmb k ≤ ·): every element is mEmb q with k < q!
      have hI_sub : I.filter (fun m => sEmb k ≤ m) ⊆
          (Finset.univ.filter (fun q : Fin t => k < q)).image mEmb := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, hsm⟩
        rw [← hm_range] at hmI
        rcases Finset.mem_image.mp hmI with ⟨q, _, rfl⟩
        refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩, rfl⟩
        by_contra hqk
        push Not at hqk
        have hmle : mEmb q ≤ mEmb k := mEmb.monotone hqk
        exact not_lt_of_ge (le_trans hsm hmle) hk_lt
      have hI_sum : ∑ m ∈ I.filter (fun m => sEmb k ≤ m), bskWeight r m ≤
          ∑ q ∈ Finset.univ.filter (fun q : Fin t => k < q), bskWeight r (mEmb q) := by
        calc ∑ m ∈ I.filter (fun m => sEmb k ≤ m), bskWeight r m
            ≤ ∑ m ∈ (Finset.univ.filter (fun q : Fin t => k < q)).image mEmb, bskWeight r m :=
              Finset.sum_le_sum_of_subset hI_sub
          _ = ∑ q ∈ Finset.univ.filter (fun q : Fin t => k < q), bskWeight r (mEmb q) :=
              Finset.sum_image (fun a _ b _ h => mEmb.injective h)
      have hcmp : ∑ q ∈ Finset.univ.filter (fun q : Fin t => k < q), bskWeight r (mEmb q) ≤
          ∑ q ∈ Finset.univ.filter (fun q : Fin t => k < q), bskWeight r (sEmb q) := by
        refine Finset.sum_le_sum fun q hq => ?_
        exact bskWeight_anti (hgt_ge q (Finset.mem_filter.mp hq).2)
      -- Lower bound on S.filter (sEmb k ≤ ·): equals image of {q | k ≤ q} under sEmb!
      have hS_eq : S.filter (fun i => sEmb k ≤ i) =
          (Finset.univ.filter (fun q : Fin t => k ≤ q)).image sEmb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hiS, hki⟩
          rw [← hs_range] at hiS
          rcases Finset.mem_image.mp hiS with ⟨q, _, rfl⟩
          exact ⟨q, sEmb.le_iff_le.mp hki, rfl⟩
        · rintro ⟨q, hkq, rfl⟩
          exact ⟨hs_range ▸ Finset.mem_image_of_mem sEmb (Finset.mem_univ q), sEmb.monotone hkq⟩
      have hS_sum : ∑ i ∈ S.filter (fun i => sEmb k ≤ i), bskWeight r i =
          bskWeight r (sEmb k) +
            ∑ q ∈ Finset.univ.filter (fun q : Fin t => k < q), bskWeight r (sEmb q) := by
        rw [hS_eq, Finset.sum_image (fun a _ b _ h => sEmb.injective h)]
        have hsplit : Finset.univ.filter (fun q : Fin t => k ≤ q) =
            insert k (Finset.univ.filter (fun q : Fin t => k < q)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
          rw [le_iff_eq_or_lt, eq_comm]
        rw [hsplit, Finset.sum_insert (by simp)]
      have hdomk := hdom (sEmb k) (hs_range ▸ Finset.mem_image_of_mem sEmb (Finset.mem_univ k))
      have hposk := bskWeight_pos (sEmb k)
      omega
    -- Step 2: Apply hdom at sEmb 0 to force equality on every coordinate!
    let q0 : Fin t := ⟨0, Nat.pos_of_ne_zero ht⟩
    have hq0_le : ∀ q : Fin t, q0 ≤ q := fun q => Nat.zero_le q.val
    have hS0 : S.filter (fun i => sEmb q0 ≤ i) = S := by
      ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hiS
      rw [← hs_range] at hiS
      rcases Finset.mem_image.mp hiS with ⟨q, _, rfl⟩
      exact sEmb.monotone (hq0_le q)
    have hI0 : I.filter (fun m => sEmb q0 ≤ m) = I := by
      ext m; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hmI
      rw [← hm_range] at hmI
      rcases Finset.mem_image.mp hmI with ⟨q, _, rfl⟩
      exact le_trans (sEmb.monotone (hq0_le q)) (hle_all q)
    have hdom0 := hdom (sEmb q0) (hs_range ▸ Finset.mem_image_of_mem sEmb (Finset.mem_univ q0))
    rw [hS0, hI0, ← hs_range, ← hm_range,
      Finset.sum_image (fun a _ b _ h => sEmb.injective h),
      Finset.sum_image (fun a _ b _ h => mEmb.injective h)] at hdom0
    have hrev : ∑ q : Fin t, bskWeight r (mEmb q) ≤ ∑ q : Fin t, bskWeight r (sEmb q) :=
      Finset.sum_le_sum fun q _ => bskWeight_anti (hle_all q)
    have hsum_eq : ∑ q : Fin t, bskWeight r (mEmb q) = ∑ q : Fin t, bskWeight r (sEmb q) :=
      le_antisymm hrev hdom0
    have hpt : ∀ q : Fin t, bskWeight r (mEmb q) = bskWeight r (sEmb q) := fun q =>
      (Finset.sum_eq_sum_iff_of_le (fun i _ => bskWeight_anti (hle_all i))).mp hsum_eq q (Finset.mem_univ q)
    rw [← hm_range, ← hs_range]
    congr 1; funext q; exact bskWeight_inj (hpt q)

/-- Frobenius product `bskPow x w = ∏_{b < w} x^(2^b) = x^(2^w - 1)` (algebraic specification;
the bit-vector evaluator in `Defs.lean` implements the linear-in-weight powering recurrence). -/
def bskPow {R : Type*} [CommSemiring R] (x : R) (w : ℕ) : R :=
  ∏ b : Fin w, x ^ (2 ^ b.val)

lemma bskPow_eq_pow {R : Type*} [CommSemiring R] (x : R) (w : ℕ) :
    bskPow x w = x ^ (2 ^ w - 1) := by
  induction w with
  | zero => simp [bskPow]
  | succ k ih =>
      unfold bskPow at ih ⊢
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, ← pow_add]
      congr 1
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega

/-- Explicit Ben-Sasson–Kopparty symmetric power-product polynomial over `r` blocks of `K`. -/
def bskSym {R : Type*} [CommSemiring R] (r t : ℕ) (x : Fin r → R) : R :=
  ∑ I ∈ (Finset.univ : Finset (Fin r)).powersetCard t,
    ∏ i ∈ I, bskPow (x i) (bskWeight r i)

/-- One `O(t)` dynamic-programming update step for elementary symmetric polynomials. -/
def symDPStep {R : Type*} [CommSemiring R] (y : R) : List R → List R
  | [] => []
  | d0 :: rest => d0 :: List.zipWith (fun cur prev => cur + y * prev) rest (d0 :: rest)

/-- Dynamic-programming evaluator for all elementary symmetric polynomials `0..t` (`O(r · t)` ring
operations in the DP on precomputed inputs `ys` of length `r`). -/
def symDP {R : Type*} [CommSemiring R] (t : ℕ) (ys : List R) : List R :=
  ys.foldl (fun dp y => symDPStep y dp) (1 :: List.replicate t 0)

/-- Algebraic DP evaluator for `bskSym r t x` using `symDP` over `bskPow (x i) (bskWeight r i)`. -/
def bskSymDP {R : Type*} [CommSemiring R] (r t : ℕ) (x : Fin r → R) : R :=
  (symDP t (List.ofFn fun i : Fin r => bskPow (x i) (bskWeight r i))).getD t 0

lemma symDPStep_length {R : Type*} [CommSemiring R] (y : R) (dp : List R) :
    (symDPStep y dp).length = dp.length := by
  cases dp with
  | nil => rfl
  | cons d0 rest =>
      simp only [symDPStep, List.length_cons, List.length_zipWith]
      omega

lemma symDP_length {R : Type*} [CommSemiring R] (t : ℕ) (ys : List R) :
    (symDP t ys).length = t + 1 := by
  unfold symDP
  suffices h : ∀ (acc : List R) (l : List R), (l.foldl (fun dp y => symDPStep y dp) acc).length = acc.length by
    rw [h]; simp
  intro acc l
  induction l generalizing acc with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.foldl_cons, ih, symDPStep_length]

lemma symDPStep_getD_zero {R : Type*} [CommSemiring R] (y : R) (dp : List R) (h : 0 < dp.length) :
    (symDPStep y dp).getD 0 0 = dp.getD 0 0 := by
  cases dp with
  | nil => simp at h
  | cons d0 rest => rfl

lemma symDPStep_getD_succ {R : Type*} [CommSemiring R] (y : R) (dp : List R) {j : ℕ}
    (hj : j + 1 < dp.length) :
    (symDPStep y dp).getD (j + 1) 0 = dp.getD (j + 1) 0 + y * dp.getD j 0 := by
  cases dp with
  | nil => simp at hj
  | cons d0 rest =>
      simp only [symDPStep, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      have hjr : j < rest.length := by simp at hj; omega
      have hjd : j < (d0 :: rest).length := by simp; omega
      rw [List.getElem?_zipWith]
      rw [List.getElem?_eq_getElem hjr, List.getElem?_eq_getElem hjd]
      simp

/-- Elementary symmetric polynomial of a list `ys` (used as the inductive bridge for `symDP`). -/
def listElemSym {R : Type*} [CommSemiring R] : List R → ℕ → R
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | y :: ys, j + 1 => listElemSym ys (j + 1) + y * listElemSym ys j

lemma symDP_getD_eq_listElemSym_reverse {R : Type*} [CommSemiring R] (t : ℕ) (ys : List R) :
    ∀ j ≤ t, (symDP t ys).getD j 0 = listElemSym ys.reverse j := by
  unfold symDP
  suffices h : ∀ (l : List R) (acc : List R), acc.length = t + 1 →
      (∀ j ≤ t, acc.getD j 0 = listElemSym l j) →
      ∀ (ys : List R) (j : ℕ), j ≤ t →
        (ys.foldl (fun dp y => symDPStep y dp) acc).getD j 0 = listElemSym (ys.reverse ++ l) j by
    intro j hj
    have h0 : (1 :: List.replicate t (0 : R)).length = t + 1 := by simp
    have hinit : ∀ k ≤ t, (1 :: List.replicate t (0 : R)).getD k 0 = listElemSym [] k := by
      intro k hk
      cases k with
      | zero => rfl
      | succ m =>
          simp only [listElemSym, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
          rw [List.getElem?_replicate]
          split_ifs <;> rfl
    simpa using h [] (1 :: List.replicate t 0) h0 hinit ys j hj
  intro l acc hlen hacc ys
  induction ys generalizing l acc with
  | nil => intro j hj; simpa using hacc j hj
  | cons y rest ih =>
      intro j hj
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      apply ih (y :: l) (symDPStep y acc) (by rw [symDPStep_length, hlen])
      · intro k hk
        cases k with
        | zero =>
            rw [symDPStep_getD_zero y acc (by omega), hacc 0 (Nat.zero_le t)]
            cases l <;> rfl
        | succ m =>
            rw [symDPStep_getD_succ y acc (by omega), hacc (m + 1) hk, hacc m (by omega)]
            rfl
      · exact hj

lemma listElemSym_ofFn_eq_powersetCard {R : Type*} [CommSemiring R] :
    ∀ (r : ℕ) (y : Fin r → R) (j : ℕ),
      listElemSym (List.ofFn y) j =
        ∑ I ∈ (Finset.univ : Finset (Fin r)).powersetCard j, ∏ i ∈ I, y i := by
  intro r
  induction r with
  | zero =>
      intro y j
      cases j with
      | zero => simp [listElemSym]
      | succ m =>
          have hcard : ((Finset.univ : Finset (Fin 0)).powersetCard (m + 1)) = ∅ := by
            rw [Finset.powersetCard_eq_empty]
            simp
          rw [hcard]; simp [listElemSym]
  | succ m ih =>
      intro y j
      rw [List.ofFn_succ]
      cases j with
      | zero =>
          simp [listElemSym]
      | succ k =>
          simp only [listElemSym]
          rw [ih (fun i : Fin m => y i.succ) (k + 1), ih (fun i : Fin m => y i.succ) k]
          -- Split powersetCard (k+1) on Fin (m+1) into sets not containing 0 vs containing 0!
          have hsplit : (Finset.univ : Finset (Fin (m + 1))).powersetCard (k + 1) =
              ((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).image (Finset.map ⟨Fin.succ, Fin.succ_injective m⟩) ∪
              ((Finset.univ : Finset (Fin m)).powersetCard k).image (fun I => insert 0 (I.map ⟨Fin.succ, Fin.succ_injective m⟩)) := by
            ext A
            simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_union,
              Finset.mem_image]
            constructor
            · intro hA
              by_cases h0 : (0 : Fin (m + 1)) ∈ A
              · right
                let B : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.succ ∈ A)
                have hA_eq : insert 0 (B.map ⟨Fin.succ, Fin.succ_injective m⟩) = A := by
                  ext x
                  refine Fin.cases ?_ ?_ x
                  · simp [h0]
                  · intro i; simp [B]
                have hB_card : B.card = k := by
                  have h1 : (insert (0 : Fin (m + 1)) (B.map ⟨Fin.succ, Fin.succ_injective m⟩)).card = k + 1 := by
                    rw [hA_eq, hA]
                  have h0ni : (0 : Fin (m + 1)) ∉ B.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
                    simp
                  rw [Finset.card_insert_of_notMem h0ni, Finset.card_map] at h1
                  omega
                exact ⟨B, hB_card, hA_eq⟩
              · left
                let B : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.succ ∈ A)
                have hA_eq : B.map ⟨Fin.succ, Fin.succ_injective m⟩ = A := by
                  ext x
                  refine Fin.cases ?_ ?_ x
                  · simp [h0]
                  · intro i; simp [B]
                have hB_card : B.card = k + 1 := by
                  have := congrArg Finset.card hA_eq
                  rw [Finset.card_map] at this; omega
                exact ⟨B, hB_card, hA_eq⟩
            · rintro (⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
              · rw [Finset.card_map]; exact hB
              · have h0ni : (0 : Fin (m + 1)) ∉ B.map ⟨Fin.succ, Fin.succ_injective m⟩ := by simp
                rw [Finset.card_insert_of_notMem h0ni, Finset.card_map, hB]
          have hdisj : Disjoint
              (((Finset.univ : Finset (Fin m)).powersetCard (k + 1)).image (Finset.map ⟨Fin.succ, Fin.succ_injective m⟩))
              (((Finset.univ : Finset (Fin m)).powersetCard k).image (fun I => insert 0 (I.map ⟨Fin.succ, Fin.succ_injective m⟩))) := by
            rw [Finset.disjoint_left]
            intro A h1 h2
            rcases Finset.mem_image.mp h1 with ⟨B₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨B₂, _, heq⟩
            have h0in : (0 : Fin (m + 1)) ∈ B₁.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
              rw [← heq]; exact Finset.mem_insert_self _ _
            simp at h0in
          have hinj1 : Function.Injective (Finset.map ⟨Fin.succ, Fin.succ_injective m⟩) :=
            Finset.map_injective _
          have hinj2 : Function.Injective (fun I : Finset (Fin m) => insert 0 (I.map ⟨Fin.succ, Fin.succ_injective m⟩)) := by
            intro I₁ I₂ heq
            apply hinj1
            have h1 : (0 : Fin (m + 1)) ∉ I₁.map ⟨Fin.succ, Fin.succ_injective m⟩ := by simp
            have h2 : (0 : Fin (m + 1)) ∉ I₂.map ⟨Fin.succ, Fin.succ_injective m⟩ := by simp
            have := congrArg (fun S : Finset (Fin (m + 1)) => S.erase 0) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
          rw [hsplit, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => hinj1 h),
            Finset.sum_image (fun a _ b _ h => hinj2 h),
            Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun I _ => ?_
            rw [Finset.prod_map]; rfl
          · refine Finset.sum_congr rfl fun I _ => ?_
            have h0ni : (0 : Fin (m + 1)) ∉ I.map ⟨Fin.succ, Fin.succ_injective m⟩ := by simp
            rw [Finset.prod_insert h0ni, Finset.prod_map]; rfl

lemma listElemSym_reverse {R : Type*} [CommSemiring R] (ys : List R) (j : ℕ) :
    listElemSym ys.reverse j = listElemSym ys j := by
  have h1 := listElemSym_ofFn_eq_powersetCard ys.length (fun i => ys.get i) j
  have hof1 : List.ofFn (fun i : Fin ys.length => ys.get i) = ys := List.ofFn_get ys
  rw [hof1] at h1
  have h2 := listElemSym_ofFn_eq_powersetCard ys.reverse.length (fun i => ys.reverse.get i) j
  have hof2 : List.ofFn (fun i : Fin ys.reverse.length => ys.reverse.get i) = ys.reverse :=
    List.ofFn_get ys.reverse
  rw [hof2] at h2
  rw [h1, h2]
  -- Biject powersetCard j on Fin ys.reverse.length with Fin ys.length via Fin.rev!
  let e : Fin ys.reverse.length ≃ Fin ys.length :=
    (finCongr ys.length_reverse).trans Fin.revPerm
  let fe : Finset (Fin ys.reverse.length) ≃ Finset (Fin ys.length) := Equiv.finsetCongr e
  refine Finset.sum_bij (fun I _ => fe I) ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by simp [fe, Equiv.finsetCongr, hI.2]⟩
  · intro I₁ _ I₂ _ h; exact fe.injective h
  · intro J hJ
    refine ⟨fe.symm J, ?_, fe.apply_symm_apply J⟩
    rw [Finset.mem_powersetCard] at hJ ⊢
    exact ⟨Finset.subset_univ _, by simp [fe, Equiv.finsetCongr, hJ.2]⟩
  · intro I _
    change (∏ i ∈ I, ys.reverse.get i) = ∏ j ∈ I.map e.toEmbedding, ys.get j
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [e, Equiv.coe_toEmbedding, Equiv.trans_apply, List.get_eq_getElem,
      List.getElem_reverse, Fin.revPerm_apply, Fin.val_rev, finCongr_apply, Fin.val_cast]
    congr 1; omega

/-- **DP Exactness (`bskSymDP_eq_bskSym`):**
The dynamic-programming evaluator `bskSymDP` (whose symmetric-polynomial recurrence runs in
`O(r · t)` ring operations on the precomputed block powers) equals the exact symmetric polynomial `bskSym`. -/
theorem bskSymDP_eq_bskSym {R : Type*} [CommSemiring R] (r t : ℕ) (x : Fin r → R) :
    bskSymDP r t x = bskSym r t x := by
  unfold bskSymDP bskSym
  rw [symDP_getD_eq_listElemSym_reverse t _ t le_rfl, listElemSym_reverse,
    listElemSym_ofFn_eq_powersetCard]

/-- **Char-2 Cube-Sum Expansion Lemma (`cube_sum_prod_linear_char2`):**
Summing a product of affine forms `∏ j : β, (c j + ∑ a : α, if ε a then g j a else 0)`
over all `ε : α → Bool` in characteristic 2 kills every expansion map `σ : β → Option α`
that misses at least one coordinate `a : α`! -/
theorem cube_sum_prod_linear_char2 {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c : β → K) (g : β → α → K) :
    (∑ ε : α → Bool, ∏ j : β, (c j + ∑ a : α, if ε a then g j a else 0)) =
      ∑ σ ∈ (Finset.univ : Finset (β → Option α)).filter (fun σ => ∀ a : α, ∃ j : β, σ j = some a),
        ∏ j : β, Option.casesOn (σ j) (c j) (fun a => g j a) := by
  classical
  -- Step 1: Rewrite each factor as a sum over Option α, expand via Fintype.prod_sum, swap sums
  have hfac : ∀ (ε : α → Bool) (j : β),
      c j + ∑ a : α, (if ε a then g j a else 0) =
        ∑ o : Option α, Option.casesOn o (c j) (fun a => if ε a then g j a else 0) := by
    intro ε j
    rw [Fintype.sum_option]
  simp_rw [hfac, Fintype.prod_sum]
  rw [Finset.sum_comm]
  -- Step 2: Show inner sum over ε equals 0 if σ misses some a, and ∏ j (Option.casesOn ...) if σ covers α
  let surjSet : Finset (β → Option α) :=
    Finset.univ.filter (fun σ => ∀ a : α, ∃ j : β, σ j = some a)
  rw [← Finset.sum_subset (s₁ := surjSet) (Finset.filter_subset _ _)]
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    have hcov : ∀ a : α, ∃ j : β, σ j = some a := (Finset.mem_filter.mp hσ).2
    rw [Finset.sum_eq_single (fun _ : α => true)]
    · refine Finset.prod_congr rfl fun j _ => ?_
      cases σ j <;> simp
    · intro ε _ hne
      have hex : ∃ a : α, ε a = false := by
        by_contra hall; push Not at hall
        apply hne; funext a
        cases h : ε a with
        | true => rfl
        | false => exact absurd h (hall a)
      obtain ⟨a, ha⟩ := hex
      obtain ⟨j, hj⟩ := hcov a
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, ha])
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro σ _ hnot
    have hmiss : ∃ a : α, ∀ j : β, σ j ≠ some a := by
      simp only [surjSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      push Not at hnot; exact hnot
    obtain ⟨a₀, ha₀⟩ := hmiss
    let F : (α → Bool) → K :=
      fun ε => ∏ j : β, Option.casesOn (σ j) (c j) (fun a => if ε a then g j a else 0)
    change ∑ ε : α → Bool, F ε = 0
    have hflip : ∀ ε : α → Bool, F (Function.update ε a₀ true) = F (Function.update ε a₀ false) := by
      intro ε
      refine Finset.prod_congr rfl fun j _ => ?_
      cases h : σ j with
      | none => rfl
      | some a =>
          have hne : a ≠ a₀ := fun heq => ha₀ j (heq ▸ h)
          simp [Function.update_of_ne hne]
    let S0 : Finset (α → Bool) := Finset.univ.filter (fun ε => ε a₀ = false)
    let S1 : Finset (α → Bool) := Finset.univ.filter (fun ε => ε a₀ = true)
    have hunion : (Finset.univ : Finset (α → Bool)) = S0 ∪ S1 := by
      ext ε; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S0, S1]
      cases ε a₀ <;> simp
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro ε h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      rw [e0] at e1; exact Bool.noConfusion e1
    have hsum_eq : ∑ ε ∈ S1, F ε = ∑ ε ∈ S0, F ε := by
      refine Finset.sum_bij (fun ε _ => Function.update ε a₀ false) ?_ ?_ ?_ ?_
      · intro ε _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      · intro ε₁ h1 ε₂ h2 heq
        funext a
        by_cases ha : a = a₀
        · subst ha
          rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        · have := congrFun heq a
          simpa [Function.update_of_ne ha] using this
      · intro ε h0
        refine ⟨Function.update ε a₀ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        funext a
        by_cases ha : a = a₀
        · subst ha; simp [(Finset.mem_filter.mp h0).2]
        · simp [Function.update_of_ne ha]
      · intro ε h1
        have htr : Function.update ε a₀ true = ε := by
          funext a
          by_cases ha : a = a₀
          · subst ha; simp [(Finset.mem_filter.mp h1).2]
          · simp [Function.update_of_ne ha]
        calc F ε = F (Function.update ε a₀ true) := by rw [htr]
          _ = F (Function.update ε a₀ false) := hflip ε
    rw [hunion, Finset.sum_union hdisj, hsum_eq, add_self_eq_zero_K]

/-- **Lemma 4 (Exact `W`-Fold Discrete Derivative of `bskSym` = Product of Moore Determinants!):**
On any lower-triangular affine parametrization `x_m(y) = γ m + (if m ∈ S then y m else 0) + ∑_{j ∈ S, j < m} L m j (y j)`,
the `W`-fold discrete derivative of `bskSym r t x` along directions `v k` (`k ∈ S`) kills EVERY
subset `I ≠ S` (by Monotone Tail-Dominance) and EVERY cross-term `L m j` (`j < m`), yielding
EXACTLY `∏ k : S, mooreDet (v k)`! -/
theorem wfold_deriv_bskSym {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {r t : ℕ} (S : Finset (Fin r)) (hS : S.card = t)
    (γ : Fin r → K) (L : Fin r → Fin r → (K →ₗ[ZMod 2] K))
    (hL_diag : ∀ m : Fin r, L m m = LinearMap.id)
    (v : (k : S) → Fin (bskWeight r k.1) → K) :
    let Idx := Σ k : S, Fin (bskWeight r k.1)
    let xOf : (Idx → Bool) → Fin r → K := fun ε m =>
      γ m + ∑ k ∈ S.attach.filter (fun k => k.1 ≤ m),
        L m k.1 (∑ u : Fin (bskWeight r k.1), if ε ⟨k, u⟩ then v k u else 0)
    (∑ ε : Idx → Bool, bskSym r t (xOf ε)) = ∏ k : S, mooreDet (v k) := by
  classical
  intro Idx xOf
  unfold bskSym
  rw [Finset.sum_comm]
  -- Evaluate the inner cube sum for each I ∈ powersetCard t, showing I ≠ S gives 0!
  rw [Finset.sum_eq_single S]
  · -- Main case I = S!
    let βS := Σ k : S, Fin (bskWeight r k.1)
    have hprod_eq : ∀ ε : Idx → Bool,
        (∏ k ∈ S, bskPow (xOf ε k) (bskWeight r k)) =
          ∏ j : βS, (γ j.1.1 ^ (2 ^ j.2.val) +
            ∑ a : Idx, if ε a then
              (if a.1.1 ≤ j.1.1 then (L j.1.1 a.1.1 (v a.1 a.2)) ^ (2 ^ j.2.val) else 0) else 0) := by
      intro ε
      rw [← Finset.prod_coe_sort S (fun k => bskPow (xOf ε k) (bskWeight r k))]
      unfold bskPow
      rw [← Fintype.prod_sigma (f := fun j : βS => (xOf ε j.1.1) ^ (2 ^ j.2.val))]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [xOf]
      rw [add_pow_two_pow_K, sum_pow_two_pow_K]
      congr 1
      -- Expand ∑ k ∈ S.attach.filter (· ≤ m), (L m k (∑ u, if ε then v else 0))^(2^b)
      -- into ∑ a : Idx, if ε a then (if a.1.1 ≤ m then (L m a.1.1 (v a.1 a.2))^(2^b) else 0) else 0!
      rw [Fintype.sum_sigma]
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset S)) (p := fun k : S => k.1 ≤ j.1.1)]
      have hzero_tail : ∑ k ∈ Finset.univ.filter (fun k : S => ¬ k.1 ≤ j.1.1),
          ∑ u : Fin (bskWeight r k.1),
            (if ε ⟨k, u⟩ then (if k.1 ≤ j.1.1 then (L j.1.1 k.1 (v k u)) ^ (2 ^ j.2.val) else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun u _ => ?_
        have hnot := (Finset.mem_filter.mp hk).2
        simp [hnot]
      rw [hzero_tail, add_zero]
      have hfilt_eq : S.attach.filter (fun k => k.1 ≤ j.1.1) =
          (Finset.univ : Finset S).filter (fun k => k.1 ≤ j.1.1) := by
        ext k; simp
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k.1 ≤ j.1.1 := (Finset.mem_filter.mp hk).2
      rw [map_sum, sum_pow_two_pow_K]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases ε ⟨k, u⟩ <;> simp [hle, zero_pow (pow_ne_zero j.2.val (by norm_num : (2 : ℕ) ≠ 0))]
    simp_rw [hprod_eq]
    let cS : βS → K := fun j => γ j.1.1 ^ (2 ^ j.2.val)
    let gS : βS → Idx → K := fun j a =>
      if a.1.1 ≤ j.1.1 then (L j.1.1 a.1.1 (v a.1 a.2)) ^ (2 ^ j.2.val) else 0
    rw [cube_sum_prod_linear_char2 cS gS]
    -- Every surviving σ : βS → Option Idx covering Idx (same cardinality!) must be `some ∘ e`
    -- for an equivalence e : βS ≃ Idx, AND if its product is nonzero then ∀ j, (e j).1 ≤ j.1,
    -- which by cardinality forces ∀ j, (e j).1 = j.1 (block-diagonal permutations)!
    let permSet : Finset (βS → Option Idx) :=
      Finset.univ.filter (fun σ =>
        (∀ a : Idx, ∃ j : βS, σ j = some a) ∧
        (∀ j : βS, ∃ u : Fin (bskWeight r j.1.1), σ j = some ⟨j.1, u⟩))
    have hsub : permSet ⊆
        Finset.univ.filter (fun σ : βS → Option Idx => ∀ a : Idx, ∃ j : βS, σ j = some a) := by
      intro σ hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ σ, (Finset.mem_filter.mp hσ).2.1⟩
    rw [← Finset.sum_subset hsub]
    · -- Reindex permSet by `(k : S) → Equiv.Perm (Fin (bskWeight r k.1))`!
      let mkSigma : ((k : S) → Equiv.Perm (Fin (bskWeight r k.1))) → (βS → Option Idx) :=
        fun τ j => some ⟨j.1, τ j.1 j.2⟩
      have hbij : ∑ τ : (k : S) → Equiv.Perm (Fin (bskWeight r k.1)),
            ∏ k : S, ∏ b : Fin (bskWeight r k.1), (v k (τ k b)) ^ (2 ^ b.val) =
          ∑ σ ∈ permSet, ∏ j : βS, Option.casesOn (σ j) (cS j) (gS j) := by
        refine Finset.sum_bij (fun τ _ => mkSigma τ) ?_ ?_ ?_ ?_
        · intro τ _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro a
            refine ⟨⟨a.1, (τ a.1).symm a.2⟩, ?_⟩
            simp [mkSigma]
          · intro j
            exact ⟨τ j.1 j.2, rfl⟩
        · intro τ₁ _ τ₂ _ heq
          funext k
          apply Equiv.ext
          intro b
          have h1 := congrFun heq ⟨k, b⟩
          dsimp only [mkSigma] at h1
          exact eq_of_heq (Sigma.ext_iff.mp (Option.some.inj h1)).2
        · intro σ hσ
          have hblk := (Finset.mem_filter.mp hσ).2.2
          have hcov := (Finset.mem_filter.mp hσ).2.1
          let τ : (k : S) → Equiv.Perm (Fin (bskWeight r k.1)) := fun k =>
            let f : Fin (bskWeight r k.1) → Fin (bskWeight r k.1) := fun b => (hblk ⟨k, b⟩).choose
            have hf_spec : ∀ b, σ ⟨k, b⟩ = some ⟨k, f b⟩ := fun b => (hblk ⟨k, b⟩).choose_spec
            have hf_surj : Function.Surjective f := by
              intro u
              obtain ⟨j, hj⟩ := hcov ⟨k, u⟩
              obtain ⟨u', hj'⟩ := hblk j
              rw [hj'] at hj
              have hjk : j.1 = k := congrArg Sigma.fst (Option.some.inj hj)
              subst hjk
              refine ⟨j.2, ?_⟩
              have h1 := hf_spec j.2
              have h2 : σ ⟨j.1, j.2⟩ = some ⟨j.1, u⟩ := by simpa using hj'.trans hj
              rw [h2] at h1
              exact eq_of_heq (Sigma.ext_iff.mp (Option.some.inj h1)).2.symm
            Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
          refine ⟨τ, Finset.mem_univ _, ?_⟩
          funext j
          dsimp only [mkSigma, τ, Equiv.ofBijective_apply]
          exact (hblk j).choose_spec.symm
        · intro τ _
          rw [Fintype.prod_sigma]
          refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun b _ => ?_
          dsimp only [mkSigma, gS]
          simp [hL_diag]
      rw [← hbij]
      rw [← Fintype.prod_sum (f := fun (k : S) (τ : Equiv.Perm (Fin (bskWeight r k.1))) =>
        ∏ b : Fin (bskWeight r k.1), (v k (τ b)) ^ (2 ^ b.val))]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mooreDet_eq_sum_perm]
    · -- Show any σ covering Idx that is NOT block-diagonal has product 0!
      intro σ hcov_mem hnot_perm
      have hcov : ∀ a : Idx, ∃ j : βS, σ j = some a := (Finset.mem_filter.mp hcov_mem).2
      -- Since |βS| = |Idx|, σ covering Idx means σ = some ∘ e for a bijection e : βS ≃ Idx!
      have hne_none : ∀ j : βS, (σ j).isSome := by
        -- Count preimages: picking one preimage for each a : Idx gives an injection Idx → βS,
        -- hence a bijection (same Fintype.card!), so EVERY j : βS is in its range!
        let inv : Idx → βS := fun a => (hcov a).choose
        have hinv_spec : ∀ a, σ (inv a) = some a := fun a => (hcov a).choose_spec
        have hinv_inj : Function.Injective inv := by
          intro a₁ a₂ h
          have := congrArg σ h
          rw [hinv_spec, hinv_spec] at this
          exact Option.some.inj this
        have hinv_surj : Function.Surjective inv :=
          (Finite.injective_iff_surjective (f := inv)).mp hinv_inj
        intro j
        obtain ⟨a, rfl⟩ := hinv_surj j
        rw [hinv_spec]; rfl
      -- Suppose for contradiction that ∀ j, (val (σ j)).1.1 ≤ j.1.1; then equality holds for all j!
      by_cases htri : ∀ j : βS, ∀ a : Idx, σ j = some a → a.1.1 ≤ j.1.1
      · -- Prove ∀ j, ∀ a, σ j = some a → a.1 = j.1 (contradicting hnot_perm)!
        exfalso
        apply hnot_perm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcov, fun j => ?_⟩
        -- Extract bijection e : βS ≃ Idx with σ j = some (e j)
        let inv : Idx → βS := fun a => (hcov a).choose
        have hinv_spec : ∀ a, σ (inv a) = some a := fun a => (hcov a).choose_spec
        have hinv_inj : Function.Injective inv := fun a₁ a₂ h => by
          have := congrArg σ h; rw [hinv_spec, hinv_spec] at this; exact Option.some.inj this
        let e : βS ≃ Idx := (Equiv.ofBijective inv ⟨hinv_inj, (Finite.injective_iff_surjective.mp hinv_inj)⟩).symm
        have he_spec : ∀ j : βS, σ j = some (e j) := by
          intro j
          have h1 := hinv_spec (e j)
          have h2 : inv (e j) = j := (Equiv.ofBijective inv _).apply_symm_apply j
          rwa [h2] at h1
        -- Compare ∑ j : βS, (e j).1.1.val = ∑ a : Idx, a.1.1.val = ∑ j : βS, j.1.1.val!
        have hsum_val : ∑ j : βS, (e j).1.1.val = ∑ j : βS, j.1.1.val :=
          Equiv.sum_comp e (fun a : Idx => a.1.1.val)
        have hle_val : ∀ j : βS, (e j).1.1.val ≤ j.1.1.val := fun j =>
          htri j (e j) (he_spec j)
        have heq_val : (e j).1.1.val = j.1.1.val :=
          (Finset.sum_eq_sum_iff_of_le (fun i _ => hle_val i)).mp hsum_val j (Finset.mem_univ j)
        have heq_k : (e j).1 = j.1 := Subtype.ext (Fin.ext heq_val)
        refine ⟨cast (by rw [heq_k]) (e j).2, ?_⟩
        rw [he_spec j]
        congr 1
        exact Sigma.ext heq_k (by simp)
      · -- Some j has σ j = some a with ¬(a.1.1 ≤ j.1.1), so gS j a = 0!
        push Not at htri
        obtain ⟨j, a, hja, hnotle⟩ := htri
        have hnl : ¬(a.1.1 ≤ j.1.1) := not_le_of_gt hnotle
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [hja]; dsimp only [gS]; exact ite_eq_right_iff.mpr (fun h => absurd h hnl)
  · -- Off-diagonal case I ≠ S: show cube sum = 0 by Monotone Tail-Dominance!
    intro I hI_mem hI_ne
    have hI_card : I.card = t := (Finset.mem_powersetCard.mp hI_mem).2
    let βI := Σ m : I, Fin (bskWeight r m.1)
    have hprod_eq : ∀ ε : Idx → Bool,
        (∏ m ∈ I, bskPow (xOf ε m) (bskWeight r m)) =
          ∏ j : βI, (γ j.1.1 ^ (2 ^ j.2.val) +
            ∑ a : Idx, if ε a then
              (if a.1.1 ≤ j.1.1 then (L j.1.1 a.1.1 (v a.1 a.2)) ^ (2 ^ j.2.val) else 0) else 0) := by
      intro ε
      rw [← Finset.prod_coe_sort I (fun m => bskPow (xOf ε m) (bskWeight r m))]
      unfold bskPow
      rw [← Fintype.prod_sigma (f := fun j : βI => (xOf ε j.1.1) ^ (2 ^ j.2.val))]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [xOf]
      rw [add_pow_two_pow_K, sum_pow_two_pow_K]
      congr 1
      rw [Fintype.sum_sigma]
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset S)) (p := fun k : S => k.1 ≤ j.1.1)]
      have hzero_tail : ∑ k ∈ Finset.univ.filter (fun k : S => ¬ k.1 ≤ j.1.1),
          ∑ u : Fin (bskWeight r k.1),
            (if ε ⟨k, u⟩ then (if k.1 ≤ j.1.1 then (L j.1.1 k.1 (v k u)) ^ (2 ^ j.2.val) else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun u _ => ?_
        have hnot := (Finset.mem_filter.mp hk).2
        simp [hnot]
      rw [hzero_tail, add_zero]
      have hfilt_eq : S.attach.filter (fun k => k.1 ≤ j.1.1) =
          (Finset.univ : Finset S).filter (fun k => k.1 ≤ j.1.1) := by ext k; simp
      rw [hfilt_eq]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k.1 ≤ j.1.1 := (Finset.mem_filter.mp hk).2
      rw [map_sum, sum_pow_two_pow_K]
      refine Finset.sum_congr rfl fun u _ => ?_
      cases ε ⟨k, u⟩ <;> simp [hle, zero_pow (pow_ne_zero j.2.val (by norm_num : (2 : ℕ) ≠ 0))]
    simp_rw [hprod_eq]
    let cI : βI → K := fun j => γ j.1.1 ^ (2 ^ j.2.val)
    let gI : βI → Idx → K := fun j a =>
      if a.1.1 ≤ j.1.1 then (L j.1.1 a.1.1 (v a.1 a.2)) ^ (2 ^ j.2.val) else 0
    rw [cube_sum_prod_linear_char2 cI gI]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hcov : ∀ a : Idx, ∃ j : βI, σ j = some a := (Finset.mem_filter.mp hσ).2
    -- If every j with σ j = some a had a.1.1 ≤ j.1.1, then tail-weight dominance would force I = S!
    by_cases htri : ∀ j : βI, ∀ a : Idx, σ j = some a → a.1.1 ≤ j.1.1
    · exfalso
      apply hI_ne
      apply monotone_tail_dominance I S hI_card hS
      intro s hs
      let A_s : Finset Idx := Finset.univ.filter (fun a : Idx => s ≤ a.1.1)
      let B_s : Finset βI := Finset.univ.filter (fun j : βI => s ≤ j.1.1)
      let inv : Idx → βI := fun a => (hcov a).choose
      have hinv_spec : ∀ a, σ (inv a) = some a := fun a => (hcov a).choose_spec
      have hinv_inj : Set.InjOn inv (A_s : Set Idx) := fun a₁ _ a₂ _ h => by
        have := congrArg σ h; rw [hinv_spec, hinv_spec] at this; exact Option.some.inj this
      have hinv_maps : ∀ a ∈ A_s, inv a ∈ B_s := by
        intro a ha
        have hsa : s ≤ a.1.1 := (Finset.mem_filter.mp ha).2
        have haj : a.1.1 ≤ (inv a).1.1 := htri (inv a) a (hinv_spec a)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hsa haj⟩
      have hcard_le : A_s.card ≤ B_s.card :=
        Finset.card_le_card_of_injOn inv (fun a ha => hinv_maps a ha) hinv_inj
      have hAs_card : A_s.card = ∑ i ∈ S.filter (fun i => s ≤ i), bskWeight r i := by
        have h1 : A_s = (Finset.univ.filter (fun k : S => s ≤ k.1)).sigma
            (fun k : S => (Finset.univ : Finset (Fin (bskWeight r k.1)))) := by
          ext ⟨k, u⟩
          dsimp only [A_s]
          rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter]
          simp
        rw [h1, Finset.card_sigma]
        simp only [Finset.card_univ, Fintype.card_fin]
        rw [← Finset.sum_attach (S.filter (fun i => s ≤ i))]
        refine Finset.sum_bij (fun k hk => ⟨k.1, Finset.mem_filter.mpr ⟨k.2, (Finset.mem_filter.mp hk).2⟩⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_attach _ _
        · intro k₁ _ k₂ _ h; exact Subtype.ext (congrArg (fun x : {i // i ∈ S.filter (fun i => s ≤ i)} => x.val) h)
        · intro x _
          exact ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩, rfl⟩
        · intro _ _; rfl
      have hBs_card : B_s.card = ∑ m ∈ I.filter (fun m => s ≤ m), bskWeight r m := by
        have h1 : B_s = (Finset.univ.filter (fun m : I => s ≤ m.1)).sigma
            (fun m : I => (Finset.univ : Finset (Fin (bskWeight r m.1)))) := by
          ext ⟨m, b⟩
          dsimp only [B_s]
          rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter]
          simp
        rw [h1, Finset.card_sigma]
        simp only [Finset.card_univ, Fintype.card_fin]
        rw [← Finset.sum_attach (I.filter (fun m => s ≤ m))]
        refine Finset.sum_bij (fun m hm => ⟨m.1, Finset.mem_filter.mpr ⟨m.2, (Finset.mem_filter.mp hm).2⟩⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_attach _ _
        · intro m₁ _ m₂ _ h; exact Subtype.ext (congrArg (fun x : {i // i ∈ I.filter (fun i => s ≤ i)} => x.val) h)
        · intro x _
          exact ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩, rfl⟩
        · intro _ _; rfl
      omega
    · push Not at htri
      obtain ⟨j, a, hja, hnotle⟩ := htri
      have hnl : ¬(a.1.1 ≤ j.1.1) := not_le_of_gt hnotle
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hja]; dsimp only [gI]; exact ite_eq_right_iff.mpr (fun h => absurd h hnl)
  · intro hnot
    exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩) hnot

end MonotoneAndDerivative

end B2FourNFloor
