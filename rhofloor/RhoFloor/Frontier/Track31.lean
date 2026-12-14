module

public import RhoFloor.Frontier.Track20
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Track 31 (`Upgrade C12` + Track 20 Combinatorial Fences):
# `𝔽₄`-Sound `Res(⊕)` Seam Conservation + Exact `Q_3` / `Q_5` / Odd-`b` Sheet Covers +
# Complete Exact Rectangular `minAvoidCodim(3, 4, K) = 4` Over Every Field `K`

100% lightweight, zero-shard Lean 4 formalization importing ONLY `RhoFloor.Frontier.Track20`
and `Mathlib.*` (complete kernel-verified proofs, standard Lean foundations only).

## Contents
- **Section 1 — Self-Contained `𝔽₄` & Universal `K`-Sound `Res(⊕)` Seam Conservation:**
  - Concrete 4-element field `F4` (`Field F4`, `Fintype.card F4 = 4`, `Algebra (ZMod 2) F4`).
  - Complete `Res(⊕)` / `Sem-Lin` derivation calculus (`LinLit`, `evalLin`, `isFalsified`,
    `sheet`, `variety`, `KSoundEncoding`, `GhostRefStep`, `IsBinaryGhostStep`,
    `IsFirstCaptureSeamStep`, `GhostRefutation`) and `seam_conservation_cover` (compatible
    with Track 5 without importing Track 5 or any Era-1 shard).
  - Refutation Boolean-cover bridge (`refutation_inputClauses_cover_bool`) and affine-subspace /
    codimension invariance bridge (`sheet_eq_affine_and_codim_invariance`).
- **Section 2 — `[FRONT A / UPGRADE C12]` Wiring Track 20 & Track 31 Engines into `𝔽₄`-Sound `Res(⊕)`:**
  - Exact `b = 3` hyperbolic `𝔽₄` cover `= 20` (`f4_hyperbolic_b3_exact_cover_20`; matching
    Eisfeld–Storme–Sziklai 2001), first-capture fiber-confined seam lower bound `≥ 20`
    (`res_xor_f4_q3_seam_cover_ge_20`), explicit kernel-verified non-vacuity witnesses for all
    first-capture seam theorems (`exists_satisfiable_confined_tblock_seam_refutation`,
    `exists_satisfiable_confined_q3_seam_refutation`), plus the rim-guarding unconfined 3-line
    refutation wall (`res_xor_f4_q3_unconfined_wall`).
  - Unconditional rectangular `X * Yᵀ` `𝔽₄`-sound `Res(⊕)` width (`≥ b - m + 2`, `≥ b` at `m = 2`,
    for clauses with nonempty falsifier sheet), Boolean-cube input-line-index count (`≥ 2^{b - m + 2}`),
    and `𝔽₄`-domain clause-cover lower bounds (`≥ 4^{b - m + 2}`, `≥ 4^b` at `m = 2` alongside exact
    individual avoiding codimension `minAvoidCodim(2, b, F4) = b`).
  - Direct-sum / tensorized `t`-block `∏_{i=1}^t Q_b⁻¹(0)`: coupled-sheet decoupling
    (`affine_sheet_in_prod_decouples`), exponential lower bounds `≥ (q² + q) · (q² + 1)^{t - 1}`
    (`≥ 20 · 17^{t - 1}` over `𝔽₄` wired into first-capture `Res(⊕)` seam conservation), AND the
    explicit `33 < 36 = 6²` linear product-box cover of `Q_3⁻¹(0) × Q_3⁻¹(0)` over `𝔽₂` refuting
    naive direct-sum multiplicativity (`hyperbolic_b3_prod_submultiplicative_wall_f2`).
- **Section 3 — `[FRONT B1]` Closing Track 20's Odd-`b` Hyperbolic Zero-Fiber Fence:**
  - Universal totally-singular intersection parity law over every field `K`.
  - Universal orthogonality multiplicity ceiling `m(p) ≤ N - q^{2k}` (and `𝔽₂` all-affine `c(v) ≤ N - 2^{2k}`).
  - Universal `𝔽_q` (`q ≥ 3`) odd-`b` super-constant lower bound `q^{2k} + Ω(q^k)` (`Q_5` over `𝔽₃`: `≥ 88`,
    over `𝔽₄`: `≥ 267`, feeding `267 · 257^{t - 1}` into `Res(⊕)`!).
  - **Exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`** (`ip_f2_b5_linear_cover_exact_20`),
    **unconditional all-affine `cover(Q_5⁻¹(0), 𝔽₂) ≥ 19`** (`[19, 20]`),
    **unconditional full-cube `full_cube_cover(Q_5, 𝔽₂) ≥ 50`** (`[50, 51]`), and
    **universal `𝔽₂` odd-`b` all-affine upgrade `≥ 2^{2k} + 3`** for all `k ≥ 2`.
- **Section 4 — `[FRONT B2]` Complete Exact Classification `minAvoidCodim(3, 4, K) = 4` Over Every Field `K`:**
  - Determinant-free `GL_3(K)` codim-1 & transvection surjectivity `matDot A P + matDot B P⁻¹ = c` (`gl3_hits_codim1`, `trace_inv_add_trace_surjective_gl3`, `matmul_33_codim1_surjective`).
  - Pointwise rank-1 rigidity (`rank_one_rigidity_general`), avoiding-direction pencil lemma (`exists_two_avoiding_n_of_dim2`), and uniform `K^4 × K^4` codim-3 Schur extension (`codim3_k4_hits_nonzero`, `schur_extend_34`).
  - Unconditional `codim ≤ 3` surjectivity (`matmul_34_surjective_of_codim_le_3`),
    exact **`minAvoidCodim(3, 4, K) = 4`** (`matmul_34_exact_min_avoid_codim`),
    and upgraded `≥ q⁴` (`≥ 256` over `𝔽₄`, width `≥ 4` for nonempty-sheet clauses, `≥ 16` inputs) sheet-cover & `Res(⊕)` lower bounds!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track31

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track20

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1 — Self-Contained `𝔽₄` & Universal `K`-Sound `Res(⊕)` Seam Conservation -/

section Section1F4AndSeamConservation

/-- Concrete 4-element field `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)`. -/
inductive F4 : Type
  | zero
  | one
  | omega
  | omega1
  deriving DecidableEq, Repr

namespace F4

def add : F4 → F4 → F4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, omega => omega1
  | one, omega1 => omega
  | omega, one => omega1
  | omega, omega => zero
  | omega, omega1 => one
  | omega1, one => omega
  | omega1, omega => one
  | omega1, omega1 => zero

def mul : F4 → F4 → F4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | omega, omega => omega1
  | omega, omega1 => one
  | omega1, omega => one
  | omega1, omega1 => omega

def inv : F4 → F4
  | zero => zero
  | one => one
  | omega => omega1
  | omega1 => omega

instance : Zero F4 := ⟨zero⟩
instance : One F4 := ⟨one⟩
instance : Add F4 := ⟨add⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Inv F4 := ⟨inv⟩
instance : Div F4 := ⟨fun a b => mul a (inv b)⟩
instance : Nontrivial F4 := ⟨⟨zero, one, by decide⟩⟩

instance : Fintype F4 where
  elems := {zero, one, omega, omega1}
  complete x := by cases x <;> simp

instance : Field F4 where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by cases a <;> cases b <;> rfl
  zsmul := zsmulRec
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨zero, one, by decide⟩
  mul_inv_cancel a ha := by cases a <;> first | exact absurd rfl ha | rfl
  inv_zero := rfl
  div_eq_mul_inv _ _ := rfl
  nnqsmul := _
  qsmul := _

def ofZMod2 : ZMod 2 →+* F4 where
  toFun c := if c = 0 then 0 else 1
  map_one' := by decide
  map_mul' a b := by fin_cases a <;> fin_cases b <;> decide
  map_zero' := by decide
  map_add' a b := by fin_cases a <;> fin_cases b <;> decide

instance : Algebra (ZMod 2) F4 := ofZMod2.toAlgebra

theorem card_eq_four : Fintype.card F4 = 4 := rfl

theorem omega_sq_add_omega_add_one : F4.omega ^ 2 + F4.omega + 1 = 0 := by
  change mul (mul omega omega) one + omega + one = zero; decide

theorem omega_ne_zero : F4.omega ≠ 0 := by decide
theorem omega_ne_one : F4.omega ≠ 1 := by decide

theorem omega1_sq_add_omega1_add_one : F4.omega1 ^ 2 + F4.omega1 + 1 = 0 := by
  change mul (mul omega1 omega1) one + omega1 + one = zero; decide

end F4

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma char2_add_self {K : Type*} [Ring K] [Algebra (ZMod 2) K] (x : K) : x + x = 0 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have h11 : (1 : K) + 1 = 0 := by rw [← map_one (algebraMap (ZMod 2) K), ← map_add, h2, map_zero]
  calc x + x = 1 * x + 1 * x := by rw [one_mul]
    _ = (1 + 1) * x := (add_mul 1 1 x).symm
    _ = 0 * x := by rw [h11]
    _ = 0 := zero_mul x

private lemma algebraMap_zmod2_pair_eq_bool {K : Type*} [Ring K] [Algebra (ZMod 2) K]
    (b : ZMod 2) (v : K) :
    (v = algebraMap (ZMod 2) K b ∨ v = algebraMap (ZMod 2) K (b + 1)) ↔ (v = 0 ∨ v = 1) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_one, map_zero, or_comm]

private lemma exists_dual_eq_one_of_ne_zero {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {q : E} (hq : q ≠ 0) :
    ∃ g : E →ₗ[F] F, g q = 1 := by
  classical
  let L : Submodule F E := Submodule.span F {q}; obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L; let proj : E →ₗ[F] L := L.projectionOnto M hLM
  let coord : L ≃ₗ[F] F := (LinearEquiv.toSpanNonzeroSingleton F E q hq).symm; refine ⟨coord.toLinearMap.comp proj, ?_⟩
  have hqL : q ∈ L := Submodule.subset_span (Set.mem_singleton q); have hproj : proj q = ⟨q, hqL⟩ := Submodule.projectionOnto_apply_left hLM ⟨q, hqL⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hproj]; change (LinearEquiv.toSpanNonzeroSingleton F E q hq).symm ⟨q, hqL⟩ = 1
  apply (LinearEquiv.toSpanNonzeroSingleton F E q hq).injective; rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext; change q = (1 : F) • q; rw [one_smul]

private lemma exists_linearMap_vanishing_on_eq_one {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (W : Submodule F V) {v : V} (hv : v ∉ W) :
    ∃ ψ : V →ₗ[F] F, (∀ w ∈ W, ψ w = 0) ∧ ψ v = 1 := by
  have hq : W.mkQ v ≠ 0 := by intro h; exact hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨g, hg⟩ := exists_dual_eq_one_of_ne_zero (F := F) hq; refine ⟨g.comp W.mkQ, ?_, hg⟩
  intro w hw
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]

private lemma exists_linearMap_extension {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) (g : W →ₗ[F] F) :
    ∃ ψ : V →ₗ[F] F, ∀ w : W, ψ w.1 = g w := by
  classical
  obtain ⟨M, hWM⟩ := Submodule.exists_isCompl W; let proj : V →ₗ[F] W := W.projectionOnto M hWM; refine ⟨g.comp proj, fun w => ?_⟩
  simp only [LinearMap.comp_apply]; have hproj : proj w.1 = w := Submodule.projectionOnto_apply_left hWM w; rw [hproj]

/-- A linear literal `(L, b)` over `𝔽₂` representing the parity equation `⟨L, x⟩ = b`. -/
structure LinLit (n : ℕ) where
  coeff : Fin n → ZMod 2
  rhs : ZMod 2

/-- Evaluate an `𝔽₂`-linear form `a` at a point `z : Fin n → K` over any field extension `K / 𝔽₂`. -/
def evalLin (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (a : Fin n → ZMod 2) (z : Fin n → K) : K :=
  ∑ i : Fin n, algebraMap (ZMod 2) K (a i) * z i

lemma evalLin_add (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (a₁ a₂ : Fin n → ZMod 2) (z : Fin n → K) :
    evalLin K (a₁ + a₂) z = evalLin K a₁ z + evalLin K a₂ z := by
  unfold evalLin; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.add_apply, map_add, add_mul]

lemma evalLin_zero (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (z : Fin n → K) : evalLin K 0 z = 0 := by
  simp [evalLin]

lemma evalLin_add_right (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (a : Fin n → ZMod 2) (z₁ z₂ : Fin n → K) :
    evalLin K a (z₁ + z₂) = evalLin K a z₁ + evalLin K a z₂ := by
  unfold evalLin; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, mul_add]

lemma evalLin_smul_right (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (a : Fin n → ZMod 2) (c : K) (z : Fin n → K) :
    evalLin K a (c • z) = c * evalLin K a z := by
  unfold evalLin; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring

/-- A literal `(L, b)` is falsified at `z ∈ K^n` iff `L(z) = b + 1` in `K`. -/
def isFalsified (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (l : LinLit n) (z : Fin n → K) : Prop :=
  evalLin K l.coeff z = algebraMap (ZMod 2) K (l.rhs + 1)

/-- The `K`-falsifier sheet `S_K(C)` of a linear clause `C : List (LinLit n)`. -/
def sheet (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (C : List (LinLit n)) : Set (Fin n → K) :=
  { z | ∀ l ∈ C, isFalsified K l z }

lemma sheet_nil (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ} :
    sheet K ([] : List (LinLit n)) = Set.univ := by
  ext z; simp [sheet]

lemma sheet_cons (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (l : LinLit n) (C : List (LinLit n)) :
    sheet K (l :: C) = { z | isFalsified K l z } ∩ sheet K C := by
  ext z; simp [sheet]

lemma sheet_append (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (C₁ C₂ : List (LinLit n)) :
    sheet K (C₁ ++ C₂) = sheet K C₁ ∩ sheet K C₂ := by
  ext z; simp [sheet, or_imp, forall_and]

/-- Predicate that a field element `v ∈ K` lies on the Boolean floor `{0, 1} ⊆ K`. -/
def isBooleanVal (K : Type*) [Field K] [Algebra (ZMod 2) K] (v : K) : Prop :=
  v = 0 ∨ v = 1

/-- The `K`-variety `V_K(F)` of a polynomial system `F ⊆ 𝔽₂[x₁, …, xₙ]`. -/
def variety (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) : Set (Fin n → K) :=
  { z | ∀ f ∈ F, MvPolynomial.aeval z f = 0 }

/-- A linear-CNF input clause set `Clauses` is a `K`-sound encoding of `F` iff no input sheet
intersects `V_K(F)`. -/
def KSoundEncoding (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n))) : Prop :=
  ∀ C ∈ Clauses, sheet K C ∩ variety K F = ∅

/-- Scalar extension of `𝔽₂`-sheet inclusion to ANY field extension `K / 𝔽₂`. -/
theorem sheet_mono_of_bool_sheet_mono (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    {D C : List (LinLit n)} (hsub : sheet (ZMod 2) D ⊆ sheet (ZMod 2) C) :
    sheet K D ⊆ sheet K C := by
  classical
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin D.length → ZMod 2) :=
    { toFun := fun x j => ∑ i : Fin n, (D[j]).coeff i * x i
      map_add' := fun x y => by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [Finset.mul_sum]; congr 1; ext i; ring }
  let bD : Fin D.length → ZMod 2 := fun j => (D[j]).rhs + 1
  have hmemD : ∀ x : Fin n → ZMod 2, x ∈ sheet (ZMod 2) D ↔ Φ x = bD := by
    intro x; constructor
    · intro hx; ext j; have hj := hx (D[j]) (List.getElem_mem j.isLt); simpa [isFalsified, evalLin, Φ, bD] using hj
    · intro hΦ l hl; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl; have hjj := congrFun hΦ ⟨j, hj⟩; simpa [isFalsified, evalLin, Φ, bD] using hjj
  by_cases hEmpty : ∃ x₀ : Fin n → ZMod 2, x₀ ∈ sheet (ZMod 2) D
  · obtain ⟨x₀, hx₀D⟩ := hEmpty; have hx₀C : x₀ ∈ sheet (ZMod 2) C := hsub hx₀D; intro z hzD l hlC
    let φl : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ i : Fin n, l.coeff i * x i
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          congr 1; ext i; ring }
    have hker : LinearMap.ker Φ ≤ LinearMap.ker φl := by
      intro v hv; have hxv : x₀ + v ∈ sheet (ZMod 2) D := by rw [hmemD] at hx₀D ⊢; rw [map_add, hv, add_zero, hx₀D]
      have h1 : φl (x₀ + v) = l.rhs + 1 := by simpa [isFalsified, evalLin, φl] using hsub hxv l hlC
      have h0 : φl x₀ = l.rhs + 1 := by simpa [isFalsified, evalLin, φl] using hx₀C l hlC
      rw [map_add, h0] at h1
      have hsub0 : (l.rhs + 1) + φl v - (l.rhs + 1) = (l.rhs + 1) - (l.rhs + 1) :=
        congrArg (· - (l.rhs + 1)) h1
      simpa [LinearMap.mem_ker] using hsub0
    let g_range : LinearMap.range Φ →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => φl y.2.choose
        map_add' := fun y₁ y₂ => by
          have hd : (y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose) ∈ LinearMap.ker Φ := by
            rw [LinearMap.mem_ker, map_sub, map_add, y₁.2.choose_spec, y₂.2.choose_spec,
              (y₁ + y₂).2.choose_spec]; simp
          have h0 := hker hd; rw [LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at h0; exact h0
        map_smul' := fun c y => by
          have hd : (c • y).2.choose - c • y.2.choose ∈ LinearMap.ker Φ := by rw [LinearMap.mem_ker, map_sub, map_smul, y.2.choose_spec, (c • y).2.choose_spec]; simp
          have h0 := hker hd
          rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at h0; exact h0 }
    obtain ⟨ψ, hψ⟩ := exists_linearMap_extension (LinearMap.range Φ) g_range
    have hψΦ : ∀ v : Fin n → ZMod 2, ψ (Φ v) = φl v := by
      intro v; have h1 := hψ ⟨Φ v, ⟨v, rfl⟩⟩; dsimp only [g_range, LinearMap.coe_mk, AddHom.coe_mk] at h1
      have hd : (⟨Φ v, ⟨v, rfl⟩⟩ : LinearMap.range Φ).2.choose - v ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker, map_sub, (⟨Φ v, ⟨v, rfl⟩⟩ : LinearMap.range Φ).2.choose_spec,
          sub_self]
      have h0 := hker hd; rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h0; exact h1.trans h0
    let w : Fin D.length → ZMod 2 := fun j => ψ (Pi.single j 1)
    have hψ_eval : ∀ y : Fin D.length → ZMod 2, ψ y = ∑ j : Fin D.length, w j * y j := by
      intro y; have hy : y = ∑ j : Fin D.length, y j • Pi.single j (1 : ZMod 2) := by ext k; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hcoeff : ∀ i : Fin n, l.coeff i = ∑ j : Fin D.length, w j * (D[j]).coeff i := by
      intro i; have hi := hψΦ (Pi.single i 1); rw [hψ_eval] at hi; have hφi : φl (Pi.single i 1) = l.coeff i := by simp [φl, Pi.single_apply]
      have hΦi : ∀ j : Fin D.length, Φ (Pi.single i 1) j = (D[j]).coeff i := fun j => by simp [Φ, Pi.single_apply]
      rw [hφi] at hi; simpa [hΦi] using hi.symm
    have hrhs : l.rhs + 1 = ∑ j : Fin D.length, w j * ((D[j]).rhs + 1) := by
      have hx := hψΦ x₀; rw [hψ_eval, (hmemD x₀).mp hx₀D] at hx; have hφx : φl x₀ = l.rhs + 1 := by simpa [isFalsified, evalLin, φl] using hx₀C l hlC
      rw [hφx] at hx; simpa [bD] using hx.symm
    change evalLin K l.coeff z = algebraMap (ZMod 2) K (l.rhs + 1)
    calc evalLin K l.coeff z
        = ∑ i : Fin n, algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * (D[j]).coeff i) * z i := by
            unfold evalLin; refine Finset.sum_congr rfl fun i _ => by rw [hcoeff i]
      _ = ∑ i : Fin n, ∑ j : Fin D.length,
            algebraMap (ZMod 2) K (w j) * (algebraMap (ZMod 2) K ((D[j]).coeff i) * z i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      _ = ∑ j : Fin D.length, algebraMap (ZMod 2) K (w j) * evalLin K (D[j]).coeff z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; rfl
      _ = ∑ j : Fin D.length,
            algebraMap (ZMod 2) K (w j) * algebraMap (ZMod 2) K ((D[j]).rhs + 1) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hzD (D[j]) (List.getElem_mem j.isLt)]
      _ = algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * ((D[j]).rhs + 1)) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
      _ = algebraMap (ZMod 2) K (l.rhs + 1) := by rw [← hrhs]
  · have hbD : bD ∉ LinearMap.range Φ := by
      rintro ⟨x₀, hx₀⟩; exact hEmpty ⟨x₀, (hmemD x₀).mpr hx₀⟩
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_linearMap_vanishing_on_eq_one (LinearMap.range Φ) hbD; let w : Fin D.length → ZMod 2 := fun j => ψ (Pi.single j 1)
    have hψ_eval : ∀ y : Fin D.length → ZMod 2, ψ y = ∑ j : Fin D.length, w j * y j := by
      intro y; have hy : y = ∑ j : Fin D.length, y j • Pi.single j (1 : ZMod 2) := by ext k; simp [Pi.single_apply]
      conv_lhs => rw [hy]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have h0coeff : ∀ i : Fin n, ∑ j : Fin D.length, w j * (D[j]).coeff i = 0 := by
      intro i; have hi := hψ0 (Φ (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩; rw [hψ_eval] at hi; have hΦi : ∀ j : Fin D.length, Φ (Pi.single i 1) j = (D[j]).coeff i := fun j => by simp [Φ, Pi.single_apply]
      simpa [hΦi] using hi
    have h1rhs : ∑ j : Fin D.length, w j * ((D[j]).rhs + 1) = 1 := by rw [← hψ_eval bD]; exact hψ1
    intro z hzD; exfalso
    have hzero : (0 : K) = 1 := by
      calc (0 : K)
          = ∑ i : Fin n, algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * (D[j]).coeff i) * z i := by
              simp only [h0coeff, map_zero, zero_mul, Finset.sum_const_zero]
        _ = ∑ i : Fin n, ∑ j : Fin D.length,
              algebraMap (ZMod 2) K (w j) * (algebraMap (ZMod 2) K ((D[j]).coeff i) * z i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
        _ = ∑ j : Fin D.length, algebraMap (ZMod 2) K (w j) * evalLin K (D[j]).coeff z := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]; rfl
        _ = ∑ j : Fin D.length,
              algebraMap (ZMod 2) K (w j) * algebraMap (ZMod 2) K ((D[j]).rhs + 1) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hzD (D[j]) (List.getElem_mem j.isLt)]
        _ = algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * ((D[j]).rhs + 1)) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
        _ = 1 := by rw [h1rhs, map_one]
    exact zero_ne_one hzero

/-- Exact local leak equality for the `res` rule. -/
theorem leak_res_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (L : Fin n → ZMod 2) (C₁ C₂ : List (LinLit n)) :
    (variety K F ∩ sheet K (C₁ ++ C₂)) \
        (sheet K (⟨L, 0⟩ :: C₁) ∪ sheet K (⟨L, 1⟩ :: C₂)) =
      { z ∈ variety K F ∩ sheet K (C₁ ++ C₂) | ¬ isBooleanVal K (evalLin K L z) } := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
    sheet_append, sheet_cons, isFalsified, isBooleanVal]
  constructor
  · rintro ⟨⟨hzV, hz1, hz2⟩, hnot⟩
    refine ⟨⟨hzV, hz1, hz2⟩, ?_⟩
    rintro (h0 | h1)
    · apply hnot; right; refine ⟨?_, hz2⟩
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, map_zero]; exact h0
    · apply hnot; left; refine ⟨?_, hz1⟩
      rw [zero_add, map_one]; exact h1
  · rintro ⟨⟨hzV, hz1, hz2⟩, hnb⟩
    refine ⟨⟨hzV, hz1, hz2⟩, ?_⟩
    rintro (⟨hp, _⟩ | ⟨hq, _⟩)
    · rw [zero_add, map_one] at hp; exact hnb (Or.inr hp)
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, map_zero] at hq; exact hnb (Or.inl hq)

/-- Exact local leak equality for the `lin` rule. -/
theorem leak_lin_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (L₁ L₂ : Fin n → ZMod 2) (b₁ b₂ : ZMod 2) (C₁ C₂ : List (LinLit n)) :
    (variety K F ∩ sheet K (⟨L₁ + L₂, b₁ + b₂⟩ :: (C₁ ++ C₂))) \
        (sheet K (⟨L₁, b₁⟩ :: C₁) ∪ sheet K (⟨L₂, b₂⟩ :: C₂)) =
      { z ∈ variety K F ∩ sheet K (⟨L₁ + L₂, b₁ + b₂⟩ :: (C₁ ++ C₂)) |
          ¬ isBooleanVal K (evalLin K L₁ z) } := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
    sheet_cons, sheet_append, isFalsified, isBooleanVal]
  constructor
  · rintro ⟨⟨hzV, hsum, hz1, hz2⟩, hnot⟩
    refine ⟨⟨hzV, hsum, hz1, hz2⟩, ?_⟩
    rw [evalLin_add] at hsum; intro hbool; rw [← algebraMap_zmod2_pair_eq_bool b₁] at hbool; apply hnot; rcases hbool with hb₁ | hb₁'
    · right; refine ⟨?_, hz2⟩
      have h2 : evalLin K L₂ z = algebraMap (ZMod 2) K (b₁ + b₂ + 1) + evalLin K L₁ z := by
        have h' := congrArg (· + evalLin K L₁ z) hsum
        have hcancel : evalLin K L₁ z + evalLin K L₂ z + evalLin K L₁ z = evalLin K L₂ z := by
          calc evalLin K L₁ z + evalLin K L₂ z + evalLin K L₁ z
              = (evalLin K L₁ z + evalLin K L₁ z) + evalLin K L₂ z := by ring
            _ = 0 + evalLin K L₂ z := by rw [char2_add_self]
            _ = evalLin K L₂ z := zero_add _
        rwa [hcancel] at h'
      rw [h2, hb₁, ← map_add]; congr 1
      calc b₁ + b₂ + 1 + b₁ = (b₁ + b₁) + (b₂ + 1) := by ring
        _ = 0 + (b₂ + 1) := by rw [char2_add_self]
        _ = b₂ + 1 := zero_add _
    · left; exact ⟨hb₁', hz1⟩
  · rintro ⟨⟨hzV, hsum, hz1, hz2⟩, hnb⟩
    refine ⟨⟨hzV, hsum, hz1, hz2⟩, ?_⟩
    rw [evalLin_add] at hsum
    rintro (⟨hp, _⟩ | ⟨hq, _⟩)
    · apply hnb; rw [← algebraMap_zmod2_pair_eq_bool b₁]; right; exact hp
    · apply hnb; rw [← algebraMap_zmod2_pair_eq_bool b₁]; left
      have h1 : evalLin K L₁ z = algebraMap (ZMod 2) K (b₁ + b₂ + 1) + evalLin K L₂ z := by
        have h' := congrArg (· + evalLin K L₂ z) hsum
        have hcancel : evalLin K L₁ z + evalLin K L₂ z + evalLin K L₂ z = evalLin K L₁ z := by
          calc evalLin K L₁ z + evalLin K L₂ z + evalLin K L₂ z
              = evalLin K L₁ z + (evalLin K L₂ z + evalLin K L₂ z) := by ring
            _ = evalLin K L₁ z + 0 := by rw [char2_add_self]
            _ = evalLin K L₁ z := add_zero _
        rwa [hcancel] at h'
      rw [h1, hq, ← map_add]; congr 1
      calc b₁ + b₂ + 1 + (b₂ + 1) = b₁ + ((b₂ + 1) + (b₂ + 1)) := by ring
        _ = b₁ + 0 := by rw [char2_add_self]
        _ = b₁ := add_zero _

/-- Exact local leak trichotomy / equality for sound two-premise semantic inference (`Sem-Lin`). -/
theorem leak_sem2_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (Cp Cq C : List (LinLit n))
    (hsem : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cp ∪ sheet (ZMod 2) Cq) :
    sheet K C ⊆ sheet K Cp ∪ sheet K Cq ∨
      ∃ L : Fin n → ZMod 2,
        (variety K F ∩ sheet K C) \ (sheet K Cp ∪ sheet K Cq) =
          { z ∈ variety K F ∩ sheet K C | ¬ isBooleanVal K (evalLin K L z) } := by
  classical
  by_cases hCp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cp
  · left; exact (sheet_mono_of_bool_sheet_mono K hCp).trans Set.subset_union_left
  by_cases hCq : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cq
  · left; exact (sheet_mono_of_bool_sheet_mono K hCq).trans Set.subset_union_right
  right; have hnotCp : ∃ x₂, x₂ ∈ sheet (ZMod 2) C ∧ x₂ ∉ sheet (ZMod 2) Cp := by by_contra h; push Not at h; exact hCp h
  have hnotCq : ∃ x₁, x₁ ∈ sheet (ZMod 2) C ∧ x₁ ∉ sheet (ZMod 2) Cq := by by_contra h; push Not at h; exact hCq h
  obtain ⟨x₂, hx₂C, hx₂nCp⟩ := hnotCp; obtain ⟨x₁, hx₁C, hx₁nCq⟩ := hnotCq; have hx₂Cq : x₂ ∈ sheet (ZMod 2) Cq := (hsem hx₂C).resolve_left hx₂nCp; have hx₁Cp : x₁ ∈ sheet (ZMod 2) Cp := (hsem hx₁C).resolve_right hx₁nCq
  let mkSub : List (LinLit n) → Submodule (ZMod 2) (Fin n → ZMod 2) := fun D =>
    { carrier := { v | ∀ l ∈ D, (∑ i : Fin n, l.coeff i * v i) = 0 }
      add_mem' := fun {u v} hu hv l hl => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu l hl, hv l hl, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c {v} hv l hl => by
        simp only [Pi.smul_apply, smul_eq_mul]; have : ∑ i : Fin n, l.coeff i * (c * v i) = c * ∑ i : Fin n, l.coeff i * v i := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hv l hl, mul_zero] }
  let W := mkSub C; let W₁ := mkSub (C ++ Cp); let W₂ := mkSub (C ++ Cq)
  have hsheet_shift : ∀ (D : List (LinLit n)) {a : Fin n → ZMod 2}, a ∈ sheet (ZMod 2) D →
      ∀ x : Fin n → ZMod 2, x ∈ sheet (ZMod 2) D ↔ x - a ∈ mkSub D := by
    intro D a ha x; constructor
    · intro hx l hl; have h1 : (∑ i, l.coeff i * x i) = l.rhs + 1 := by simpa [isFalsified, evalLin] using hx l hl
      have h0 : (∑ i, l.coeff i * a i) = l.rhs + 1 := by simpa [isFalsified, evalLin] using ha l hl
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h0, sub_self]
    · intro hsub l hl; have hd : (∑ i, l.coeff i * (x i - a i)) = 0 := hsub l hl; have h0 : (∑ i, l.coeff i * a i) = l.rhs + 1 := by simpa [isFalsified, evalLin] using ha l hl
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hd
      change (∑ i, algebraMap (ZMod 2) (ZMod 2) (l.coeff i) * x i) =
        algebraMap (ZMod 2) (ZMod 2) (l.rhs + 1)
      simpa using hd.trans h0
  have hW₁_le : W₁ ≤ W := fun v hv l hl => hv l (List.mem_append_left _ hl); have hW₂_le : W₂ ≤ W := fun v hv l hl => hv l (List.mem_append_left _ hl); have hx₁_in_1 : x₁ ∈ sheet (ZMod 2) (C ++ Cp) := by rw [sheet_append]; exact ⟨hx₁C, hx₁Cp⟩
  have hx₂_in_2 : x₂ ∈ sheet (ZMod 2) (C ++ Cq) := by rw [sheet_append]; exact ⟨hx₂C, hx₂Cq⟩
  have hW₁_lt : W₁ < W := lt_of_le_of_ne hW₁_le fun hEq => by
    have hdiff : x₂ - x₁ ∈ W := (hsheet_shift C hx₁C x₂).mp hx₂C; rw [← hEq] at hdiff; have hx₂1 := (hsheet_shift (C ++ Cp) hx₁_in_1 x₂).mpr hdiff; rw [sheet_append] at hx₂1; exact hx₂nCp hx₂1.2
  have hW₂_lt : W₂ < W := lt_of_le_of_ne hW₂_le fun hEq => by
    have hdiff : x₁ - x₂ ∈ W := (hsheet_shift C hx₂C x₁).mp hx₁C; rw [← hEq] at hdiff; have hx₁2 := (hsheet_shift (C ++ Cq) hx₂_in_2 x₁).mpr hdiff; rw [sheet_append] at hx₁2; exact hx₁nCq hx₁2.2
  have hcard_lt : ∀ {U : Submodule (ZMod 2) (Fin n → ZMod 2)}, U < W →
      2 * Fintype.card U ≤ Fintype.card W := by
    intro U hU; have hfin : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) W := Submodule.finrank_lt_finrank_of_lt hU
    have h1 : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by have := Module.card_eq_pow_finrank (K := ZMod 2) (V := U); simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    have h2 : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W); simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    rw [h1, h2]; have hpow : 2 ^ (Module.finrank (ZMod 2) U + 1) ≤ 2 ^ Module.finrank (ZMod 2) W := Nat.pow_le_pow_right (by omega) hfin; simpa [pow_succ, mul_comm] using hpow
  have hc1 := hcard_lt hW₁_lt; have hc2 := hcard_lt hW₂_lt
  let S_W : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ W)
  let S_1 : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ W₁)
  let S_2 : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun v => v - (x₂ - x₁) ∈ W₂)
  have hcover : S_W ⊆ S_1 ∪ S_2 := by
    intro v hv; simp only [S_W, Finset.mem_filter, Finset.mem_univ, true_and] at hv; have hx : x₁ + v ∈ sheet (ZMod 2) C := by rw [hsheet_shift C hx₁C]; simpa using hv
    rcases hsem hx with h1 | h2
    · apply Finset.mem_union_left; simp only [S_1, Finset.mem_filter, Finset.mem_univ, true_and]; have h1' : x₁ + v ∈ sheet (ZMod 2) (C ++ Cp) := by rw [sheet_append]; exact ⟨hx, h1⟩
      simpa using (hsheet_shift (C ++ Cp) hx₁_in_1 (x₁ + v)).mp h1'
    · apply Finset.mem_union_right; simp only [S_2, Finset.mem_filter, Finset.mem_univ, true_and]; have h2' : x₁ + v ∈ sheet (ZMod 2) (C ++ Cq) := by rw [sheet_append]; exact ⟨hx, h2⟩
      have := (hsheet_shift (C ++ Cq) hx₂_in_2 (x₁ + v)).mp h2'; rwa [show x₁ + v - x₂ = v - (x₂ - x₁) by abel] at this
  have hcard_SW : S_W.card = Fintype.card W := by simpa [S_W] using (Fintype.card_subtype (· ∈ W)).symm
  have hcard_S1 : S_1.card = Fintype.card W₁ := by simpa [S_1] using (Fintype.card_subtype (· ∈ W₁)).symm
  have hcard_S2 : S_2.card = Fintype.card W₂ := by
    have hbij : S_2 = (Finset.univ.filter (· ∈ W₂)).image (fun u => u + (x₂ - x₁)) := by
      ext v; simp only [S_2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hv => ⟨v - (x₂ - x₁), hv, sub_add_cancel v (x₂ - x₁)⟩,
        fun ⟨u, hu, hEq⟩ => by rw [← hEq]; simpa using hu⟩
    rw [hbij, Finset.card_image_of_injective _ (add_left_injective _)]
    simpa using (Fintype.card_subtype (· ∈ W₂)).symm
  have hdisj : Disjoint S_1 S_2 := by
    rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne; have hpos : 0 < (S_1 ∩ S_2).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hsum := Finset.card_union_add_card_inter S_1 S_2; have hle : S_W.card ≤ (S_1 ∪ S_2).card := Finset.card_le_card hcover; rw [hcard_SW] at hle; rw [hcard_S1, hcard_S2] at hsum; omega
  have hcard_eq1 : 2 * Fintype.card W₁ = Fintype.card W := by have hle : S_W.card ≤ S_1.card + S_2.card := (Finset.card_le_card hcover).trans (Finset.card_union_le S_1 S_2); rw [hcard_SW, hcard_S1, hcard_S2] at hle; omega
  have hfin1 : Module.finrank (ZMod 2) W₁ + 1 = Module.finrank (ZMod 2) W := by
    have h1 : Fintype.card W₁ = 2 ^ Module.finrank (ZMod 2) W₁ := by simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W₁)
    have h2 : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    rw [h1, h2] at hcard_eq1; exact Nat.pow_right_injective (le_refl 2) (by simpa [pow_succ, mul_comm] using hcard_eq1)
  have hW_eq : W₁ = W₂ := by
    by_contra hne
    have hsup_gt : W₁ < W₁ ⊔ W₂ := lt_of_le_of_ne le_sup_left fun hEq => by
      have h2le1 : W₂ ≤ W₁ := le_sup_right.trans hEq.symm.le; have hle : S_W.card ≤ S_1.card + S_2.card := (Finset.card_le_card hcover).trans (Finset.card_union_le S_1 S_2)
      rw [hcard_SW, hcard_S1, hcard_S2] at hle; have hc2_eq : Fintype.card W₂ = Fintype.card W₁ := by omega
      have ha : Fintype.card W₁ = 2 ^ Module.finrank (ZMod 2) W₁ := by simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W₁)
      have hb : Fintype.card W₂ = 2 ^ Module.finrank (ZMod 2) W₂ := by simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := W₂)
      rw [ha, hb] at hc2_eq; exact hne (Submodule.eq_of_le_of_finrank_eq h2le1 (Nat.pow_right_injective (le_refl 2) hc2_eq)).symm
    have hsup_eq : W₁ ⊔ W₂ = W := by apply Submodule.eq_of_le_of_finrank_eq (sup_le hW₁_le hW₂_le); have hgt := Submodule.finrank_lt_finrank_of_lt hsup_gt; have hle := Submodule.finrank_mono (sup_le hW₁_le hW₂_le); omega
    have hdiffW : x₂ - x₁ ∈ W₁ ⊔ W₂ := by rw [hsup_eq]; exact (hsheet_shift C hx₁C x₂).mp hx₂C
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hdiffW; have hw₁_S1 : w₁ ∈ S_1 := by simp [S_1, hw₁]
    have hw₁_S2 : w₁ ∈ S_2 := by simp only [S_2, Finset.mem_filter, Finset.mem_univ, true_and]; rw [show w₁ - (x₂ - x₁) = -w₂ by rw [← hsum]; abel]; exact W₂.neg_mem hw₂
    exact Finset.disjoint_left.mp hdisj hw₁_S1 hw₁_S2
  have hdiff_notin : x₂ - x₁ ∉ W₁ := fun hmem => by have hx₂1 := (hsheet_shift (C ++ Cp) hx₁_in_1 x₂).mpr hmem; rw [sheet_append] at hx₂1; exact hx₂nCp hx₂1.2
  obtain ⟨ψ, hψW₁, hψdiff⟩ := exists_linearMap_vanishing_on_eq_one W₁ hdiff_notin; let L : Fin n → ZMod 2 := fun i => ψ (Pi.single i 1)
  have hψ_eval : ∀ x : Fin n → ZMod 2, ψ x = ∑ i : Fin n, L i * x i := by
    intro x; have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by ext k; simp [Pi.single_apply]
    conv_lhs => rw [hx]; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let b₁ : ZMod 2 := ψ x₁
  have hψx₂ : ψ x₂ = b₁ + 1 := by
    have h := map_sub ψ x₂ x₁; rw [hψdiff] at h
    have hadd := congrArg (· + ψ x₁) h.symm
    simpa [b₁, add_comm] using hadd
  have hb11 : b₁ + 1 + 1 = b₁ := by
    calc b₁ + 1 + 1 = b₁ + (1 + 1) := by ring
      _ = b₁ + 0 := by rw [char2_add_self]
      _ = b₁ := add_zero _
  have hB1_eq : sheet (ZMod 2) (C ++ Cp) = sheet (ZMod 2) (⟨L, b₁ + 1⟩ :: C) := by
    ext x; rw [sheet_cons]; constructor
    · intro hx; have hxC : x ∈ sheet (ZMod 2) C := (sheet_append (ZMod 2) C Cp ▸ hx).1; have hd : x - x₁ ∈ W₁ := (hsheet_shift (C ++ Cp) hx₁_in_1 x).mp hx; refine ⟨?_, hxC⟩
      change (∑ i, algebraMap (ZMod 2) (ZMod 2) (L i) * x i) = algebraMap (ZMod 2) (ZMod 2) (b₁ + 1 + 1); rw [hb11]; have hψ0 := hψW₁ (x - x₁) hd; rw [map_sub, sub_eq_zero] at hψ0; simpa [hψ_eval, b₁] using hψ0
    · rintro ⟨hLx, hxC⟩
      have hψx : ψ x = b₁ := by
        have hLx' : (∑ i, L i * x i) = b₁ + 1 + 1 := by simpa [isFalsified, evalLin] using hLx
        rw [hψ_eval, hLx', hb11]
      rcases hsem hxC with h1 | h2
      · rw [sheet_append]; exact ⟨hxC, h1⟩
      · exfalso; have hd2 : x - x₂ ∈ W₂ := (hsheet_shift (C ++ Cq) hx₂_in_2 x).mp (by rw [sheet_append]; exact ⟨hxC, h2⟩)
        rw [← hW_eq] at hd2; have hψ0 := hψW₁ (x - x₂) hd2; rw [map_sub, sub_eq_zero, hψx, hψx₂] at hψ0
        exact (zero_ne_one : (0 : ZMod 2) ≠ 1) (by simpa using congrArg (· - b₁) hψ0)
  have hB2_eq : sheet (ZMod 2) (C ++ Cq) = sheet (ZMod 2) (⟨L, b₁⟩ :: C) := by
    ext x; rw [sheet_cons]; constructor
    · intro hx; have hxC : x ∈ sheet (ZMod 2) C := (sheet_append (ZMod 2) C Cq ▸ hx).1; have hd : x - x₂ ∈ W₂ := (hsheet_shift (C ++ Cq) hx₂_in_2 x).mp hx; rw [← hW_eq] at hd; refine ⟨?_, hxC⟩
      have hψ0 := hψW₁ (x - x₂) hd; rw [map_sub, sub_eq_zero, hψx₂] at hψ0; change (∑ i, algebraMap (ZMod 2) (ZMod 2) (L i) * x i) = algebraMap (ZMod 2) (ZMod 2) (b₁ + 1); simpa [hψ_eval] using hψ0
    · rintro ⟨hLx, hxC⟩
      have hψx : ψ x = b₁ + 1 := by
        have hLx' : (∑ i, L i * x i) = b₁ + 1 := by simpa [isFalsified, evalLin] using hLx
        rw [hψ_eval, hLx']
      rcases hsem hxC with h1 | h2
      · exfalso; have hd1 : x - x₁ ∈ W₁ := (hsheet_shift (C ++ Cp) hx₁_in_1 x).mp (by rw [sheet_append]; exact ⟨hxC, h1⟩)
        have hψ0 := hψW₁ (x - x₁) hd1; rw [map_sub, sub_eq_zero, hψx] at hψ0
        exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [b₁] using congrArg (· - b₁) hψ0)
      · rw [sheet_append]; exact ⟨hxC, h2⟩
  have hKB1 : sheet K (C ++ Cp) = sheet K (⟨L, b₁ + 1⟩ :: C) := Set.Subset.antisymm (sheet_mono_of_bool_sheet_mono K hB1_eq.le) (sheet_mono_of_bool_sheet_mono K hB1_eq.ge)
  have hKB2 : sheet K (C ++ Cq) = sheet K (⟨L, b₁⟩ :: C) := Set.Subset.antisymm (sheet_mono_of_bool_sheet_mono K hB2_eq.le) (sheet_mono_of_bool_sheet_mono K hB2_eq.ge); refine ⟨L, ?_⟩
  ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, isBooleanVal]; constructor
  · rintro ⟨⟨hzV, hzC⟩, hnot⟩
    refine ⟨⟨hzV, hzC⟩, ?_⟩
    rw [← algebraMap_zmod2_pair_eq_bool b₁]
    rintro (h0 | h1)
    · apply hnot; left
      have hz1 : z ∈ sheet K (⟨L, b₁ + 1⟩ :: C) := by
        rw [sheet_cons]; refine ⟨?_, hzC⟩
        change evalLin K L z = algebraMap (ZMod 2) K (b₁ + 1 + 1); rw [hb11]; exact h0
      rw [← hKB1, sheet_append] at hz1; exact hz1.2
    · apply hnot; right; have hz2 : z ∈ sheet K (⟨L, b₁⟩ :: C) := by rw [sheet_cons]; exact ⟨h1, hzC⟩
      rw [← hKB2, sheet_append] at hz2; exact hz2.2
  · rintro ⟨⟨hzV, hzC⟩, hnb⟩
    refine ⟨⟨hzV, hzC⟩, ?_⟩
    rintro (hzCp | hzCq)
    · apply hnb; rw [← algebraMap_zmod2_pair_eq_bool b₁]; left; have hz1 : z ∈ sheet K (C ++ Cp) := by rw [sheet_append]; exact ⟨hzC, hzCp⟩
      rw [hKB1, sheet_cons] at hz1; have h1 : evalLin K L z = algebraMap (ZMod 2) K (b₁ + 1 + 1) := hz1.1; rwa [hb11] at h1
    · apply hnb; rw [← algebraMap_zmod2_pair_eq_bool b₁]; right; have hz2 : z ∈ sheet K (C ++ Cq) := by rw [sheet_append]; exact ⟨hzC, hzCq⟩
      rw [hKB2, sheet_cons] at hz2; exact hz2.1

/-- Unified `Res(⊕)` / `Sem-Lin` derivation step covering the 5-rule fragment,
Itsykson–Sokolov semantic weakening, and sound two-premise inference. -/
inductive GhostRefStep (n : ℕ) (Clauses : Set (List (LinLit n)))
    (lines : List (List (LinLit n))) (idx : ℕ) (C : List (LinLit n)) : Prop where
  | inputClause (hC : C ∈ Clauses) : GhostRefStep n Clauses lines idx C
  | em (L : Fin n → ZMod 2) (hC : C = [⟨L, 0⟩, ⟨L, 1⟩]) : GhostRefStep n Clauses lines idx C
  | dropFalse (C₁ : List (LinLit n)) (p : ℕ) (hp : p < idx) (hp_lt : p < lines.length)
      (hp_eq : lines[p] = ⟨0, 1⟩ :: C₁) (hC : C = C₁) : GhostRefStep n Clauses lines idx C
  | semWeak (p : ℕ) (hp : p < idx) (hp_lt : p < lines.length)
      (himp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) lines[p]) : GhostRefStep n Clauses lines idx C
  | res (L : Fin n → ZMod 2) (C₁ C₂ : List (LinLit n)) (p q : ℕ)
      (hp : p < idx) (hq : q < idx) (hp_lt : p < lines.length) (hq_lt : q < lines.length)
      (hp_eq : lines[p] = ⟨L, 0⟩ :: C₁) (hq_eq : lines[q] = ⟨L, 1⟩ :: C₂)
      (hC : C = C₁ ++ C₂) : GhostRefStep n Clauses lines idx C
  | lin (L₁ L₂ : Fin n → ZMod 2) (b₁ b₂ : ZMod 2) (C₁ C₂ : List (LinLit n)) (p q : ℕ)
      (hp : p < idx) (hq : q < idx) (hp_lt : p < lines.length) (hq_lt : q < lines.length)
      (hp_eq : lines[p] = ⟨L₁, b₁⟩ :: C₁) (hq_eq : lines[q] = ⟨L₂, b₂⟩ :: C₂)
      (hC : C = ⟨L₁ + L₂, b₁ + b₂⟩ :: (C₁ ++ C₂)) : GhostRefStep n Clauses lines idx C
  | sem2 (p q : ℕ) (hp : p < idx) (hq : q < idx)
      (hp_lt : p < lines.length) (hq_lt : q < lines.length)
      (himp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) lines[p] ∪ sheet (ZMod 2) lines[q]) :
      GhostRefStep n Clauses lines idx C

/-- Predicate identifying a binary inference step (`res`, `lin`, or `sem2`) with parents `(p, q)`
justifying line `idx` of a refutation. -/
def IsBinaryGhostStep {n : ℕ} (lines : List (List (LinLit n))) (idx p q : ℕ) : Prop :=
  p < idx ∧ q < idx ∧ ∃ (hp : p < lines.length) (hq : q < lines.length) (hidx : idx < lines.length),
    sheet (ZMod 2) lines[idx] ⊆ sheet (ZMod 2) lines[p] ∪ sheet (ZMod 2) lines[q]

/-- Predicate identifying a **first-capture variety seam step** for `(K, F)`: line `idx` is a
binary ghost inference step AND is the earliest line in `lines` whose `K`-sheet captures some
variety point `z ∈ variety K F`. Once every point of `variety K F` has been captured by earlier
lines, later derivation lines (including the final empty clause `[]`) are NOT first-capture seam
steps. -/
def IsFirstCaptureSeamStep (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (lines : List (List (LinLit n))) (idx : ℕ) : Prop :=
  (∃ p q : ℕ, IsBinaryGhostStep lines idx p q) ∧
  ∃ (hidx : idx < lines.length) (z : Fin n → K),
    z ∈ variety K F ∧ z ∈ sheet K lines[idx] ∧
    ∀ (j : ℕ) (hj : j < lines.length), j < idx → z ∉ sheet K lines[j]

/-- A DAG refutation of `Clauses` ending in the empty clause `[]`. -/
structure GhostRefutation (n : ℕ) (Clauses : Set (List (LinLit n))) where
  lines : List (List (LinLit n))
  valid : ∀ (idx : ℕ) (hidx : idx < lines.length), GhostRefStep n Clauses lines idx lines[idx]
  refutes : lines.getLast? = some []

/-- **`[INFRA 1A]` Universal `K`-Ghost Tape-Seam Conservation Law:**
For ANY field extension `K / 𝔽₂`, ANY `K`-sound encoding `Clauses` of `F`, and ANY DAG refutation
`pf`, EVERY `K`-root `z ∈ V_K(F)` is first captured at a unique earliest line `u` (so `z ∉ S_K(C_j)`
for all `j < u`), which is a binary inference step (with parents `p, q < u`, never an input clause
or semantic weakening step) witnessing `L(z) ∉ 𝔽₂`. -/
theorem seam_conservation_cover (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
    (hsound : KSoundEncoding K F Clauses)
    (pf : GhostRefutation n Clauses) :
    ∀ z ∈ variety K F,
      ∃ (u : ℕ) (hu : u < pf.lines.length) (p q : ℕ) (hp : p < pf.lines.length)
        (hq : q < pf.lines.length) (L : Fin n → ZMod 2),
        p < u ∧ q < u ∧
        IsBinaryGhostStep pf.lines u p q ∧
        z ∈ (variety K F ∩ sheet K pf.lines[u]) \ (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) ∧
        ¬ isBooleanVal K (evalLin K L z) ∧
        ∀ (j : ℕ) (hj : j < pf.lines.length), j < u → z ∉ sheet K pf.lines[j] := by
  classical
  intro z hzV; have hne : pf.lines ≠ [] := fun h => by have href := pf.refutes; rw [h] at href; simp at href
  have hlast_idx : pf.lines.length - 1 < pf.lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  have hlast_eq : pf.lines[pf.lines.length - 1]'hlast_idx = [] := by
    have h1 := List.getLast?_eq_some_getLast hne
    rw [pf.refutes] at h1; have h2 : pf.lines.getLast hne = [] := Option.some.inj h1.symm; rwa [List.getLast_eq_getElem] at h2
  have hex : ∃ u : ℕ, ∃ hu : u < pf.lines.length, z ∈ sheet K pf.lines[u] := ⟨pf.lines.length - 1, hlast_idx, by rw [hlast_eq, sheet_nil]; trivial⟩; let u := Nat.find hex; obtain ⟨hu, hzu⟩ := Nat.find_spec hex
  have hmin : ∀ j < u, ∀ hj : j < pf.lines.length, z ∉ sheet K pf.lines[j] := fun j hj hjlt hzj =>
    Nat.find_min hex hj ⟨hjlt, hzj⟩
  rcases pf.valid u hu with
    hC | ⟨L, hC⟩ | ⟨C₁, p, hp, hp_lt, hp_eq, hC⟩ | ⟨p, hp, hp_lt, himp⟩ |
    ⟨L, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨L₁, L₂, b₁, b₂, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨p, q, hp, hq, hp_lt, hq_lt, himp⟩
  · exfalso; have hdisj := hsound _ hC
    have : z ∈ sheet K pf.lines[u] ∩ variety K F := ⟨hzu, hzV⟩; rw [hdisj] at this; exact this
  · exfalso; rw [hC, sheet_cons, sheet_cons, sheet_nil] at hzu
    have h0 : evalLin K L z = 1 := by simpa [isFalsified] using hzu.1
    have h1 : evalLin K L z = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [isFalsified, h11] using hzu.2.1
    exact zero_ne_one (h1.symm.trans h0)
  · exfalso; apply hmin p hp hp_lt; rw [hp_eq, sheet_cons]
    refine ⟨?_, by rwa [← hC]⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [isFalsified, evalLin_zero, h11]
  · exfalso; exact hmin p hp hp_lt (sheet_mono_of_bool_sheet_mono K himp hzu)
  · have hnp : z ∉ sheet K pf.lines[p] := hmin p hp hp_lt; have hnq : z ∉ sheet K pf.lines[q] := hmin q hq hq_lt
    have hleak : z ∈ (variety K F ∩ sheet K pf.lines[u]) \
        (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) := ⟨⟨hzV, hzu⟩, fun h => h.elim hnp hnq⟩
    have hL : ¬ isBooleanVal K (evalLin K L z) := by have hleak' := hleak; rw [hC, hp_eq, hq_eq, leak_res_eq] at hleak'; exact hleak'.2
    have hbin : IsBinaryGhostStep pf.lines u p q := by
      refine ⟨hp, hq, hp_lt, hq_lt, hu, fun x hx => ?_⟩
      rw [hC, sheet_append] at hx; rw [hp_eq, hq_eq, sheet_cons, sheet_cons]; rcases zmod2_eq_zero_or_one (evalLin (ZMod 2) L x) with h0 | h1
      · right; have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        exact ⟨by simpa [isFalsified, h11] using h0, hx.2⟩
      · left; exact ⟨by simpa [isFalsified] using h1, hx.1⟩
    exact ⟨u, hu, p, q, hp_lt, hq_lt, L, hp, hq, hbin, hleak, hL, fun j hj hju => hmin j hju hj⟩
  · have hnp : z ∉ sheet K pf.lines[p] := hmin p hp hp_lt; have hnq : z ∉ sheet K pf.lines[q] := hmin q hq hq_lt
    have hleak : z ∈ (variety K F ∩ sheet K pf.lines[u]) \
        (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) := ⟨⟨hzV, hzu⟩, fun h => h.elim hnp hnq⟩
    have hL : ¬ isBooleanVal K (evalLin K L₁ z) := by have hleak' := hleak; rw [hC, hp_eq, hq_eq, leak_lin_eq] at hleak'; exact hleak'.2
    have hbin : IsBinaryGhostStep pf.lines u p q := by
      refine ⟨hp, hq, hp_lt, hq_lt, hu, fun x hx => ?_⟩
      rw [hC, sheet_cons, sheet_append] at hx; rw [hp_eq, hq_eq, sheet_cons, sheet_cons]; have hsum : evalLin (ZMod 2) L₁ x + evalLin (ZMod 2) L₂ x = b₁ + b₂ + 1 := by simpa [isFalsified, evalLin_add] using hx.1
      by_cases h1 : evalLin (ZMod 2) L₁ x = b₁ + 1
      · left; exact ⟨by simpa [isFalsified] using h1, hx.2.1⟩
      · right
        have hb : evalLin (ZMod 2) L₁ x = b₁ := by
          have hpair : evalLin (ZMod 2) L₁ x = b₁ ∨ evalLin (ZMod 2) L₁ x = b₁ + 1 := by
            simpa using (algebraMap_zmod2_pair_eq_bool (K := ZMod 2) b₁ (evalLin (ZMod 2) L₁ x)).mpr
              (zmod2_eq_zero_or_one _)
          exact hpair.resolve_right h1
        have h2 : evalLin (ZMod 2) L₂ x = b₂ + 1 := by
          rw [hb] at hsum
          have h' := congrArg (· + b₁) hsum
          have hlhs : b₁ + evalLin (ZMod 2) L₂ x + b₁ = evalLin (ZMod 2) L₂ x := by
            calc b₁ + evalLin (ZMod 2) L₂ x + b₁ = (b₁ + b₁) + evalLin (ZMod 2) L₂ x := by ring
              _ = 0 + evalLin (ZMod 2) L₂ x := by rw [char2_add_self]
              _ = evalLin (ZMod 2) L₂ x := zero_add _
          have hrhs : b₁ + b₂ + 1 + b₁ = b₂ + 1 := by
            calc b₁ + b₂ + 1 + b₁ = (b₁ + b₁) + (b₂ + 1) := by ring
              _ = 0 + (b₂ + 1) := by rw [char2_add_self]
              _ = b₂ + 1 := zero_add _
          rwa [hlhs, hrhs] at h'
        exact ⟨by simpa [isFalsified] using h2, hx.2.2⟩
    exact ⟨u, hu, p, q, hp_lt, hq_lt, L₁, hp, hq, hbin, hleak, hL, fun j hj hju => hmin j hju hj⟩
  · have hnp : z ∉ sheet K pf.lines[p] := hmin p hp hp_lt; have hnq : z ∉ sheet K pf.lines[q] := hmin q hq hq_lt
    have hleak : z ∈ (variety K F ∩ sheet K pf.lines[u]) \
        (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) := ⟨⟨hzV, hzu⟩, fun h => h.elim hnp hnq⟩
    rcases leak_sem2_eq K F pf.lines[p] pf.lines[q] pf.lines[u] himp with hzero | ⟨L, hLeq⟩
    · exfalso; exact (hzero hzu).elim hnp hnq
    · have hL : ¬ isBooleanVal K (evalLin K L z) := by rw [hLeq] at hleak; exact hleak.2
      exact ⟨u, hu, p, q, hp_lt, hq_lt, L, hp, hq, ⟨hp, hq, hp_lt, hq_lt, hu, himp⟩, hleak, hL, fun j hj hju => hmin j hju hj⟩

/-- **`[INFRA 1B]` Boolean Soundness Cover of Used Input Clauses in Any `Res(⊕)` Refutation:**
For EVERY `pf : GhostRefutation n Clauses` and EVERY Boolean point `x : Fin n → ZMod 2`,
some line `u < pf.lines.length` of `pf` is an input clause (`pf.lines[u] ∈ Clauses`) whose
Boolean falsifier sheet contains `x`. -/
theorem refutation_inputClauses_cover_bool {n : ℕ} {Clauses : Set (List (LinLit n))}
    (pf : GhostRefutation n Clauses) :
    ∀ x : Fin n → ZMod 2, ∃ u : Fin pf.lines.length,
      pf.lines[u.1] ∈ Clauses ∧ x ∈ sheet (ZMod 2) pf.lines[u.1] := by
  classical
  intro x; have hne : pf.lines ≠ [] := fun h => by have href := pf.refutes; rw [h] at href; simp at href
  have hlast_idx : pf.lines.length - 1 < pf.lines.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  have hlast_eq : pf.lines[pf.lines.length - 1]'hlast_idx = [] := by
    have h1 := List.getLast?_eq_some_getLast hne
    rw [pf.refutes] at h1; have h2 : pf.lines.getLast hne = [] := Option.some.inj h1.symm; rwa [List.getLast_eq_getElem] at h2
  have hex : ∃ u : ℕ, ∃ hu : u < pf.lines.length, x ∈ sheet (ZMod 2) pf.lines[u] := ⟨pf.lines.length - 1, hlast_idx, by rw [hlast_eq, sheet_nil]; trivial⟩; let u := Nat.find hex; obtain ⟨hu, hxu⟩ := Nat.find_spec hex
  have hmin : ∀ j < u, ∀ hj : j < pf.lines.length, x ∉ sheet (ZMod 2) pf.lines[j] := fun j hj hjlt hxj => Nat.find_min hex hj ⟨hjlt, hxj⟩
  rcases pf.valid u hu with
    hC | ⟨L, hC⟩ | ⟨C₁, p, hp, hp_lt, hp_eq, hC⟩ | ⟨p, hp, hp_lt, himp⟩ |
    ⟨L, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨L₁, L₂, b₁, b₂, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨p, q, hp, hq, hp_lt, hq_lt, himp⟩
  · exact ⟨⟨u, hu⟩, hC, hxu⟩
  · exfalso; rw [hC, sheet_cons, sheet_cons, sheet_nil] at hxu
    have h0 : evalLin (ZMod 2) L x = 1 := by simpa [isFalsified] using hxu.1
    have h1 : evalLin (ZMod 2) L x = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [isFalsified, h11] using hxu.2.1
    exact zero_ne_one (h1.symm.trans h0)
  · exfalso; apply hmin p hp hp_lt; rw [hp_eq, sheet_cons]
    refine ⟨?_, by rwa [← hC]⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [isFalsified, evalLin_zero, h11]
  · exfalso; exact hmin p hp hp_lt (himp hxu)
  · exfalso; rw [hC, sheet_append] at hxu
    rcases zmod2_eq_zero_or_one (evalLin (ZMod 2) L x) with h0 | h1
    · apply hmin q hq hq_lt; rw [hq_eq, sheet_cons]; have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      exact ⟨by simpa [isFalsified, h11] using h0, hxu.2⟩
    · apply hmin p hp hp_lt; rw [hp_eq, sheet_cons]; exact ⟨by simpa [isFalsified] using h1, hxu.1⟩
  · exfalso; rw [hC, sheet_cons, sheet_append] at hxu
    have hsum : evalLin (ZMod 2) L₁ x + evalLin (ZMod 2) L₂ x = b₁ + b₂ + 1 := by simpa [isFalsified, evalLin_add] using hxu.1
    by_cases h1 : evalLin (ZMod 2) L₁ x = b₁ + 1
    · apply hmin p hp hp_lt; rw [hp_eq, sheet_cons]; exact ⟨by simpa [isFalsified] using h1, hxu.2.1⟩
    · apply hmin q hq hq_lt; rw [hq_eq, sheet_cons]
      have hb : evalLin (ZMod 2) L₁ x = b₁ := by
        have hpair : evalLin (ZMod 2) L₁ x = b₁ ∨ evalLin (ZMod 2) L₁ x = b₁ + 1 := by
          simpa using (algebraMap_zmod2_pair_eq_bool (K := ZMod 2) b₁ (evalLin (ZMod 2) L₁ x)).mpr
            (zmod2_eq_zero_or_one _)
        exact hpair.resolve_right h1
      have h2 : evalLin (ZMod 2) L₂ x = b₂ + 1 := by
        rw [hb] at hsum
        have h' := congrArg (· + b₁) hsum
        have hlhs : b₁ + evalLin (ZMod 2) L₂ x + b₁ = evalLin (ZMod 2) L₂ x := by
          calc b₁ + evalLin (ZMod 2) L₂ x + b₁ = (b₁ + b₁) + evalLin (ZMod 2) L₂ x := by ring
            _ = 0 + evalLin (ZMod 2) L₂ x := by rw [char2_add_self]
            _ = evalLin (ZMod 2) L₂ x := zero_add _
        have hrhs : b₁ + b₂ + 1 + b₁ = b₂ + 1 := by
          calc b₁ + b₂ + 1 + b₁ = (b₁ + b₁) + (b₂ + 1) := by ring
            _ = 0 + (b₂ + 1) := by rw [char2_add_self]
            _ = b₂ + 1 := zero_add _
        rwa [hlhs, hrhs] at h'
      exact ⟨by simpa [isFalsified] using h2, hxu.2.2⟩
  · exfalso; rcases himp hxu with hp' | hq'
    · exact hmin p hp hp_lt hp'
    · exact hmin q hq hq_lt hq'

/-- Homogeneous direction submodule of a linear clause `C` over any field extension `K / 𝔽₂`. -/
def clauseDir (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (C : List (LinLit n)) : Submodule K (Fin n → K) where
  carrier := { w | ∀ l ∈ C, evalLin K l.coeff w = 0 }
  zero_mem' l _ := by simp [evalLin]
  add_mem' {u v} hu hv l hl := by rw [evalLin_add_right, hu l hl, hv l hl, add_zero]
  smul_mem' c {v} hv l hl := by rw [evalLin_smul_right, hv l hl, mul_zero]

/-- **`[INFRA 1C]` Affine Sheet Characterization & Codimension Bound for Any Linear Clause:**
For any field extension `K / 𝔽₂`, any linear clause `C : List (LinLit n)`, and any `z₀ ∈ sheet K C`:
1. `sheet K C = { z | z - z₀ ∈ clauseDir K C }` (exact affine subspace);
2. `n - finrank K (clauseDir K C) ≤ C.length` (codimension bounded by clause width);
3. Scalar-extension invariance: `finrank K (clauseDir K C) = finrank (ZMod 2) (clauseDir (ZMod 2) C)`. -/
theorem sheet_eq_affine_and_codim_invariance (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (C : List (LinLit n)) :
    (∀ z₀ ∈ sheet K C, ∀ z : Fin n → K, z ∈ sheet K C ↔ z - z₀ ∈ clauseDir K C) ∧
    n - finrank K (clauseDir K C) ≤ C.length ∧
    finrank K (clauseDir K C) = finrank (ZMod 2) (clauseDir (ZMod 2) C) := by
  classical
  have haff : ∀ z₀ ∈ sheet K C, ∀ z : Fin n → K, z ∈ sheet K C ↔ z - z₀ ∈ clauseDir K C := by
    intro z₀ hz₀ z; constructor
    · intro hz l hl; rw [show z - z₀ = z + (-1 : K) • z₀ by ext i; simp [sub_eq_add_neg]]; rw [evalLin_add_right, evalLin_smul_right, hz l hl, hz₀ l hl]; ring
    · intro hdir l hl; have h0 : evalLin K l.coeff (z - z₀) = 0 := hdir l hl; have hrew : z = z₀ + (z - z₀) := (add_sub_cancel z₀ z).symm; change evalLin K l.coeff z = algebraMap (ZMod 2) K (l.rhs + 1)
      rw [hrew, evalLin_add_right, h0, add_zero]; exact hz₀ l hl
  -- Matrix representation `M : Matrix (Fin C.length) (Fin n) (ZMod 2)` of `clauseDir`
  let M : Matrix (Fin C.length) (Fin n) (ZMod 2) := Matrix.of fun j i => (C[j]).coeff i
  let φK : (Fin n → K) →ₗ[K] (Fin C.length → K) := (M.map (algebraMap (ZMod 2) K)).mulVecLin; let φ2 : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin C.length → ZMod 2) := M.mulVecLin
  have hkerK : LinearMap.ker φK = clauseDir K C := by
    ext w
    simp only [LinearMap.mem_ker, φK, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, M, Matrix.of_apply, funext_iff, Pi.zero_apply]
    constructor
    · intro h l hl; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl; exact h ⟨j, hj⟩
    · intro h j; exact h (C[j]) (List.getElem_mem j.isLt)
  have hker2 : LinearMap.ker φ2 = clauseDir (ZMod 2) C := by
    ext w
    simp only [LinearMap.mem_ker, φ2, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      M, Matrix.of_apply, funext_iff, Pi.zero_apply]
    constructor
    · intro h l hl; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl; simpa [evalLin] using h ⟨j, hj⟩
    · intro h j; simpa [evalLin] using h (C[j]) (List.getElem_mem j.isLt)
  have hcodim : n - finrank K (clauseDir K C) ≤ C.length := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φK; rw [hkerK, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrn
    have hrg : finrank K (LinearMap.range φK) ≤ C.length := by
      calc finrank K (LinearMap.range φK) ≤ finrank K (Fin C.length → K) := Submodule.finrank_le _
        _ = C.length := by simp
    omega
  -- Prove `finrank K (ker φK) = finrank (ZMod 2) (ker φ2)` via lifting an `𝔽₂`-basis of `ker φ2` and
  -- dual functionals vanishing on `ker φ2`!
  have hfin_eq : finrank K (clauseDir K C) = finrank (ZMod 2) (clauseDir (ZMod 2) C) := by
    -- Let `r = finrank (ZMod 2) (clauseDir (ZMod 2) C)`.
    -- First show `r ≤ finrank K (clauseDir K C)` by mapping a basis of `clauseDir (ZMod 2) C` via `algebraMap`.
    let b2 := Module.finBasis (ZMod 2) (clauseDir (ZMod 2) C); let liftVec : (Fin n → ZMod 2) → (Fin n → K) := fun v i => algebraMap (ZMod 2) K (v i)
    have hlift_mem : ∀ v ∈ clauseDir (ZMod 2) C, liftVec v ∈ clauseDir K C := by
      intro v hv l hl; change ∑ i : Fin n, algebraMap (ZMod 2) K (l.coeff i) * algebraMap (ZMod 2) K (v i) = 0; have h0 : ∑ i : Fin n, l.coeff i * v i = 0 := by simpa [evalLin] using hv l hl
      calc ∑ i : Fin n, algebraMap (ZMod 2) K (l.coeff i) * algebraMap (ZMod 2) K (v i)
          = algebraMap (ZMod 2) K (∑ i : Fin n, l.coeff i * v i) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
        _ = 0 := by rw [h0, map_zero]
    -- Show `r ≤ finrank K (clauseDir K C)` AND `finrank K (range φK) ≥ finrank (ZMod 2) (range φ2)`!
    -- Even cleaner: prove BOTH `finrank (ZMod 2) (ker φ2) ≤ finrank K (ker φK)` AND
    -- `finrank (ZMod 2) (range φ2) ≤ finrank K (range φK)` using linear independence preservation!
    have hlin_lift : ∀ {k m : ℕ} (v : Fin k → (Fin m → ZMod 2)),
        LinearIndependent (ZMod 2) v →
        LinearIndependent K (fun j i => algebraMap (ZMod 2) K (v j i)) := by
      intro k m v hv; rw [Fintype.linearIndependent_iff]; intro c hc j₀
      -- Dualize over `ZMod 2`: for each `j₀ : Fin k`, pick a linear functional `ψ : (Fin m → ZMod 2) →ₗ ZMod 2`
      -- mapping `v j₀ ↦ 1` and `v j ↦ 0` for `j ≠ j₀`!
      let S : Submodule (ZMod 2) (Fin m → ZMod 2) := Submodule.span (ZMod 2) (Set.range fun j : {j : Fin k // j ≠ j₀} => v j.1)
      have hv_notin : v j₀ ∉ S := by
        intro hmem; rw [Submodule.mem_span_range_iff_exists_fun] at hmem; obtain ⟨a, ha⟩ := hmem; let g : Fin k → ZMod 2 := fun j => if hj : j = j₀ then 1 else -a ⟨j, hj⟩
        have hsum0 : ∑ j : Fin k, g j • v j = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; have hg0 : g j₀ = 1 := by simp [g]
          rw [hg0, one_smul]
          have hrest : ∑ j ∈ Finset.univ.erase j₀, g j • v j = -(∑ j : {j : Fin k // j ≠ j₀}, a j • v j.1) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun j hj => (⟨j, Finset.ne_of_mem_erase hj⟩ : {j : Fin k // j ≠ j₀}))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
              (fun j hj => by
                have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
                simp only [g, hne, ↓reduceDIte, neg_smul])
          rw [hrest, ha, add_neg_cancel]
        have hg0 := Fintype.linearIndependent_iff.mp hv g hsum0 j₀; simp [g] at hg0
      obtain ⟨ψ, hψS, hψ1⟩ := exists_linearMap_vanishing_on_eq_one S hv_notin; let w : Fin m → ZMod 2 := fun i => ψ (Pi.single i 1)
      have hψ_dot : ∀ u : Fin m → ZMod 2, ψ u = ∑ i : Fin m, w i * u i := by
        intro u; have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : ZMod 2) := by ext t; simp [Pi.single_apply]
        conv_lhs => rw [hu]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have h0 : ∑ i : Fin m, algebraMap (ZMod 2) K (w i) * (∑ j : Fin k, c j • (fun t => algebraMap (ZMod 2) K (v j t))) i = 0 := by rw [hc]; simp
      have hsimp : ∑ i : Fin m, algebraMap (ZMod 2) K (w i) * (∑ j : Fin k, c j * algebraMap (ZMod 2) K (v j i)) =
          ∑ j : Fin k, c j * algebraMap (ZMod 2) K (ψ (v j)) := by
        calc ∑ i : Fin m, algebraMap (ZMod 2) K (w i) * (∑ j : Fin k, c j * algebraMap (ZMod 2) K (v j i))
            = ∑ i : Fin m, ∑ j : Fin k, c j * (algebraMap (ZMod 2) K (w i) * algebraMap (ZMod 2) K (v j i)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin k, c j * ∑ i : Fin m, algebraMap (ZMod 2) K (w i * v j i) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [map_mul]
          _ = ∑ j : Fin k, c j * algebraMap (ZMod 2) K (ψ (v j)) := by
                refine Finset.sum_congr rfl fun j _ => by rw [← map_sum, hψ_dot]
      have h0' : ∑ j : Fin k, c j * algebraMap (ZMod 2) K (ψ (v j)) = 0 := by rw [← hsimp]; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
      rw [Finset.sum_eq_single j₀] at h0'
      · rw [hψ1, map_one, mul_one] at h0'; exact h0'
      · intro j _ hjne; have hmem : v j ∈ S := Submodule.subset_span ⟨⟨j, hjne⟩, rfl⟩; rw [hψS (v j) hmem, map_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
    have hker_le : finrank (ZMod 2) (clauseDir (ZMod 2) C) ≤ finrank K (clauseDir K C) := by
      let v : Fin (finrank (ZMod 2) (clauseDir (ZMod 2) C)) → (Fin n → ZMod 2) := fun j => (b2 j).1
      have hv_ind : LinearIndependent (ZMod 2) v := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp b2.linearIndependent g
          (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
      let vK : Fin (finrank (ZMod 2) (clauseDir (ZMod 2) C)) → clauseDir K C := fun j => ⟨liftVec (v j), hlift_mem (v j) (b2 j).2⟩
      have hvK_ind : LinearIndependent K vK := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp (hlin_lift v hv_ind) g
          (by simpa [vK, liftVec] using congrArg Subtype.val hg)
      have hcard := hvK_ind.fintype_card_le_finrank; simpa using hcard
    have hrg_le : finrank (ZMod 2) (LinearMap.range φ2) ≤ finrank K (LinearMap.range φK) := by
      let br := Module.finBasis (ZMod 2) (LinearMap.range φ2); let r := finrank (ZMod 2) (LinearMap.range φ2); let y : Fin r → (Fin C.length → ZMod 2) := fun j => (br j).1
      have hy_ind : LinearIndependent (ZMod 2) y := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp br.linearIndependent g
          (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
      have hy_mem : ∀ j : Fin r, (fun s => algebraMap (ZMod 2) K (y j s)) ∈ LinearMap.range φK := by
        intro j; obtain ⟨x, hx⟩ := (br j).2; refine ⟨liftVec x, ?_⟩
        ext s; have hxs := congrFun hx s
        change (∑ i : Fin n, algebraMap (ZMod 2) K (M s i) * algebraMap (ZMod 2) K (x i)) =
          algebraMap (ZMod 2) K ((br j).1 s)
        rw [← hxs]
        change (∑ i : Fin n, algebraMap (ZMod 2) K (M s i) * algebraMap (ZMod 2) K (x i)) =
          algebraMap (ZMod 2) K (∑ i : Fin n, M s i * x i)
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
      let yK : Fin r → LinearMap.range φK := fun j => ⟨fun s => algebraMap (ZMod 2) K (y j s), hy_mem j⟩
      have hyK_ind : LinearIndependent K yK := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp (hlin_lift y hy_ind) g
          (by simpa [yK] using congrArg Subtype.val hg)
      simpa [r] using hyK_ind.fintype_card_le_finrank
    have hrnK := LinearMap.finrank_range_add_finrank_ker φK; have hrn2 := LinearMap.finrank_range_add_finrank_ker φ2; rw [hkerK, Module.finrank_pi_fintype] at hrnK; rw [hker2, Module.finrank_pi_fintype] at hrn2
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hrnK hrn2
    omega
  exact ⟨haff, hcodim, hfin_eq⟩

end Section1F4AndSeamConservation

/-! ## Section 2 — `[FRONT A / UPGRADE C12]` Wiring Track 20 Sheet Covers Into `𝔽₄`-Sound `Res(⊕)` -/

section Section2FrontAC12

/-- Linear equivalence identifying `Fin (2 * b) → K` with `(Fin b → K) × (Fin b → K)`. -/
def vecToPairEquiv (K : Type*) [Field K] (b : ℕ) :
    (Fin (2 * b) → K) ≃ₗ[K] ((Fin b → K) × (Fin b → K)) where
  toFun z := (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨b + i.1, by omega⟩)
  invFun p i := if h : i.1 < b then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - b, by omega⟩
  left_inv z := by
    funext i; by_cases h : i.1 < b
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    apply Prod.ext <;> funext i
    · simp [i.isLt]
    · have hnot : ¬ (b + i.1 < b) := by omega
      simp [hnot]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **`[ADVANCE A1.1]` Exact `b = 3` Hyperbolic `𝔽₄` Sheet-Cover Classification (`= 20`):**
Instantiates `Track20.hyperbolic_b3_exact_cover_general` at `K = F4` (`q = 4`), proving exact
minimum cover size `4² + 4 = 20` (strictly beating `16`, `17`, and `18`) with an explicit
20-sheet linear 3-subspace witness. -/
theorem f4_hyperbolic_b3_exact_cover_20 :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 3 → F4) × (Fin 3 → F4))
      (W : ι → Submodule F4 ((Fin 3 → F4) × (Fin 3 → F4))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 3 (z α + w) = 0) →
      (∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
        ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      20 ≤ I.card) ∧
    (∃ (WOf : Fin 20 → Submodule F4 ((Fin 3 → F4) × (Fin 3 → F4))),
      (∀ α, finrank F4 (WOf α) = 3) ∧
      (∀ α, ∀ w ∈ WOf α, hyperbolicQ F4 3 w = 0) ∧
      (∀ z : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 z = 0 → ∃ α, z ∈ WOf α)) := by
  have h := hyperbolic_b3_exact_cover_general F4; have h20 : Fintype.card F4 ^ 2 + Fintype.card F4 = 20 := by rw [F4.card_eq_four]; norm_num
  refine ⟨fun I z W hin hcov => ?_, ?_⟩
  · have hlb := h.1 I z W hin hcov; omega
  · obtain ⟨WOf, hdim, hQ, hcov⟩ := h.2
    exact ⟨fun α => WOf (finCongr h20.symm α), fun α => hdim _, fun α => hQ _,
      fun z hz => by obtain ⟨α, hα⟩ := hcov z hz; exact ⟨finCongr h20 α, by simpa using hα⟩⟩

open Classical in
/-- **`[ADVANCE A1.2]` Exact `≥ 20` First-Capture Seam Lower Bound for Fiber-Confined `𝔽₄`-Sound `Res(⊕)` Refutations Covering `Q_3⁻¹(0)`:**
Let `F ⊆ 𝔽₂[X_0..X_{n-1}]` be ANY polynomial system and `π : (Fin n → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4))`
any `𝔽₄`-linear projection such that `Q_3⁻¹(0) ⊆ π '' variety F4 F`.
If `Clauses` is an `𝔽₄`-sound encoding of `F`, and `pf` is ANY `Res(⊕)` refutation whose
**first-capture variety seam steps** (`IsFirstCaptureSeamStep F4 F pf.lines u`) project wholly inside
`Q_3⁻¹(0)` (`∀ z ∈ sheet F4 pf.lines[u], Q_3(π z) = 0`), then `pf` has **at least `20`** (`= 4² + 4`)
distinct first-capture seam steps! (Non-vacuity is certified inside Lean below by
`exists_satisfiable_confined_q3_seam_refutation`.) -/
theorem res_xor_f4_q3_seam_cover_ge_20 {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (Clauses : Set (List (LinLit n)))
    (hsound : KSoundEncoding F4 F Clauses)
    (pf : GhostRefutation n Clauses)
    (π : (Fin n → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4)))
    (hsurj_var : ∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
      ∃ z ∈ variety F4 F, π z = p)
    (hconf : ∀ (u : Fin pf.lines.length),
      IsFirstCaptureSeamStep F4 F pf.lines u.1 →
      ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0) :
    20 ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      IsFirstCaptureSeamStep F4 F pf.lines u.1).card := by
  classical
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin n → F4,
      u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick; let zProj : Fin pf.lines.length → (Fin 3 → F4) × (Fin 3 → F4) := fun u => π (z₀ u); let WProj : Fin pf.lines.length → Submodule F4 ((Fin 3 → F4) × (Fin 3 → F4)) := fun u => (clauseDir F4 pf.lines[u.1]).map π
  have hin : ∀ u ∈ I, ∀ w ∈ WProj u, hyperbolicQ F4 3 (zProj u + w) = 0 := by
    intro u hu w hw; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz₀_mem : z₀ u ∈ sheet F4 pf.lines[u.1] := hz₀ u hu
    have hzv_mem : z₀ u + v ∈ sheet F4 pf.lines[u.1] := by rw [(sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).1 (z₀ u) hz₀_mem]; simpa using hv
    have hfc := (Finset.mem_filter.mp hu).2; rw [show zProj u + π v = π (z₀ u + v) by simp [zProj, map_add]]; exact hconf u hfc (z₀ u + v) hzv_mem
  have hcov : ∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
      ∃ u ∈ I, p ∈ affineSheetSet (zProj u) (WProj u) := by
    intro p hp; obtain ⟨z, hzV, rfl⟩ := hsurj_var p hp; obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z hzV
    have hzu : z ∈ sheet F4 pf.lines[u] := hleak.1.2; let uFin : Fin pf.lines.length := ⟨u, hu⟩; have huI : uFin ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p₀, q₀, hbin⟩, hu, z, hzV, hzu, hmin⟩⟩; refine ⟨uFin, huI, ?_⟩
    have hz₀_mem : z₀ uFin ∈ sheet F4 pf.lines[uFin.1] := hz₀ uFin huI; have hdiff : z - z₀ uFin ∈ clauseDir F4 pf.lines[uFin.1] := ((sheet_eq_affine_and_codim_invariance F4 pf.lines[uFin.1]).1 (z₀ uFin) hz₀_mem z).mp hzu
    change π z - π (z₀ uFin) ∈ (clauseDir F4 pf.lines[uFin.1]).map π; rw [← map_sub]; exact Submodule.mem_map_of_mem hdiff
  exact f4_hyperbolic_b3_exact_cover_20.1 I zProj WProj hin hcov

open Classical in
/-- **`[WALL A1.3]` Rim-Guarding Unconfined-Refutation Counterexample (`1` First-Capture Seam Step Without Confinement):**
For the Boolean-UNSAT 7-variable system `F_3 = { Q_3(X_0..X_5), X_6² + X_6 + 1 }` whose `𝔽₄`-variety
projects surjectively onto `Q_3⁻¹(0)` (`V_{𝔽₄}(F_3) = Q_3⁻¹(0) × {ω, ω+1}`), omitting the
first-capture fiber-confinement hypothesis permits a 3-line `𝔽₄`-sound `Res(⊕)` refutation with ONLY
**1** first-capture seam step (and `≤ 1` binary step total), whose single resolution step `[]`
genuinely violates first-capture confinement `hconf` (projecting onto all of `𝔽₄^6 ⊄ Q_3⁻¹(0)`). -/
theorem res_xor_f4_q3_unconfined_wall :
    let q3Poly : MvPolynomial (Fin 7) (ZMod 2) :=
      MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 4 +
      MvPolynomial.X 2 * MvPolynomial.X 5
    let ghostPoly : MvPolynomial (Fin 7) (ZMod 2) := MvPolynomial.X 6 ^ 2 + MvPolynomial.X 6 + 1; let F : Set (MvPolynomial (Fin 7) (ZMod 2)) := {q3Poly, ghostPoly}
    let e6 : Fin 7 → ZMod 2 := Pi.single 6 1; let C0 : List (LinLit 7) := [⟨e6, 0⟩]; let C1 : List (LinLit 7) := [⟨e6, 1⟩]; let Clauses : Set (List (LinLit 7)) := {C0, C1}
    let π : (Fin 7 → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4)) :=
      { toFun := fun z => (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨3 + i.1, by omega⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    variety (ZMod 2) F = ∅ ∧
    (∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
      ∃ z ∈ variety F4 F, π z = p) ∧
    KSoundEncoding F4 F Clauses ∧
    ∃ pf : GhostRefutation 7 Clauses,
      pf.lines.length = 3 ∧
      (Finset.univ.filter fun u : Fin pf.lines.length =>
        ∃ p q : ℕ, IsBinaryGhostStep pf.lines u.1 p q).card ≤ 1 ∧
      (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card = 1 ∧
      ¬ (∀ u : Fin pf.lines.length,
          IsFirstCaptureSeamStep F4 F pf.lines u.1 →
          ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0) := by
  intro q3Poly ghostPoly F e6 C0 C1 Clauses π
  have hunsat : variety (ZMod 2) F = ∅ := by
    ext x; simp only [variety, F, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨ghostPoly, Or.inr rfl, ?_⟩
    simp only [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X]; rcases zmod2_eq_zero_or_one (x 6) with h | h <;> rw [h] <;> decide
  have hproj : ∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 →
      ∃ z ∈ variety F4 F, π z = p := by
    intro ⟨x, y⟩ hQ
    let z : Fin 7 → F4 := fun i =>
      if h : i.1 < 3 then x ⟨i.1, h⟩
      else if h2 : i.1 < 6 then y ⟨i.1 - 3, by omega⟩
      else F4.omega
    refine ⟨z, ?_, Prod.ext (funext fun i => by simp [π, z]) (funext fun i => by
      have h2 : 3 + i.1 < 6 := by omega
      simp [π, z, h2])⟩
    intro f hf; rcases hf with rfl | rfl
    · simp only [q3Poly, map_add, map_mul, MvPolynomial.aeval_X, z]; have hQ' : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 := by simpa [hyperbolicQ, dotProduct, Fin.sum_univ_three] using hQ
      simpa using hQ'
    · simp only [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X, z]; exact F4.omega_sq_add_omega_add_one
  have heval6 : ∀ z : Fin 7 → F4, evalLin F4 e6 z = z 6 := fun z => by
    unfold evalLin e6; rw [Finset.sum_eq_single (6 : Fin 7)]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsound : KSoundEncoding F4 F Clauses := by
    intro C hC; ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]; intro hzS hzV
    have hgh : z 6 ^ 2 + z 6 + 1 = 0 := by simpa [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X] using hzV ghostPoly (Or.inr rfl)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hC with rfl | rfl
    · have hz6 : z 6 = 1 := by
        simpa [C0, sheet_cons, sheet_nil, isFalsified, heval6] using hzS
      rw [hz6] at hgh; exact absurd hgh (by decide)
    · have hz6 : z 6 = 0 := by
        simpa [C1, sheet_cons, sheet_nil, isFalsified, heval6, h11] using hzS
      rw [hz6] at hgh; exact absurd hgh (by decide)
  let pf : GhostRefutation 7 Clauses :=
    { lines := [C0, C1, []]
      valid := fun idx hidx => by
        simp only [List.length_cons, List.length_nil] at hidx
        interval_cases idx
        · exact GhostRefStep.inputClause (Or.inl rfl)
        · exact GhostRefStep.inputClause (Or.inr rfl)
        · exact GhostRefStep.res e6 [] [] 0 1 (by omega) (by omega) (by simp) (by simp) rfl rfl rfl
      refutes := rfl }
  have hsub : (Finset.univ.filter fun u : Fin pf.lines.length =>
      ∃ p q : ℕ, IsBinaryGhostStep pf.lines u.1 p q) ⊆ {⟨2, by simp [pf]⟩} := by
    intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hu ⊢; obtain ⟨p, q, hpu, hqu, _, _, _, hcov⟩ := hu; have hu_lt : u.1 < 3 := u.2
    interval_cases h : u.1
    · omega
    · exfalso; have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      have hmem : (fun _ : Fin 7 => (0 : ZMod 2)) ∈ sheet (ZMod 2) C1 := by
        simp only [C1, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
          Set.mem_ofPred_eq, isFalsified, evalLin, mul_zero, Finset.sum_const_zero]
        decide
      have hcontra := hcov (by simpa [pf, h] using hmem)
      simp only [pf, List.getElem_cons_zero, Set.mem_union, or_self, C0, sheet_cons, sheet_nil,
        Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq, isFalsified, evalLin,
        mul_zero, Finset.sum_const_zero] at hcontra
      exact absurd hcontra (by decide)
    · exact Fin.ext h
  have hfc2 : IsFirstCaptureSeamStep F4 F pf.lines 2 := by
    obtain ⟨z₀, hz₀V, _⟩ := hproj (0, 0) (by simp [hyperbolicQ]); obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z₀ hz₀V
    have hu2 : u = 2 := by have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨u, hu⟩, ⟨p₀, q₀, hbin⟩⟩); exact congrArg Fin.val (Finset.mem_singleton.mp hmem)
    subst hu2; exact ⟨⟨p₀, q₀, hbin⟩, hu, z₀, hz₀V, hleak.1.2, hmin⟩
  have hfc_eq : (Finset.univ.filter fun u : Fin pf.lines.length =>
      IsFirstCaptureSeamStep F4 F pf.lines u.1) = {⟨2, by simp [pf]⟩} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Finset.mem_singleton.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h.1⟩)),
      fun h => by rw [h]; exact hfc2⟩
  refine ⟨hunsat, hproj, hsound, pf, rfl, (Finset.card_le_card hsub).trans (by simp), by rw [hfc_eq]; simp, fun hconf => ?_⟩
  let w : Fin 7 → F4 := fun i => if i.1 = 0 ∨ i.1 = 3 then 1 else 0; have hQ0 := hconf ⟨2, by simp [pf]⟩ hfc2 w (by change w ∈ sheet F4 []; rw [sheet_nil]; trivial); have hQ1 : hyperbolicQ F4 3 (π w) = 1 := by simp [hyperbolicQ, dotProduct, π, w]
  rw [hQ1] at hQ0; exact one_ne_zero hQ0

private def f4Re : F4 → ZMod 2
  | F4.zero => 0 | F4.one => 1 | F4.omega => 0 | F4.omega1 => 1

private def f4Im : F4 → ZMod 2
  | F4.zero => 0 | F4.one => 0 | F4.omega => 1 | F4.omega1 => 1

private lemma f4_re_im (a : F4) :
    algebraMap (ZMod 2) F4 (f4Re a) + F4.omega * algebraMap (ZMod 2) F4 (f4Im a) = a := by
  change F4.ofZMod2 (f4Re a) + F4.omega * F4.ofZMod2 (f4Im a) = a; cases a <;> decide

private lemma f4_bool_iff (a : F4) : a ^ 2 + a = 0 ↔ ∃ c : ZMod 2, a = algebraMap (ZMod 2) F4 c := by
  constructor
  · intro h; cases a
    · exact ⟨0, by change F4.zero = F4.ofZMod2 0; decide⟩
    · exact ⟨1, by change F4.one = F4.ofZMod2 1; decide⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rintro ⟨c, rfl⟩; rcases zmod2_eq_zero_or_one c with rfl | rfl <;> (change (F4.ofZMod2 _) ^ 2 + F4.ofZMod2 _ = 0; decide)

private lemma f4_sq_sum {ι : Type*} (s : Finset ι) (f : ι → F4) : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  have hadd : ∀ a b : F4, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by cases a <;> cases b <;> decide
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

private def pinLit (n : ℕ) (i : Fin n) (val : ZMod 2) : LinLit n := ⟨Pi.single i 1, val + 1⟩

private lemma isFalsified_pinLit (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (i : Fin n) (val : ZMod 2) (z : Fin n → K) :
    isFalsified K (pinLit n i val) z ↔ z i = algebraMap (ZMod 2) K val := by
  have h11 : val + 1 + 1 = val := by rcases zmod2_eq_zero_or_one val with rfl | rfl <;> decide
  have hev : evalLin K (Pi.single i 1) z = z i := by
    unfold evalLin; rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  simp only [isFalsified, pinLit, hev, h11]

private def pinClause (M : ℕ) : (k : ℕ) → k ≤ M → (Fin M → ZMod 2) → List (LinLit (M + 1))
  | 0, _, _ => []
  | k + 1, hk, a => pinLit (M + 1) ⟨k, by omega⟩ (a ⟨k, by omega⟩) :: pinClause M k (by omega) a

private lemma mem_sheet_pinClause (K : Type*) [Field K] [Algebra (ZMod 2) K] (M : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ M) (a : Fin M → ZMod 2) (z : Fin (M + 1) → K),
    z ∈ sheet K (pinClause M k hk a) ↔ ∀ (i : Fin M), i.1 < k → z ⟨i.1, by omega⟩ = algebraMap (ZMod 2) K (a i)
  | 0, _, _, _ => by simp [pinClause, sheet_nil]
  | k + 1, hk, a, z => by
    rw [pinClause, sheet_cons, Set.mem_inter_iff, Set.mem_ofPred_eq, isFalsified_pinLit,
      mem_sheet_pinClause K M k (by omega)]
    constructor
    · rintro ⟨hkz, hlt⟩ i hik; by_cases hlt' : i.1 < k
      · exact hlt i hlt'
      · have heq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega); rw [heq]; exact hkz
    · intro h; exact ⟨h ⟨k, by omega⟩ (Nat.lt_succ_self k), fun i hik => h i (by omega)⟩

private lemma pinClause_eq {M k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ ≤ M) (hk₂ : k₂ ≤ M) (a : Fin M → ZMod 2) :
    pinClause M k₁ hk₁ a = pinClause M k₂ hk₂ a := by subst h; rfl

private def SimpleValidPrefix (n : ℕ) (Clauses : Set (List (LinLit n))) (L : List (List (LinLit n))) : Prop :=
  ∀ (idx : ℕ) (hidx : idx < L.length), L[idx] ∈ Clauses ∨
    ∃ (p q : ℕ), p < idx ∧ q < idx ∧ ∃ (hp : p < L.length) (hq : q < L.length),
      sheet (ZMod 2) L[idx] ⊆ sheet (ZMod 2) L[p] ∪ sheet (ZMod 2) L[q]

private lemma simpleValid_snoc_in {n : ℕ} {Clauses : Set (List (LinLit n))} {L : List (List (LinLit n))} {C : List (LinLit n)}
    (hL : SimpleValidPrefix n Clauses L) (hC : C ∈ Clauses) : SimpleValidPrefix n Clauses (L ++ [C]) := fun idx hidx => by
  by_cases hlt : idx < L.length
  · rw [List.getElem_append_left hlt]; rcases hL idx hlt with h1 | ⟨p, q, hp, hq, hpl, hql, himp⟩
    · exact Or.inl h1
    · refine Or.inr ⟨p, q, hp, hq, by simp; omega, by simp; omega, ?_⟩
      rwa [List.getElem_append_left hpl, List.getElem_append_left hql]
  · have heq : idx = L.length := by simp at hidx; omega
    subst heq; simp [hC]

private lemma simpleValid_snoc_sem2 {n : ℕ} {Clauses : Set (List (LinLit n))} {L : List (List (LinLit n))}
    {C C₁ C₂ : List (LinLit n)} (hL : SimpleValidPrefix n Clauses L) (h1 : C₁ ∈ L) (h2 : C₂ ∈ L)
    (himp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) C₁ ∪ sheet (ZMod 2) C₂) : SimpleValidPrefix n Clauses (L ++ [C]) := fun idx hidx => by
  by_cases hlt : idx < L.length
  · rw [List.getElem_append_left hlt]; rcases hL idx hlt with ha | ⟨p, q, hp, hq, hpl, hql, hsub⟩
    · exact Or.inl ha
    · refine Or.inr ⟨p, q, hp, hq, by simp; omega, by simp; omega, ?_⟩
      rwa [List.getElem_append_left hpl, List.getElem_append_left hql]
  · have heq : idx = L.length := by simp at hidx; omega
    subst heq; obtain ⟨p, hp, hLp⟩ := List.mem_iff_getElem.mp h1; obtain ⟨q, hq, hLq⟩ := List.mem_iff_getElem.mp h2; refine Or.inr ⟨p, q, hp, hq, by simp; omega, by simp; omega, ?_⟩
    simpa [List.getElem_append_left hp, List.getElem_append_left hq, hLp, hLq] using himp

private lemma exists_boolean_pin_refutation (M : ℕ) :
    let Clauses : Set (List (LinLit (M + 1))) := { C | ∃ (a : Fin M → ZMod 2) (b : ZMod 2), C = pinLit (M + 1) ⟨M, Nat.lt_succ_self M⟩ b :: pinClause M M le_rfl a }
    ∃ (L₁ R : List (List (LinLit (M + 1)))) (pf : GhostRefutation (M + 1) Clauses),
      pf.lines = L₁ ++ R ∧ (∀ a : Fin M → ZMod 2, pinClause M M le_rfl a ∈ L₁) ∧
      (∀ C ∈ L₁, C ∈ Clauses ∨ ∃ a : Fin M → ZMod 2, C = pinClause M M le_rfl a) := by
  classical
  intro Clauses; let allA : List (Fin M → ZMod 2) := (Finset.univ : Finset (Fin M → ZMod 2)).toList; have hallA : ∀ a : Fin M → ZMod 2, a ∈ allA := fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  have hstage1 : ∀ as : List (Fin M → ZMod 2), ∃ L₁, SimpleValidPrefix (M + 1) Clauses L₁ ∧
      (∀ a ∈ as, pinClause M M le_rfl a ∈ L₁) ∧ (∀ C ∈ L₁, C ∈ Clauses ∨ ∃ a, C = pinClause M M le_rfl a) := by
    intro as; induction as with
    | nil => exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | cons a rest ih =>
      obtain ⟨L, hLv, hLmem, hLonly⟩ := ih; let c0 := pinLit (M + 1) ⟨M, Nat.lt_succ_self M⟩ 0 :: pinClause M M le_rfl a; let c1 := pinLit (M + 1) ⟨M, Nat.lt_succ_self M⟩ 1 :: pinClause M M le_rfl a
      let L' := ((L ++ [c0]) ++ [c1]) ++ [pinClause M M le_rfl a]; have hv0 : SimpleValidPrefix (M + 1) Clauses (L ++ [c0]) := simpleValid_snoc_in hLv ⟨a, 0, rfl⟩
      have hv1 : SimpleValidPrefix (M + 1) Clauses ((L ++ [c0]) ++ [c1]) := simpleValid_snoc_in hv0 ⟨a, 1, rfl⟩
      have himp : sheet (ZMod 2) (pinClause M M le_rfl a) ⊆ sheet (ZMod 2) c0 ∪ sheet (ZMod 2) c1 := fun x hx => by
        simp only [c0, c1, Set.mem_union, sheet_cons, Set.mem_inter_iff, Set.mem_ofPred_eq, isFalsified_pinLit]; rcases zmod2_eq_zero_or_one (x ⟨M, Nat.lt_succ_self M⟩) with h0 | h1
        · left; exact ⟨by simpa using h0, hx⟩
        · right; exact ⟨by simpa using h1, hx⟩
      have hv2 : SimpleValidPrefix (M + 1) Clauses L' := simpleValid_snoc_sem2 hv1 (by simp) (by simp) himp; refine ⟨L', hv2, fun b hb => ?_, fun C hC => ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hbr
        · simp [L']
        · simp [L', hLmem b hbr]
      · simp only [L', List.mem_append, List.mem_singleton] at hC; rcases hC with ((hCL | rfl) | rfl) | rfl
        · exact hLonly C hCL
        · exact Or.inl ⟨a, 0, rfl⟩
        · exact Or.inl ⟨a, 1, rfl⟩
        · exact Or.inr ⟨a, rfl⟩
  obtain ⟨L₁, hL1v, hL1all, hL1only⟩ := hstage1 allA; have hL1pins : ∀ a : Fin M → ZMod 2, pinClause M M le_rfl a ∈ L₁ := fun a => hL1all a (hallA a)
  have hstep : ∀ (m : ℕ) (hm : m + 1 ≤ M) (L : List (List (LinLit (M + 1)))),
      SimpleValidPrefix (M + 1) Clauses L → (∀ a : Fin M → ZMod 2, pinClause M (m + 1) hm a ∈ L) →
      ∀ bs : List (Fin M → ZMod 2), ∃ R', SimpleValidPrefix (M + 1) Clauses (L ++ R') ∧
        ∀ a ∈ bs, pinClause M m (by omega) a ∈ L ++ R' := fun m hm L hLv hLall bs => by
    induction bs with
    | nil => exact ⟨[], by simpa using hLv, fun _ h => by simp at h⟩
    | cons a rest ih =>
      obtain ⟨R', hRv, hRmem⟩ := ih; let a0 : Fin M → ZMod 2 := Function.update a ⟨m, by omega⟩ 0; let a1 : Fin M → ZMod 2 := Function.update a ⟨m, by omega⟩ 1
      have himp : sheet (ZMod 2) (pinClause M m (by omega) a) ⊆
          sheet (ZMod 2) (pinClause M (m + 1) hm a0) ∪ sheet (ZMod 2) (pinClause M (m + 1) hm a1) := fun x hx => by
        rw [mem_sheet_pinClause] at hx; rw [Set.mem_union, mem_sheet_pinClause, mem_sheet_pinClause]; rcases zmod2_eq_zero_or_one (x ⟨m, by omega⟩) with h0 | h1
        · left; intro i hik; by_cases him : i.1 < m
          · have hne : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp only [a0, Function.update_of_ne hne]; exact hx i him
          · have heq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega); rw [heq]; simpa [a0] using h0
        · right; intro i hik; by_cases him : i.1 < m
          · have hne : i ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            simp only [a1, Function.update_of_ne hne]; exact hx i him
          · have heq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega); rw [heq]; simpa [a1] using h1
      refine ⟨R' ++ [pinClause M m (by omega) a], ?_, fun b hb => ?_⟩
      · rw [← List.append_assoc]; exact simpleValid_snoc_sem2 hRv
          (List.mem_append_left _ (hLall a0)) (List.mem_append_left _ (hLall a1)) himp
      · rcases List.mem_cons.mp hb with rfl | hbr
        · simp
        · rw [← List.append_assoc]; exact List.mem_append_left _ (hRmem b hbr)
  have hdown : ∀ d : ℕ, d ≤ M → ∃ R, SimpleValidPrefix (M + 1) Clauses (L₁ ++ R) ∧
      ∀ a : Fin M → ZMod 2, pinClause M (M - d) (by omega) a ∈ L₁ ++ R := by
    intro d; induction d with
    | zero => intro _; exact ⟨[], by simpa using hL1v, fun a => by simpa using hL1pins a⟩
    | succ d ih =>
      intro hd; obtain ⟨R, hRv, hRall⟩ := ih (by omega); have hMd : M - d = (M - (d + 1)) + 1 := by omega
      have hRall' : ∀ a : Fin M → ZMod 2, pinClause M ((M - (d + 1)) + 1) (by omega) a ∈ L₁ ++ R := fun a => by rw [← pinClause_eq hMd (by omega) (by omega) a]; exact hRall a
      obtain ⟨R', hR'v, hR'mem⟩ := hstep (M - (d + 1)) (by omega) (L₁ ++ R) hRv hRall' allA; exact ⟨R ++ R', by rwa [← List.append_assoc], fun a => by rw [← List.append_assoc]; exact hR'mem a (hallA a)⟩
  obtain ⟨R, hRv, hRnil⟩ := hdown M le_rfl; have hnil_mem : ([] : List (LinLit (M + 1))) ∈ L₁ ++ R := by have h := hRnil (fun _ => 0); simpa [Nat.sub_self, pinClause] using h
  have hfin_v : SimpleValidPrefix (M + 1) Clauses ((L₁ ++ R) ++ [[]]) := simpleValid_snoc_sem2 hRv hnil_mem hnil_mem (fun _ hx => Or.inl hx)
  let pf : GhostRefutation (M + 1) Clauses :=
    { lines := (L₁ ++ R) ++ [[]]
      valid := fun idx hidx => by
        rcases hfin_v idx hidx with hC | ⟨p, q, hp, hq, hpl, hql, himp⟩
        · exact GhostRefStep.inputClause hC
        · exact GhostRefStep.sem2 p q hp hq hpl hql himp
      refutes := by rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl }
  exact ⟨L₁, R ++ [[]], pf, List.append_assoc L₁ R [[]], hL1pins, hL1only⟩

open Classical in
/-- **`[NON-VACUITY WITNESS A1.4]` Satisfiability of First-Capture Fiber-Confinement Hypotheses (All `t ≥ 1, b ≥ 1`):**
For EVERY `t ≥ 1` and `b ≥ 1`, there exist a Boolean-UNSAT polynomial system `F` over `𝔽₂` in
`n = 4 * t * b + 1` variables, an `𝔽₄`-sound encoding `Clauses`, a valid `GhostRefutation n Clauses`,
and an `𝔽₄`-linear projection `π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin b → F4) × (Fin b → F4))`
simultaneously satisfying `variety (ZMod 2) F = ∅`, `KSoundEncoding F4 F Clauses`, `hsurj_var`,
AND first-capture confinement `hconf`! This certifies inside the Lean kernel that ALL THREE
first-capture seam theorems (`res_xor_f4_q3_seam_cover_ge_20`, `res_xor_f4_tblock_q3_seam_cover_ge`,
`res_xor_f4_tblock_q5_seam_cover_ge`) are **100% non-vacuous**. -/
theorem exists_satisfiable_confined_tblock_seam_refutation {t b : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ b) :
    let n := 4 * (t * b) + 1
    ∃ (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
      (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin b → F4) × (Fin b → F4))),
      variety (ZMod 2) F = ∅ ∧
      (∀ f : Fin t → (Fin b → F4) × (Fin b → F4),
        (∀ i : Fin t, hyperbolicQ F4 b (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) ∧
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 b (π z i) = 0) := by
  intro n; let M := 4 * (t * b); have htb_pos : 0 < t * b := by nlinarith
  have hij_lt : ∀ (i : Fin t) (j : Fin b), i.1 * b + j.1 < t * b := fun i j => by nlinarith [i.isLt, j.isLt]
  let idxRX : Fin t → Fin b → Fin n := fun i j => ⟨i.1 * b + j.1, by have := hij_lt i j; dsimp only [n]; omega⟩; let idxRY : Fin t → Fin b → Fin n := fun i j => ⟨t * b + (i.1 * b + j.1), by have := hij_lt i j; dsimp only [n]; omega⟩
  let idxIX : Fin t → Fin b → Fin n := fun i j => ⟨2 * (t * b) + (i.1 * b + j.1), by have := hij_lt i j; dsimp only [n]; omega⟩
  let idxIY : Fin t → Fin b → Fin n := fun i j => ⟨3 * (t * b) + (i.1 * b + j.1), by have := hij_lt i j; dsimp only [n]; omega⟩; let idxG : Fin n := ⟨M, Nat.lt_succ_self M⟩
  let π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin b → F4) × (Fin b → F4)) :=
    { toFun := fun z i => (fun j => z (idxRX i j) + F4.omega * z (idxIX i j), fun j => z (idxRY i j) + F4.omega * z (idxIY i j))
      map_add' := fun z₁ z₂ => funext fun i => Prod.ext (funext fun j => by dsimp; ring) (funext fun j => by dsimp; ring)
      map_smul' := fun c z => funext fun i => Prod.ext (funext fun j => by dsimp; ring) (funext fun j => by dsimp; ring) }
  let ghostPoly : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X idxG ^ 2 + MvPolynomial.X idxG + 1; let boolPoly : Fin M → MvPolynomial (Fin n) (ZMod 2) := fun k => MvPolynomial.X ⟨k.1, by omega⟩ ^ 2 + MvPolynomial.X ⟨k.1, by omega⟩
  let quadPoly : Fin t → MvPolynomial (Fin n) (ZMod 2) := fun i =>
    ∑ j : Fin b, (MvPolynomial.X (idxRX i j) + MvPolynomial.X idxG * MvPolynomial.X (idxIX i j)) *
      (MvPolynomial.X (idxRY i j) + MvPolynomial.X idxG * MvPolynomial.X (idxIY i j))
  let F : Set (MvPolynomial (Fin n) (ZMod 2)) := {ghostPoly} ∪ Set.range boolPoly ∪ Set.range quadPoly; let Clauses : Set (List (LinLit n)) := { C | ∃ (a : Fin M → ZMod 2) (b0 : ZMod 2), C = pinLit n idxG b0 :: pinClause M M le_rfl a }
  have hunsat : variety (ZMod 2) F = ∅ := by
    ext x; simp only [variety, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]; refine ⟨ghostPoly, Or.inl (Or.inl rfl), ?_⟩
    simp only [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X]; rcases zmod2_eq_zero_or_one (x idxG) with h | h <;> rw [h] <;> decide
  have hsound : KSoundEncoding F4 F Clauses := fun C ⟨a, b0, hC⟩ => by
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]; intro hzS hzV
    have hgh : z idxG ^ 2 + z idxG + 1 = 0 := by simpa [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X] using hzV ghostPoly (Or.inl (Or.inl rfl))
    have hzG : z idxG = algebraMap (ZMod 2) F4 b0 := by rw [hC, sheet_cons, Set.mem_inter_iff, Set.mem_ofPred_eq, isFalsified_pinLit] at hzS; exact hzS.1
    rw [hzG] at hgh; rcases zmod2_eq_zero_or_one b0 with rfl | rfl <;> exact absurd hgh (by change (F4.ofZMod2 _) ^ 2 + F4.ofZMod2 _ + 1 ≠ 0; decide)
  have hsurj : ∀ f : Fin t → (Fin b → F4) × (Fin b → F4),
      (∀ i : Fin t, hyperbolicQ F4 b (f i) = 0) → ∃ z ∈ variety F4 F, π z = f := fun f hf => by
    let z : Fin n → F4 := fun k =>
      if h1 : k.1 < t * b then algebraMap (ZMod 2) F4 (f4Re ((f ⟨k.1 / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b t]; exact h1)⟩).1 ⟨k.1 % b, Nat.mod_lt _ hb⟩))
      else if h2 : k.1 < 2 * (t * b) then algebraMap (ZMod 2) F4 (f4Re ((f ⟨(k.1 - t * b) / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b t]; omega)⟩).2 ⟨(k.1 - t * b) % b, Nat.mod_lt _ hb⟩))
      else if h3 : k.1 < 3 * (t * b) then algebraMap (ZMod 2) F4 (f4Im ((f ⟨(k.1 - 2 * (t * b)) / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b t]; omega)⟩).1 ⟨(k.1 - 2 * (t * b)) % b, Nat.mod_lt _ hb⟩))
      else if h4 : k.1 < 4 * (t * b) then algebraMap (ZMod 2) F4 (f4Im ((f ⟨(k.1 - 3 * (t * b)) / b, Nat.div_lt_of_lt_mul (by rw [mul_comm b t]; omega)⟩).2 ⟨(k.1 - 3 * (t * b)) % b, Nat.mod_lt _ hb⟩))
      else F4.omega
    have hdiv : ∀ (i : Fin t) (j : Fin b), (i.1 * b + j.1) / b = i.1 ∧ (i.1 * b + j.1) % b = j.1 := fun i j =>
      ⟨by rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, add_zero],
       by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]⟩
    have hfin2 : ∀ (g : Fin t → Fin b → F4) (a c : Fin t) (u v : Fin b), a.1 = c.1 → u.1 = v.1 → g a u = g c v :=
      fun _ _ _ _ _ hac huv => by rw [Fin.ext hac, Fin.ext huv]
    have hzRX : ∀ i j, z (idxRX i j) = algebraMap (ZMod 2) F4 (f4Re ((f i).1 j)) := fun i j => by
      have hlt : i.1 * b + j.1 < t * b := hij_lt i j; simp only [z, idxRX, hlt, ↓reduceDIte]
      exact hfin2 (fun i' j' => algebraMap (ZMod 2) F4 (f4Re ((f i').1 j'))) _ i _ j (hdiv i j).1 (hdiv i j).2
    have hzRY : ∀ i j, z (idxRY i j) = algebraMap (ZMod 2) F4 (f4Re ((f i).2 j)) := fun i j => by
      have hlt := hij_lt i j; have h1 : ¬ (t * b + (i.1 * b + j.1) < t * b) := by omega
      have h2 : t * b + (i.1 * b + j.1) < 2 * (t * b) := by omega
      simp only [z, idxRY, h1, h2, ↓reduceDIte]
      refine hfin2 (fun i' j' => algebraMap (ZMod 2) F4 (f4Re ((f i').2 j'))) _ i _ j ?_ ?_
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).1
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).2
    have hzIX : ∀ i j, z (idxIX i j) = algebraMap (ZMod 2) F4 (f4Im ((f i).1 j)) := fun i j => by
      have hlt := hij_lt i j; have h1 : ¬ (2 * (t * b) + (i.1 * b + j.1) < t * b) := by omega
      have h2 : ¬ (2 * (t * b) + (i.1 * b + j.1) < 2 * (t * b)) := by omega
      have h3 : 2 * (t * b) + (i.1 * b + j.1) < 3 * (t * b) := by omega
      simp only [z, idxIX, h1, h2, h3, ↓reduceDIte]
      refine hfin2 (fun i' j' => algebraMap (ZMod 2) F4 (f4Im ((f i').1 j'))) _ i _ j ?_ ?_
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).1
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).2
    have hzIY : ∀ i j, z (idxIY i j) = algebraMap (ZMod 2) F4 (f4Im ((f i).2 j)) := fun i j => by
      have hlt := hij_lt i j; have h1 : ¬ (3 * (t * b) + (i.1 * b + j.1) < t * b) := by omega
      have h2 : ¬ (3 * (t * b) + (i.1 * b + j.1) < 2 * (t * b)) := by omega
      have h3 : ¬ (3 * (t * b) + (i.1 * b + j.1) < 3 * (t * b)) := by omega
      have h4 : 3 * (t * b) + (i.1 * b + j.1) < 4 * (t * b) := by omega
      simp only [z, idxIY, h1, h2, h3, h4, ↓reduceDIte]
      refine hfin2 (fun i' j' => algebraMap (ZMod 2) F4 (f4Im ((f i').2 j'))) _ i _ j ?_ ?_
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).1
      · dsimp; rw [Nat.add_sub_cancel_left]; exact (hdiv i j).2
    have hzG : z idxG = F4.omega := by
      have h1 : ¬ (M < t * b) := by dsimp only [M]; omega
      have h2 : ¬ (M < 2 * (t * b)) := by dsimp only [M]; omega
      have h3 : ¬ (M < 3 * (t * b)) := by dsimp only [M]; omega
      have h4 : ¬ (M < 4 * (t * b)) := by dsimp only [M]; omega
      simp only [z, idxG, h1, h2, h3, h4, ↓reduceDIte]
    have hπz : π z = f := funext fun i => Prod.ext
      (funext fun j => by simp only [π, LinearMap.coe_mk, AddHom.coe_mk, hzRX, hzIX, f4_re_im])
      (funext fun j => by simp only [π, LinearMap.coe_mk, AddHom.coe_mk, hzRY, hzIY, f4_re_im])
    refine ⟨z, fun p hp => ?_, hπz⟩
    rcases hp with (rfl | ⟨k, rfl⟩) | ⟨i, rfl⟩
    · simp only [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X, hzG]; exact F4.omega_sq_add_omega_add_one
    · simp only [boolPoly, map_add, map_pow, MvPolynomial.aeval_X]; rw [f4_bool_iff]; dsimp only [z]; split_ifs with h1 h2 h3 h4
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · have hklt : k.1 < 4 * (t * b) := k.isLt; omega
    · simp only [quadPoly, map_sum, map_mul, map_add, MvPolynomial.aeval_X, hzG, hzRX, hzIX, hzRY, hzIY, f4_re_im]; exact hf i
  obtain ⟨L₁, R, pf, hlines, hL1pins, hL1only⟩ := exists_boolean_pin_refutation M
  have hvar_quad : ∀ z ∈ variety F4 F, ∀ i : Fin t, hyperbolicQ F4 b (π z i) = 0 := fun z hzV i => by
    have hbool : ∀ k : Fin M, z ⟨k.1, by omega⟩ ^ 2 = z ⟨k.1, by omega⟩ := fun k => by
      have hk := hzV (boolPoly k) (Or.inl (Or.inr ⟨k, rfl⟩)); simp only [boolPoly, map_add, map_pow, MvPolynomial.aeval_X] at hk
      cases hzk : z ⟨k.1, by omega⟩ <;> rw [hzk] at hk <;> first | decide | exact absurd hk (by decide)
    have hgh : z idxG ^ 2 + z idxG + 1 = 0 := by simpa [ghostPoly, map_add, map_pow, map_one, MvPolynomial.aeval_X] using hzV ghostPoly (Or.inl (Or.inl rfl))
    have hq : ∑ j : Fin b, (z (idxRX i j) + z idxG * z (idxIX i j)) * (z (idxRY i j) + z idxG * z (idxIY i j)) = 0 := by simpa [quadPoly, map_sum, map_mul, map_add, MvPolynomial.aeval_X] using hzV (quadPoly i) (Or.inr ⟨i, rfl⟩)
    have hg_cases : z idxG = F4.omega ∨ z idxG = F4.omega1 := by
      cases hzg : z idxG <;> rw [hzg] at hgh <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hgh (by decide)
    rcases hg_cases with hω | hω1
    · rw [hω] at hq; exact hq
    · have hsq : (hyperbolicQ F4 b (π z i)) ^ 2 = 0 := by
        change (∑ j : Fin b, (z (idxRX i j) + F4.omega * z (idxIX i j)) * (z (idxRY i j) + F4.omega * z (idxIY i j))) ^ 2 = 0; rw [f4_sq_sum]; rw [hω1] at hq; rw [← hq]; refine Finset.sum_congr rfl fun j _ => ?_
        have hadd : ∀ a c : F4, (a + c) ^ 2 = a ^ 2 + c ^ 2 := fun a c => by cases a <;> cases c <;> decide
        have hωsq : F4.omega ^ 2 = F4.omega1 := by decide
        have hlt := hij_lt i j
        rw [mul_pow, hadd, hadd, mul_pow, mul_pow, hωsq,
          hbool ⟨(idxRX i j).1, by dsimp only [idxRX, M]; omega⟩, hbool ⟨(idxIX i j).1, by dsimp only [idxIX, M]; omega⟩,
          hbool ⟨(idxRY i j).1, by dsimp only [idxRY, M]; omega⟩, hbool ⟨(idxIY i j).1, by dsimp only [idxIY, M]; omega⟩]
      cases hval : hyperbolicQ F4 b (π z i) <;> rw [hval] at hsq <;> first | rfl | exact absurd hsq (by decide)
  refine ⟨F, Clauses, hsound, pf, π, hunsat, hsurj, fun u hfc w hw i => ?_⟩
  obtain ⟨_, hu, z, hzV, hzu, hmin⟩ := hfc
  have hex_a : ∀ k : Fin M, ∃ c : ZMod 2, z ⟨k.1, by omega⟩ = algebraMap (ZMod 2) F4 c := fun k =>
    (f4_bool_iff _).mp (by simpa [boolPoly, map_add, map_pow, MvPolynomial.aeval_X] using hzV (boolPoly k) (Or.inl (Or.inr ⟨k, rfl⟩)))
  choose a ha using hex_a; obtain ⟨j, hjL1, hL1j⟩ := List.mem_iff_getElem.mp (hL1pins a); have hj_lt : j < pf.lines.length := by rw [hlines, List.length_append]; omega
  have hzj : z ∈ sheet F4 pf.lines[j] := by rw [show pf.lines[j] = pinClause M M le_rfl a by simp [hlines, List.getElem_append_left hjL1, hL1j], mem_sheet_pinClause]; exact fun k _ => ha k
  have hu_le : u.1 ≤ j := by by_contra hgt; exact hmin j hj_lt (by omega) hzj
  have huL1 : u.1 < L₁.length := by omega
  have hline_in : pf.lines[u.1] ∈ L₁ := by
    have heq : pf.lines[u.1] = L₁[u.1] := by simp [hlines, List.getElem_append_left huL1]
    rw [heq]; exact List.getElem_mem huL1
  rcases hL1only pf.lines[u.1] hline_in with hC | ⟨a', ha'⟩
  · exfalso; have hdisj := hsound _ hC
    have hmem : z ∈ sheet F4 pf.lines[u.1] ∩ variety F4 F := ⟨hzu, hzV⟩; rw [hdisj] at hmem; exact hmem
  · rw [ha', mem_sheet_pinClause] at hzu hw
    have hπeq : π w = π z := funext fun i' => Prod.ext
      (funext fun j' => by
        have hlt := hij_lt i' j'; simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hw ⟨(idxRX i' j').1, by dsimp only [idxRX, M]; omega⟩ (by dsimp only [idxRX, M]; omega),
          hzu ⟨(idxRX i' j').1, by dsimp only [idxRX, M]; omega⟩ (by dsimp only [idxRX, M]; omega),
          hw ⟨(idxIX i' j').1, by dsimp only [idxIX, M]; omega⟩ (by dsimp only [idxIX, M]; omega),
          hzu ⟨(idxIX i' j').1, by dsimp only [idxIX, M]; omega⟩ (by dsimp only [idxIX, M]; omega)])
      (funext fun j' => by
        have hlt := hij_lt i' j'; simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hw ⟨(idxRY i' j').1, by dsimp only [idxRY, M]; omega⟩ (by dsimp only [idxRY, M]; omega),
          hzu ⟨(idxRY i' j').1, by dsimp only [idxRY, M]; omega⟩ (by dsimp only [idxRY, M]; omega),
          hw ⟨(idxIY i' j').1, by dsimp only [idxIY, M]; omega⟩ (by dsimp only [idxIY, M]; omega),
          hzu ⟨(idxIY i' j').1, by dsimp only [idxIY, M]; omega⟩ (by dsimp only [idxIY, M]; omega)])
    rw [hπeq]; exact hvar_quad z hzV i

open Classical in
/-- **`[NON-VACUITY COROLLARY A1.5]` Direct Satisfiability Witness for `res_xor_f4_q3_seam_cover_ge_20`:**
Instantiates `exists_satisfiable_confined_tblock_seam_refutation` at `t = 1, b = 3` (`n = 13`),
exhibiting an explicit `(F, Clauses, hsound, pf, π)` satisfying EVERY hypothesis of
`res_xor_f4_q3_seam_cover_ge_20` and directly witnessing `20 ≤ first-capture seam steps` on `pf`! -/
theorem exists_satisfiable_confined_q3_seam_refutation :
    ∃ (F : Set (MvPolynomial (Fin 13) (ZMod 2))) (Clauses : Set (List (LinLit 13)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation 13 Clauses)
      (π : (Fin 13 → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4))),
      variety (ZMod 2) F = ∅ ∧
      (∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 → ∃ z ∈ variety F4 F, π z = p) ∧
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0) ∧
      20 ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card := by
  obtain ⟨F, Clauses, hsound, pf, π₁, hunsat, hsurj₁, hconf₁⟩ := exists_satisfiable_confined_tblock_seam_refutation (t := 1) (b := 3) le_rfl (by omega)
  let π : (Fin 13 → F4) →ₗ[F4] ((Fin 3 → F4) × (Fin 3 → F4)) := { toFun := fun z => π₁ z 0, map_add' := fun a b => by simp [map_add], map_smul' := fun c a => by simp [map_smul] }
  have hsurj : ∀ p : (Fin 3 → F4) × (Fin 3 → F4), hyperbolicQ F4 3 p = 0 → ∃ z ∈ variety F4 F, π z = p := fun p hp => by obtain ⟨z, hzV, hπz⟩ := hsurj₁ (fun _ => p) (fun _ => hp); exact ⟨z, hzV, congrFun hπz 0⟩
  have hconf : ∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
      ∀ z ∈ sheet F4 pf.lines[u.1], hyperbolicQ F4 3 (π z) = 0 := fun u hfc z hz => hconf₁ u hfc z hz 0
  exact ⟨F, Clauses, hsound, pf, π, hunsat, hsurj, hconf,
    res_xor_f4_q3_seam_cover_ge_20 F Clauses hsound pf π hsurj hconf⟩

/-! ### 2.2 Unconditional Rectangular `X * Yᵀ` `𝔽₄`-Sound `Res(⊕)` Lower Bounds -/

/-- Linear equivalence identifying `Fin (2 * m * b) → K` with
`Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K`. -/
def vecToMatPairEquiv (K : Type*) [Field K] (m b : ℕ) :
    (Fin (2 * m * b) → K) ≃ₗ[K] (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) where
  toFun z :=
    (Matrix.of fun i j => z ⟨i.1 * b + j.1, by nlinarith [i.isLt, j.isLt]⟩,
     Matrix.of fun i j => z ⟨m * b + (i.1 * b + j.1), by nlinarith [i.isLt, j.isLt]⟩)
  invFun p k :=
    if h : k.1 < m * b then
      p.1 ⟨k.1 / b, Nat.div_lt_of_lt_mul (by nlinarith)⟩
          ⟨k.1 % b, Nat.mod_lt _ (by
            by_contra hb0; push Not at hb0
            have hb : b = 0 := by omega
            subst hb; simp at h)⟩
    else
      p.2 ⟨(k.1 - m * b) / b, Nat.div_lt_of_lt_mul (by
            have hk := k.isLt; have h2 : 2 * m * b = m * b + m * b := by ring
            have : k.1 - m * b < m * b := by omega
            nlinarith)⟩
          ⟨(k.1 - m * b) % b, Nat.mod_lt _ (by
            by_contra hb0; push Not at hb0
            have hb : b = 0 := by omega
            subst hb; have hk := k.isLt; simp at hk)⟩
  left_inv z := by
    funext k
    by_cases h : k.1 < m * b
    · have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by subst hb0; simp at h
      simp only [h, ↓reduceDIte, Matrix.of_apply]
      congr 1; apply Fin.ext; dsimp
      rw [mul_comm (k.1 / b) b, Nat.div_add_mod]
    · have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by
        subst hb0; have hk := k.isLt; simp at hk
      simp only [h, ↓reduceDIte, Matrix.of_apply]
      congr 1; apply Fin.ext; dsimp
      rw [mul_comm ((k.1 - m * b) / b) b, Nat.div_add_mod]; omega
  right_inv p := by
    apply Prod.ext <;> ext i j
    · have hlt : i.1 * b + j.1 < m * b := by nlinarith [i.isLt, j.isLt]
      have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le j.1) j.isLt
      simp only [hlt, ↓reduceDIte, Matrix.of_apply]
      have hdiv : (i.1 * b + j.1) / b = i.1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (i.1 * b + j.1) % b = j.1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      exact congrArg₂ p.1 (Fin.ext hdiv) (Fin.ext hmod)
    · have hge : ¬ (m * b + (i.1 * b + j.1) < m * b) := by omega
      have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le j.1) j.isLt
      simp only [hge, ↓reduceDIte, Matrix.of_apply, Nat.add_sub_cancel_left]
      have hdiv : (i.1 * b + j.1) / b = i.1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (i.1 * b + j.1) % b = j.1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      exact congrArg₂ p.2 (Fin.ext hdiv) (Fin.ext hmod)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit Boolean-UNSAT polynomial system lifted by rectangular matrix multiplication `X * Yᵀ`:
`F_rect(m, b) = { ((X * Yᵀ)_{0, 0})² + (X * Yᵀ)_{0, 0} + 1 }`.
Over `𝔽₂` it has NO roots (`V_{𝔽₂} = ∅`); over `𝔽₄` its variety contains the entire matrix-product
fiber `{(X, Y) ∈ (𝔽₄^{m×b})² | X * Yᵀ = ω · E_{0,0}}`! -/
noncomputable def rectMatmulUnsatPoly {m b : ℕ} (hm : 1 ≤ m) :
    MvPolynomial (Fin (2 * m * b)) (ZMod 2) :=
  let prod00 : MvPolynomial (Fin (2 * m * b)) (ZMod 2) :=
    ∑ j : Fin b,
      MvPolynomial.X ⟨0 * b + j.1, by nlinarith [j.isLt, hm]⟩ *
      MvPolynomial.X ⟨m * b + (0 * b + j.1), by nlinarith [j.isLt, hm]⟩
  prod00 ^ 2 + prod00 + 1

lemma rectMatmulUnsatPoly_bool_unsat {m b : ℕ} (hm : 1 ≤ m) :
    variety (ZMod 2) {rectMatmulUnsatPoly (b := b) hm} = ∅ := by
  ext x
  simp only [variety, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
    Set.mem_empty_iff_false, iff_false, rectMatmulUnsatPoly, map_add, map_pow, map_one]
  set v := MvPolynomial.aeval x (∑ j : Fin b,
    (MvPolynomial.X ⟨0 * b + j.1, by nlinarith [j.isLt, hm]⟩ : MvPolynomial (Fin (2 * m * b)) (ZMod 2)) *
    MvPolynomial.X ⟨m * b + (0 * b + j.1), by nlinarith [j.isLt, hm]⟩)
  rcases zmod2_eq_zero_or_one v with h | h <;> rw [h] <;> decide

lemma rectMatmulUnsatPoly_f4_contains_fiber {m b : ℕ} (hm : 1 ≤ m)
    (T : Matrix (Fin m) (Fin m) F4) (hT00 : T ⟨0, hm⟩ ⟨0, hm⟩ = F4.omega)
    (z : Fin (2 * m * b) → F4)
    (hprod : (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ = T) :
    z ∈ variety F4 {rectMatmulUnsatPoly (b := b) hm} := by
  intro f hf; rw [Set.mem_singleton_iff] at hf; subst hf; have h00 := congrFun (congrFun hprod ⟨0, hm⟩) ⟨0, hm⟩; rw [hT00] at h00
  have heval : MvPolynomial.aeval z (∑ j : Fin b,
      (MvPolynomial.X ⟨0 * b + j.1, by nlinarith [j.isLt, hm]⟩ : MvPolynomial (Fin (2 * m * b)) (ZMod 2)) *
      MvPolynomial.X ⟨m * b + (0 * b + j.1), by nlinarith [j.isLt, hm]⟩) = F4.omega := by
    simp only [map_sum, map_mul, MvPolynomial.aeval_X]; exact h00
  simp only [rectMatmulUnsatPoly, map_add, map_pow, map_one, heval]; exact F4.omega_sq_add_omega_add_one

open Classical in
/-- **`[ADVANCE A2.1]` UNCONDITIONAL Rectangular `X * Yᵀ` `𝔽₄`-Sound `Res(⊕)` Clause-Width & Boolean Input-Line Lower Bounds:**
For ALL `2 ≤ m < b`, ANY `𝔽₄`-sound linear-CNF encoding `Clauses` of `rectMatmulUnsatPoly`, and
ANY `Res(⊕)` refutation `pf : GhostRefutation (2 * m * b) Clauses`:
1. Every `𝔽₄`-sound input clause `C ∈ Clauses` with nonempty falsifier sheet has **codimension `≥ b - m + 2`** and
   **width `C.length ≥ b - m + 2`** (`≥ b` at `m = 2`).
2. Every `Res(⊕)` refutation `pf` MUST contain **at least `2^{b - m + 2}` input-clause line indices**
   (`≥ 2^b` at `m = 2`).
*(Note: this bound follows purely from rectangular avoiding codimension; because `rectMatmulUnsatPoly`
depends only on the zeroth rows `(X * Yᵀ)_{0,0}`, `𝔽₄`-soundness forces every Boolean input sheet to be
monochromatic for the `2b`-bit inner product, where Track 14's monochromatic cube-cover bound gives the
stronger `≥ 3 · 2^{b - 1}`, e.g. `24` at `(3, 4)`.)* -/
theorem res_xor_f4_rect_matmul_unconditional_width_and_count {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m < b)
    (Clauses : Set (List (LinLit (2 * m * b))))
    (hsound : KSoundEncoding F4 {rectMatmulUnsatPoly (b := b) (by omega)} Clauses)
    (pf : GhostRefutation (2 * m * b) Clauses) :
    (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
      b - m + 2 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 2 ≤ C.length) ∧
    2 ^ (b - m + 2) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      pf.lines[u.1] ∈ Clauses).card := by
  classical
  let e := vecToMatPairEquiv F4 m b; let T₀ : Matrix (Fin m) (Fin m) F4 := Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ F4.omega; have hT00 : T₀ ⟨0, by omega⟩ ⟨0, by omega⟩ = F4.omega := by simp [T₀, Matrix.single]
  have hcodim_ge : ∀ C ∈ Clauses, (sheet F4 C).Nonempty →
      b - m + 2 ≤ 2 * m * b - finrank F4 (clauseDir F4 C) ∧ b - m + 2 ≤ C.length := by
    intro C hC ⟨z₀, hz₀⟩; have hcod_ub := (sheet_eq_affine_and_codim_invariance F4 C).2.1
    have hdim_le : finrank F4 (clauseDir F4 C) + (b - m + 2) ≤ 2 * m * b := by
      by_contra hgt; push Not at hgt; have hge : 2 * m * b - (b - m + 1) ≤ finrank F4 ((clauseDir F4 C).map e.toLinearMap) := by rw [LinearEquiv.finrank_map_eq]; omega
      obtain ⟨w, hw, hEq⟩ := matmul_surjective_of_codim_le_b_sub_m_add_one hm hmb (e z₀) ((clauseDir F4 C).map e.toLinearMap) hge T₀
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz_mem : z₀ + v ∈ sheet F4 C := by rw [(sheet_eq_affine_and_codim_invariance F4 C).1 z₀ hz₀]; simpa using hv
      have hz_var : z₀ + v ∈ variety F4 {rectMatmulUnsatPoly (b := b) (by omega)} := by
        refine rectMatmulUnsatPoly_f4_contains_fiber (by omega) T₀ hT00 (z₀ + v) ?_
        simpa [e, map_add] using hEq
      have hdisj := hsound C hC; have : z₀ + v ∈ sheet F4 C ∩ variety F4 {rectMatmulUnsatPoly (b := b) (by omega)} := ⟨hz_mem, hz_var⟩; rw [hdisj] at this; exact this
    have hfin_le : finrank F4 (clauseDir F4 C) ≤ 2 * m * b := by
      calc finrank F4 (clauseDir F4 C) ≤ finrank F4 (Fin (2 * m * b) → F4) := Submodule.finrank_le _
        _ = 2 * m * b := by simp
    exact ⟨by omega, by omega⟩
  refine ⟨hcodim_ge, ?_⟩
  -- Boolean cover count using `refutation_inputClauses_cover_bool` + codimension invariance!
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u => pf.lines[u.1] ∈ Clauses; let S : Fin pf.lines.length → Finset (Fin (2 * m * b) → ZMod 2) := fun u => Finset.univ.filter fun x => x ∈ sheet (ZMod 2) pf.lines[u.1]
  have hcov : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)) ⊆ I.biUnion S := fun x _ => by
    obtain ⟨u, huC, hxu⟩ := refutation_inputClauses_cover_bool pf x
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
  have hcard_le : ∀ u ∈ I, (S u).card * 2 ^ (b - m + 2) ≤ 2 ^ (2 * m * b) := by
    intro u hu; have huC : pf.lines[u.1] ∈ Clauses := (Finset.mem_filter.mp hu).2
    by_cases hne2 : (S u).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne2; have hx₀S : x₀ ∈ sheet (ZMod 2) pf.lines[u.1] := (Finset.mem_filter.mp hx₀).2
      have hne4 : (sheet F4 pf.lines[u.1]).Nonempty := by
        refine ⟨fun i => algebraMap (ZMod 2) F4 (x₀ i), fun l hl => ?_⟩
        have hlx := hx₀S l hl
        change ∑ i, algebraMap (ZMod 2) F4 (l.coeff i) * algebraMap (ZMod 2) F4 (x₀ i) =
          algebraMap (ZMod 2) F4 (l.rhs + 1)
        have h0 : ∑ i, l.coeff i * x₀ i = l.rhs + 1 := by simpa [isFalsified, evalLin] using hlx
        calc ∑ i, algebraMap (ZMod 2) F4 (l.coeff i) * algebraMap (ZMod 2) F4 (x₀ i)
            = algebraMap (ZMod 2) F4 (∑ i, l.coeff i * x₀ i) := by
                rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
          _ = algebraMap (ZMod 2) F4 (l.rhs + 1) := by rw [h0]
      have hcod := (hcodim_ge _ huC hne4).1; have hinv := (sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).2.2
      have hcardS : (S u).card = 2 ^ finrank (ZMod 2) (clauseDir (ZMod 2) pf.lines[u.1]) := by
        have hbij : S u = Finset.univ.image (fun w : clauseDir (ZMod 2) pf.lines[u.1] => x₀ + w.1) := by
          ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; rw [(sheet_eq_affine_and_codim_invariance (ZMod 2) pf.lines[u.1]).1 x₀ hx₀S]
          exact ⟨fun h => ⟨⟨x - x₀, h⟩, add_sub_cancel x₀ x⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (add_left_cancel h)),
          Finset.card_univ]
        simpa [Nat.card_eq_fintype_card, ZMod.card] using
          Module.card_eq_pow_finrank (K := ZMod 2) (V := clauseDir (ZMod 2) pf.lines[u.1])
      rw [hcardS, ← pow_add]
      have hdim_le : finrank (ZMod 2) (clauseDir (ZMod 2) pf.lines[u.1]) + (b - m + 2) ≤ 2 * m * b := by
        have hle : finrank F4 (clauseDir F4 pf.lines[u.1]) ≤ 2 * m * b := by
          calc finrank F4 (clauseDir F4 pf.lines[u.1]) ≤ finrank F4 (Fin (2 * m * b) → F4) := Submodule.finrank_le _
            _ = 2 * m * b := by simp
        omega
      exact Nat.pow_le_pow_right (by omega) hdim_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne2]; simp
  have hunion : 2 ^ (2 * m * b) ≤ ∑ u ∈ I, (S u).card := by
    have htot : (Finset.univ : Finset (Fin (2 * m * b) → ZMod 2)).card = 2 ^ (2 * m * b) := by rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
    rw [← htot]; exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hmul : 2 ^ (2 * m * b) * 2 ^ (b - m + 2) ≤ I.card * 2 ^ (2 * m * b) := by
    calc 2 ^ (2 * m * b) * 2 ^ (b - m + 2)
        ≤ (∑ u ∈ I, (S u).card) * 2 ^ (b - m + 2) := Nat.mul_le_mul_right _ hunion
      _ = ∑ u ∈ I, (S u).card * 2 ^ (b - m + 2) := Finset.sum_mul _ _ _
      _ ≤ ∑ _u ∈ I, 2 ^ (2 * m * b) := Finset.sum_le_sum hcard_le
      _ = I.card * 2 ^ (2 * m * b) := by simp
  rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-- **`[ADVANCE A2.2]` Exponential `≥ 4^{b - m + 2}` (and `m = 2` `≥ 4^b`) `𝔽₄`-Domain Clause-Cover Lower Bound:**
Over `𝔽₄`, ANY finite family of `𝔽₂`-defined linear clauses `C α` where each clause avoids at least
one (possibly clause-dependent!) target matrix `T_α ∈ Mat_{m×m}(𝔽₄)` of `X * Yᵀ` and whose `𝔽₄`-sheets
cover `(𝔽₄^{m×b})²` has cardinality **at least `4^{b - m + 2}`** for ALL `2 ≤ m < b` (`≥ 4^b` for
`m = 2, b ≥ 3`). *(Note: `minAvoidCodim(2, b, F4) = b` is exact for individual avoiding sheets, whereas
for `𝔽₂`-defined clauses covering `(𝔽₄^{2×b})²`, equality `= 4^b` is impossible since `4^b` disjoint
codim-`b` `𝔽₂`-defined sheets would need `4^b · 2^{3b} = 2^{5b} > 2^{4b}` Boolean points.)* -/
theorem res_xor_f4_rect_matmul_f4_cover_ge_four_pow {m b : ℕ}
    (hm : 2 ≤ m) (hmb : m < b)
    {ι : Type*} (I : Finset ι)
    (C : ι → List (LinLit (2 * m * b)))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
      ∀ z ∈ sheet F4 (C α),
        (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ ≠ T)
    (hcover : ∀ z : Fin (2 * m * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) :
    4 ^ (b - m + 2) ≤ I.card := by
  classical
  let e := vecToMatPairEquiv F4 m b; let I' := I.filter fun α => (sheet F4 (C α)).Nonempty
  have hpick : ∀ α : ι, ∃ z₀ : Fin (2 * m * b) → F4, α ∈ I' → z₀ ∈ sheet F4 (C α) := fun α => by
    by_cases h : α ∈ I'
    · obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp h).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z₀ hz₀ using hpick
  have hlb := matmul_rect_sheet_cover_lb (K := F4) hm hmb I'
    (fun α => e (z₀ α))
    (fun α => (clauseDir F4 (C α)).map e.toLinearMap)
    (fun α hα => by
      obtain ⟨T, hT⟩ := havoid α (Finset.mem_filter.mp hα).1; refine ⟨T, fun w hw => ?_⟩
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz_mem : z₀ α + v ∈ sheet F4 (C α) := by rw [(sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα)]; simpa using hv
      simpa [e, map_add] using hT (z₀ α + v) hz_mem)
    (fun p => by
      obtain ⟨α, hα, hz⟩ := hcover (e.symm p); have hα' : α ∈ I' := Finset.mem_filter.mpr ⟨hα, ⟨e.symm p, hz⟩⟩; refine ⟨α, hα', ?_⟩
      have hdiff : e.symm p - z₀ α ∈ clauseDir F4 (C α) := ((sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα') (e.symm p)).mp hz; have hmap : p - e (z₀ α) = e (e.symm p - z₀ α) := by rw [map_sub, e.apply_symm_apply]
      rw [hmap]; exact Submodule.mem_map_of_mem hdiff)
  rw [F4.card_eq_four] at hlb; exact hlb.trans (Finset.card_le_card (Finset.filter_subset _ I))

/-- `m = 2` `𝔽₄` specialization: `≥ 4^b` `𝔽₄`-domain clause-cover lower bound paired with exact
individual avoiding codimension witness `minAvoidCodim(2, b, F4) = b`. -/
theorem f4_matmul_m2_exact_threshold {b : ℕ} (hb : 3 ≤ b) :
    (∀ {ι : Type*} (I : Finset ι)
      (C : ι → List (LinLit (2 * 2 * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin 2) (Fin 2) F4,
        ∀ z ∈ sheet F4 (C α),
          (vecToMatPairEquiv F4 2 b z).1 * (vecToMatPairEquiv F4 2 b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * 2 * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ b ≤ I.card) ∧
    (∃ (z₀ : Matrix (Fin 2) (Fin b) F4 × Matrix (Fin 2) (Fin b) F4)
      (W : Submodule F4 (Matrix (Fin 2) (Fin b) F4 × Matrix (Fin 2) (Fin b) F4))
      (T : Matrix (Fin 2) (Fin 2) F4),
      finrank F4 W + b = 2 * 2 * b ∧
      ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) := by
  refine ⟨fun I C hav hcov => ?_, (matmul_m2_rect_exact_min_avoid_codim (K := F4) hb).2⟩
  have h := res_xor_f4_rect_matmul_f4_cover_ge_four_pow (m := 2) (b := b) (le_refl 2) (by omega) I C hav hcov; rwa [show b - 2 + 2 = b by omega] at h

/-! ### 2.3 Direct-Sum / Tensorized `t`-Block `∏_{i=1}^t Q_b⁻¹(0)` `[ADVANCE]` & Submultiplicativity `[WALL]` -/

/-- **`[ADVANCE A3.1]` Coupled-Product Decoupling Theorem:**
For ANY field `K`, ANY family of sets `S : Fin t → Set V`, and ANY (arbitrarily coupled!) affine
subspace `z₀ + W ⊆ {f : Fin t → V | ∀ i, f i ∈ S i}`, every projection `z₀ i + W_i` lies inside
`S i` AND `z₀ + W ⊆ ∏_{i : Fin t} (z₀ i + W_i)`. Thus coupled affine subspaces give ZERO advantage
over uncoupled product boxes on direct-product varieties! -/
theorem affine_sheet_in_prod_decouples {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {t : ℕ} (S : Fin t → Set V)
    (z₀ : Fin t → V) (W : Submodule K (Fin t → V))
    (hin : ∀ w ∈ W, ∀ i : Fin t, z₀ i + w i ∈ S i) :
    let Wi : Fin t → Submodule K V := fun i => W.map (LinearMap.proj i)
    (∀ i : Fin t, ∀ v ∈ Wi i, z₀ i + v ∈ S i) ∧
    (∀ f : Fin t → V, f - z₀ ∈ W → ∀ i : Fin t, f i - z₀ i ∈ Wi i) := by
  intro Wi; refine ⟨fun i v hv => ?_, fun f hf i => ?_⟩
  · rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩; exact hin w hw i
  · exact Submodule.mem_map.mpr ⟨f - z₀, hf, rfl⟩

/-- **`[ADVANCE A3.2]` Exponential `t`-Block Tensorized Hyperbolic Cover Lower Bound Over Every `𝔽_q` (`q ≥ 3`):**
For EVERY finite field `K` (`q = |K| ≥ 3`), EVERY `b ≥ 1`, and EVERY `t ≥ 1`:
1. If single-block affine covers of `Q_b⁻¹(0)` satisfy `L ≤ |I|`, then ANY (possibly coupled!)
   affine-sheet cover of `(Q_b⁻¹(0))^t` has size **at least `L · (q^{b - 1} + 1)^{t - 1}`**!
2. In particular, `cover((Q_3⁻¹(0))^t, 𝔽_q) ≥ (q² + q) · (q² + 1)^{t - 1}` (`≥ 20 · 17^{t - 1}` over `𝔽₄`!). -/
theorem hyperbolic_prod_cover_lb_general {K : Type*} [Field K] [Fintype K]
    (hK3 : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1) {b : ℕ} (hb : 1 ≤ b)
    {L : ℕ} {ι : Type*}
    (hsingle : ∀ (I : Finset ι)
      (z : ι → (Fin b → K) × (Fin b → K))
      (W : ι → Submodule K ((Fin b → K) × (Fin b → K))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K b (z α + w) = 0) →
      (∀ p : (Fin b → K) × (Fin b → K), hyperbolicQ K b p = 0 →
        ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      L ≤ I.card) :
    ∀ t : ℕ, 1 ≤ t →
      ∀ (I : Finset ι)
        (z : ι → Fin t → (Fin b → K) × (Fin b → K))
        (W : ι → Submodule K (Fin t → (Fin b → K) × (Fin b → K))),
        (∀ α ∈ I, ∀ w ∈ W α, ∀ i : Fin t, hyperbolicQ K b (z α i + w i) = 0) →
        (∀ f : Fin t → (Fin b → K) × (Fin b → K),
          (∀ i : Fin t, hyperbolicQ K b (f i) = 0) →
          ∃ α ∈ I, f - z α ∈ W α) →
        L * (Fintype.card K ^ (b - 1) + 1) ^ (t - 1) ≤ I.card := by
  classical
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos; have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hF0_nz_card : (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) =>
      hyperbolicQ K b p = 0 ∧ p ≠ 0).card = (q ^ (b - 1) + 1) * (q ^ b - 1) := by
    have hF0 := hyperbolic_fiber0_card_general (K := K) hb
    have h0_mem : (0 : (Fin b → K) × (Fin b → K)) ∈
        Finset.univ.filter (fun p : (Fin b → K) × (Fin b → K) => hyperbolicQ K b p = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) =>
        hyperbolicQ K b p = 0 ∧ p ≠ 0) =
        (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => hyperbolicQ K b p = 0).erase 0 := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0]
    have hqb : q ^ b = q ^ (b - 1) * q := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
    have h1 : 1 ≤ q ^ b := Nat.one_le_pow b q hq_pos
    have h2 : 1 ≤ q ^ (b - 1) * (q ^ b + q - 1) := by
      have h3 : 1 ≤ q ^ (b - 1) := Nat.one_le_pow _ q hq_pos; have h4 : 1 ≤ q ^ b + q - 1 := by omega
      exact Nat.mul_pos h3 h4
    have hZ : ((q ^ (b - 1) * (q ^ b + q - 1) - 1 : ℕ) : ℤ) =
        (((q ^ (b - 1) + 1) * (q ^ b - 1) : ℕ) : ℤ) := by
      simp only [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1, Nat.cast_one]
      have hsubq : ((q ^ b + q - 1 : ℕ) : ℤ) = (q ^ b : ℤ) + (q : ℤ) - 1 := by
        have : 1 ≤ q ^ b + q := by omega
        rw [Nat.cast_sub this]; push_cast; ring
      rw [hsubq]; have hqbZ : ((q ^ b : ℕ) : ℤ) = ((q ^ (b - 1) : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hqb
      push_cast at hqbZ ⊢; nlinarith
    exact_mod_cast hZ
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ I z W hin hcov
    cases t with
    | zero =>
      -- Base `t = 1`: identify `Fin 1 → V` with `V` and invoke `hsingle`!
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]; let ev0 : (Fin 1 → (Fin b → K) × (Fin b → K)) →ₗ[K] ((Fin b → K) × (Fin b → K)) := LinearMap.proj 0; refine hsingle I (fun α => z α 0) (fun α => (W α).map ev0) ?_ ?_
      · intro α hα w hw; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; exact hin α hα v hv 0
      · intro p hp; obtain ⟨α, hα, hmem⟩ := hcov (fun _ => p) (fun _ => hp); exact ⟨α, hα, Submodule.mem_map.mpr ⟨(fun _ => p) - z α, hmem, rfl⟩⟩
    | succ t' =>
      -- Induction step `t' + 2 = 1 + (t' + 1)`: slice double counting over `p ∈ Q_b⁻¹(0) \ {0}`!
      let Fnz : Finset ((Fin b → K) × (Fin b → K)) := Finset.univ.filter fun p => hyperbolicQ K b p = 0 ∧ p ≠ 0
      -- Decouple each sheet `α ∈ I` on block `0` and lift to a linear `b`-subspace `W0 α`!
      let W0_proj : ι → Submodule K ((Fin b → K) × (Fin b → K)) := fun α => (W α).map (LinearMap.proj 0)
      have h0_in : ∀ α ∈ I, ∀ w ∈ W0_proj α, hyperbolicQ K b (z α 0 + w) = 0 := fun α hα w hw => by rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; exact hin α hα v hv 0
      have hlift0 : ∀ α : ι, ∃ W0 : Submodule K ((Fin b → K) × (Fin b → K)),
          α ∈ I → finrank K W0 = b ∧
            (∀ p ∈ affineSheetSet (z α 0) (W0_proj α), p ∈ W0) ∧
            (∀ w ∈ W0, hyperbolicQ K b w = 0) := fun α => by
        by_cases hα : α ∈ I
        · obtain ⟨W0, hd, hsub, hQ⟩ :=
            hyperbolic_affine_sheet_lifts_to_linear hK3 (z α 0) (W0_proj α) (h0_in α hα)
          exact ⟨W0, fun _ => ⟨hd, hsub, hQ⟩⟩
        · exact ⟨⊥, fun h => absurd h hα⟩
      choose W0 hW0 using hlift0
      -- For every `p ∈ Fnz`, the slice `I_p := {α ∈ I | p ∈ W0 α}` covers `(Q_b⁻¹(0))^{t' + 1}`!
      have hslice_lb : ∀ p ∈ Fnz,
          L * (q ^ (b - 1) + 1) ^ t' ≤ (I.filter fun α => p ∈ W0 α).card := by
        intro p hp; have hpQ : hyperbolicQ K b p = 0 := (Finset.mem_filter.mp hp).2.1
        let tailMap : (Fin (t' + 2) → (Fin b → K) × (Fin b → K)) →ₗ[K]
            (Fin (t' + 1) → (Fin b → K) × (Fin b → K)) :=
          { toFun := fun f i => f i.succ
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        refine ih (by omega) (I.filter fun α => p ∈ W0 α)
          (fun α i => z α i.succ)
          (fun α => (W α).map tailMap) ?_ ?_
        · intro α hα w hw i; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; exact hin α (Finset.mem_filter.mp hα).1 v hv i.succ
        · intro f hf; let fExt : Fin (t' + 2) → (Fin b → K) × (Fin b → K) := Fin.cons p f; have hfExt : ∀ i : Fin (t' + 2), hyperbolicQ K b (fExt i) = 0 := Fin.cases hpQ hf; obtain ⟨α, hαI, hmem⟩ := hcov fExt hfExt
          have hp_in_aff : p ∈ affineSheetSet (z α 0) (W0_proj α) := by change p - z α 0 ∈ (W α).map (LinearMap.proj 0); exact Submodule.mem_map.mpr ⟨fExt - z α, hmem, rfl⟩
          have hp_in_W0 : p ∈ W0 α := (hW0 α hαI).2.1 p hp_in_aff; refine ⟨α, Finset.mem_filter.mpr ⟨hαI, hp_in_W0⟩, ?_⟩
          exact Submodule.mem_map.mpr ⟨fExt - z α, hmem, funext fun i => rfl⟩
      -- Each `W0 α` (`α ∈ I`) has `≤ q^b - 1` nonzero points!
      have hsheet_ub : ∀ α ∈ I, (Fnz.filter fun p => p ∈ W0 α).card ≤ q ^ b - 1 := by
        intro α hα; have hW0_dim : finrank K (W0 α) = b := (hW0 α hα).1
        have hsub : (Fnz.filter fun p => p ∈ W0 α) ⊆
            (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ W0 α).erase 0 := by
          intro p hp; rw [Finset.mem_filter] at hp
          exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp.1).2.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
        have h0_in_W0 : (0 : (Fin b → K) × (Fin b → K)) ∈
            Finset.univ.filter (fun p : (Fin b → K) × (Fin b → K) => p ∈ W0 α) := by
          simp
        calc (Fnz.filter fun p => p ∈ W0 α).card
            ≤ ((Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ W0 α).erase 0).card :=
              Finset.card_le_card hsub
          _ = (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ W0 α).card - 1 :=
              Finset.card_erase_of_mem h0_in_W0
          _ = Fintype.card (W0 α) - 1 := by rw [Fintype.card_subtype]
          _ = q ^ b - 1 := by rw [Module.card_eq_pow_finrank (K := K) (V := W0 α), hW0_dim]
      -- Double count incidences `{(p, α) ∈ Fnz × I | p ∈ W0 α}`!
      have hdc : ∑ p ∈ Fnz, (I.filter fun α => p ∈ W0 α).card =
          ∑ α ∈ I, (Fnz.filter fun p => p ∈ W0 α).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      have hmul : (q ^ (b - 1) + 1) * (q ^ b - 1) * (L * (q ^ (b - 1) + 1) ^ t') ≤
          I.card * (q ^ b - 1) := by
        calc (q ^ (b - 1) + 1) * (q ^ b - 1) * (L * (q ^ (b - 1) + 1) ^ t')
            = Fnz.card * (L * (q ^ (b - 1) + 1) ^ t') := by rw [hF0_nz_card]
          _ = ∑ _p ∈ Fnz, (L * (q ^ (b - 1) + 1) ^ t') := by simp
          _ ≤ ∑ p ∈ Fnz, (I.filter fun α => p ∈ W0 α).card := Finset.sum_le_sum hslice_lb
          _ = ∑ α ∈ I, (Fnz.filter fun p => p ∈ W0 α).card := hdc
          _ ≤ ∑ _α ∈ I, (q ^ b - 1) := Finset.sum_le_sum hsheet_ub
          _ = I.card * (q ^ b - 1) := by simp
      have hpos : 0 < q ^ b - 1 := by
        have hqb2 : 2 ≤ q ^ b := by
          calc 2 ≤ q := hq2
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ b := Nat.pow_le_pow_right hq_pos hb
        omega
      have hmul' : L * (q ^ (b - 1) + 1) ^ (t' + 1) * (q ^ b - 1) ≤ I.card * (q ^ b - 1) := by
        have hrew : L * (q ^ (b - 1) + 1) ^ (t' + 1) * (q ^ b - 1) =
            (q ^ (b - 1) + 1) * (q ^ b - 1) * (L * (q ^ (b - 1) + 1) ^ t') := by
          rw [pow_succ]; ring
        rw [hrew]; exact hmul
      exact Nat.le_of_mul_le_mul_right hmul' hpos

open Classical in
/-- **`[ADVANCE A3.3]` Exponential `20 · 17^{t - 1}` `𝔽₄` Direct-Sum `Q_3` First-Capture `Res(⊕)` Seam Lower Bound:**
For EVERY `t ≥ 1`, any `𝔽₄`-sound `Res(⊕)` refutation whose projected variety contains `(Q_3⁻¹(0))^t`
and whose **first-capture variety seam steps** (`IsFirstCaptureSeamStep`) project wholly inside
`(Q_3⁻¹(0))^t` has **at least `20 · 17^{t - 1}` distinct first-capture seam steps**!
(Non-vacuity is certified inside Lean by `exists_satisfiable_confined_tblock_seam_refutation`.) -/
theorem res_xor_f4_tblock_q3_seam_cover_ge {t n : ℕ} (ht : 1 ≤ t)
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (Clauses : Set (List (LinLit n)))
    (hsound : KSoundEncoding F4 F Clauses)
    (pf : GhostRefutation n Clauses)
    (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 3 → F4) × (Fin 3 → F4)))
    (hsurj_var : ∀ f : Fin t → (Fin 3 → F4) × (Fin 3 → F4),
      (∀ i : Fin t, hyperbolicQ F4 3 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f)
    (hconf : ∀ u : Fin pf.lines.length,
      IsFirstCaptureSeamStep F4 F pf.lines u.1 →
      ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 3 (π z i) = 0) :
    20 * 17 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      IsFirstCaptureSeamStep F4 F pf.lines u.1).card := by
  classical
  have hF4_3 : ∃ lam : F4, lam ≠ 0 ∧ lam ≠ 1 := ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin n → F4,
      u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick
  have hlb := hyperbolic_prod_cover_lb_general (K := F4) hF4_3 (b := 3) (by omega) (L := 20)
    f4_hyperbolic_b3_exact_cover_20.1 t ht I
    (fun u => π (z₀ u)) (fun u => (clauseDir F4 pf.lines[u.1]).map π)
    (fun u hu w hw i => by
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz₀_mem := hz₀ u hu; have hzv : z₀ u + v ∈ sheet F4 pf.lines[u.1] := by rw [(sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).1 (z₀ u) hz₀_mem]; simpa using hv
      rw [show π (z₀ u) i + π v i = π (z₀ u + v) i by simp [map_add]]
      exact hconf u (Finset.mem_filter.mp hu).2 (z₀ u + v) hzv i)
    (fun f hf => by
      obtain ⟨z, hzV, rfl⟩ := hsurj_var f hf; obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z hzV; let uFin : Fin pf.lines.length := ⟨u, hu⟩
      have huI : uFin ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p₀, q₀, hbin⟩, hu, z, hzV, hleak.1.2, hmin⟩⟩; refine ⟨uFin, huI, ?_⟩
      have hdiff : z - z₀ uFin ∈ clauseDir F4 pf.lines[uFin.1] := ((sheet_eq_affine_and_codim_invariance F4 pf.lines[uFin.1]).1 (z₀ uFin) (hz₀ uFin huI) z).mp hleak.1.2
      rw [← map_sub]; exact Submodule.mem_map_of_mem hdiff)
  have h17 : Fintype.card F4 ^ (3 - 1) + 1 = 17 := by rw [F4.card_eq_four]; norm_num
  rwa [h17] at hlb

/-! #### Part 2.3B `[WALL A3.4]`: Strict Submultiplicativity of `cover(Q_3⁻¹(0) × Q_3⁻¹(0), 𝔽₂)` (`33 < 36 = 6²`) -/

/-- Plücker `4 × 4` skew matrix `A(x, y)` over `𝔽₂` (plane-star annihilator). -/
private def pluckerMatA (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of
    ![![0,     z.1 0, z.1 1, z.1 2],
      ![z.1 0, 0,     z.2 2, z.2 1],
      ![z.1 1, z.2 2, 0,     z.2 0],
      ![z.1 2, z.2 1, z.2 0, 0    ]]

/-- Dual Plücker `4 × 4` skew matrix `A*(x, y)` over `𝔽₂` (point-star annihilator). -/
private def pluckerMatAStar (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of
    ![![0,     z.2 0, z.2 1, z.2 2],
      ![z.2 0, 0,     z.1 2, z.1 1],
      ![z.2 1, z.1 2, 0,     z.1 0],
      ![z.2 2, z.1 1, z.1 0, 0    ]]

private lemma pluckerMatA_mul_AStar (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    pluckerMatA z * pluckerMatAStar z = hyperbolicQ (ZMod 2) 3 z • (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, pluckerMatA, pluckerMatAStar, hyperbolicQ, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;> simp [h2]

private lemma pluckerMatAStar_mul_A (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    pluckerMatAStar z * pluckerMatA z = hyperbolicQ (ZMod 2) 3 z • (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, pluckerMatA, pluckerMatAStar, hyperbolicQ, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;> simp [h2]

/-- Decode a 4-bit integer `k ∈ 1..15` to a nonzero vector in `Fin 4 → ZMod 2`. -/
private def natToVec4 (k : ℕ) : Fin 4 → ZMod 2 :=
  fun i => if ((k >>> i.1) &&& 1) = 1 then 1 else 0

private lemma natToVec4_ne_zero {k : ℕ} (hk1 : 1 ≤ k) (hk15 : k ≤ 15) : natToVec4 k ≠ 0 := by
  intro h0; have hcheck : ∀ n : Fin 16, 1 ≤ n.1 → ∃ i : Fin 4, natToVec4 n.1 i ≠ 0 := by decide
  obtain ⟨i, hi⟩ := hcheck ⟨k, by omega⟩ hk1; exact hi (congrFun h0 i)

/-- The 30 linear 3-subspaces (15 point-stars `0..14` + 15 plane-stars `15..29`) inside `Q_3⁻¹(0) ⊆ 𝔽₂⁶`. -/
private def pg32StarSub (s : Fin 30) : Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) where
  carrier := { z | if s.1 < 15 then (pluckerMatAStar z).mulVec (natToVec4 (s.1 + 1)) = 0
                   else (pluckerMatA z).mulVec (natToVec4 (s.1 - 15 + 1)) = 0 }
  zero_mem' := by
    change (if s.1 < 15 then _ else _)
    split_ifs <;> (ext i; fin_cases i <;> simp [pluckerMatA, pluckerMatAStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four])
  add_mem' {a b} ha hb := by
    have hA : pluckerMatA (a + b) = pluckerMatA a + pluckerMatA b := by
      ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp [pluckerMatA]
    have hAs : pluckerMatAStar (a + b) = pluckerMatAStar a + pluckerMatAStar b := by
      ext i j; rw [Matrix.add_apply]; fin_cases i <;> fin_cases j <;> simp [pluckerMatAStar]
    change (if s.1 < 15 then _ else _) at ha hb ⊢
    split_ifs at ha hb ⊢
    · rw [hAs, Matrix.add_mulVec, ha, hb, add_zero]
    · rw [hA, Matrix.add_mulVec, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    have hA : pluckerMatA (c • a) = c • pluckerMatA a := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [pluckerMatA]
    have hAs : pluckerMatAStar (c • a) = c • pluckerMatAStar a := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [pluckerMatAStar]
    change (if s.1 < 15 then _ else _) at ha ⊢
    split_ifs at ha ⊢
    · rw [hAs, Matrix.smul_mulVec, ha, smul_zero]
    · rw [hA, Matrix.smul_mulVec, ha, smul_zero]

private lemma pg32StarSub_in_Q3 (s : Fin 30) (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
    (hz : z ∈ pg32StarSub s) : hyperbolicQ (ZMod 2) 3 z = 0 := by
  change (if s.1 < 15 then _ else _) at hz; split_ifs at hz with hs
  · have hmul := congrArg (pluckerMatA z).mulVec hz
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, pluckerMatA_mul_AStar,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (natToVec4_ne_zero (by omega) (by omega))
  · have hmul := congrArg (pluckerMatAStar z).mulVec hz
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, pluckerMatAStar_mul_A,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right (natToVec4_ne_zero (by omega) (by omega))

/-- Explicit 33-element list of `(s₁, s₂) ∈ Fin 30 × Fin 30` product stars covering ALL `1,296` points
of `Q_3⁻¹(0) × Q_3⁻¹(0)` over `𝔽₂` (`33 < 36 = 6²`). -/
private def pg32SqCover33 : Array (Fin 30 × Fin 30) :=
  #[(8,20),(27,18),(13,25),(2,25),(5,18),(7,24),(19,18),(14,11),(10,19),(0,22),
    (26,14),(5,19),(26,18),(16,12),(19,6),(1,11),(25,11),(4,24),(28,13),(10,11),
    (16,11),(14,21),(9,23),(11,22),(1,21),(3,18),(25,4),(18,18),(6,23),(3,20),
    (23,3),(5,11),(21,5)]

private def decodeQ3Pt (n : Fin 64) : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) :=
  (fun i => if ((n.1 >>> i.1) &&& 1) = 1 then 1 else 0,
   fun i => if ((n.1 >>> (i.1 + 3)) &&& 1) = 1 then 1 else 0)

private def encodeQ3Pt (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) : Fin 64 :=
  ⟨(z.1 0).val + 2 * (z.1 1).val + 4 * (z.1 2).val +
   8 * (z.2 0).val + 16 * (z.2 1).val + 32 * (z.2 2).val, by
    have h0 := (z.1 0).val_lt; have h1 := (z.1 1).val_lt; have h2 := (z.1 2).val_lt
    have h3 := (z.2 0).val_lt; have h4 := (z.2 1).val_lt; have h5 := (z.2 2).val_lt
    omega⟩

private lemma decode_encode_Q3Pt (z : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) :
    decodeQ3Pt (encodeQ3Pt z) = z := by
  have hbit : ∀ a b c d e f : ZMod 2,
      decodeQ3Pt (encodeQ3Pt (![a, b, c], ![d, e, f])) = (![a, b, c], ![d, e, f]) := by
    intro a b c d e f
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
      (apply Prod.ext <;> (ext i; fin_cases i <;> decide))
  have hz : z = (![z.1 0, z.1 1, z.1 2], ![z.2 0, z.2 1, z.2 2]) := by apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  exact hbit (z.1 0) (z.1 1) (z.1 2) (z.2 0) (z.2 1) (z.2 2)

private def bitAt (m i : Nat) : Bool := ((m >>> i) &&& 1) == 1

private def boolToF2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma boolToF2_xor (a b : Bool) : boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

private lemma boolToF2_and (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

private lemma boolToF2_eq_zero_iff (b : Bool) : boolToF2 b = 0 ↔ b = false := by
  cases b <;> decide

private def memStarBool (s : Fin 30) (n : Fin 64) : Bool :=
  let x0 := bitAt n.1 0; let x1 := bitAt n.1 1; let x2 := bitAt n.1 2
  let y0 := bitAt n.1 3; let y1 := bitAt n.1 4; let y2 := bitAt n.1 5
  if s.1 < 15 then
    let k := s.1 + 1
    let v0 := bitAt k 0; let v1 := bitAt k 1; let v2 := bitAt k 2; let v3 := bitAt k 3
    let r0 := xor (xor (y0 && v1) (y1 && v2)) (y2 && v3)
    let r1 := xor (xor (y0 && v0) (x2 && v2)) (x1 && v3)
    let r2 := xor (xor (y1 && v0) (x2 && v1)) (x0 && v3)
    let r3 := xor (xor (y2 && v0) (x1 && v1)) (x0 && v2)
    !r0 && !r1 && !r2 && !r3
  else
    let k := s.1 - 15 + 1
    let v0 := bitAt k 0; let v1 := bitAt k 1; let v2 := bitAt k 2; let v3 := bitAt k 3
    let r0 := xor (xor (x0 && v1) (x1 && v2)) (x2 && v3)
    let r1 := xor (xor (x0 && v0) (y2 && v2)) (y1 && v3)
    let r2 := xor (xor (x1 && v0) (y2 && v1)) (y0 && v3)
    let r3 := xor (xor (x2 && v0) (y1 && v1)) (y0 && v2)
    !r0 && !r1 && !r2 && !r3

private lemma decodeQ3Pt_fst_eq (n : Fin 64) (i : Fin 3) :
    (decodeQ3Pt n).1 i = boolToF2 (bitAt n.1 i.1) := by
  simp [decodeQ3Pt, boolToF2, bitAt]

private lemma decodeQ3Pt_snd_eq (n : Fin 64) (i : Fin 3) :
    (decodeQ3Pt n).2 i = boolToF2 (bitAt n.1 (i.1 + 3)) := by
  simp [decodeQ3Pt, boolToF2, bitAt]

private lemma natToVec4_eq (k : Nat) (i : Fin 4) :
    natToVec4 k i = boolToF2 (bitAt k i.1) := by
  simp [natToVec4, boolToF2, bitAt]

private lemma memStarBool_true_iff (s : Fin 30) (n : Fin 64) :
    memStarBool s n = true ↔ decodeQ3Pt n ∈ pg32StarSub s := by
  have h4 : ∀ f : Fin 4 → ZMod 2, (f = 0) ↔ f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 := fun f =>
    ⟨fun h => by rw [h]; simp, fun ⟨h0, h1, h2, h3⟩ => funext fun i => by fin_cases i <;> assumption⟩
  change (if s.1 < 15 then _ else _) = true ↔ (if s.1 < 15 then _ else _); split_ifs with hs
  · rw [h4]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pluckerMatAStar,
      decodeQ3Pt_fst_eq, decodeQ3Pt_snd_eq, natToVec4_eq,
      ← boolToF2_and, ← boolToF2_xor, boolToF2_eq_zero_iff]
    tauto
  · rw [h4]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pluckerMatA,
      decodeQ3Pt_fst_eq, decodeQ3Pt_snd_eq, natToVec4_eq,
      ← boolToF2_and, ← boolToF2_xor, boolToF2_eq_zero_iff]
    tauto

private def isQ3ZeroBool (n : Fin 64) : Bool :=
  !(xor (xor (bitAt n.1 0 && bitAt n.1 3) (bitAt n.1 1 && bitAt n.1 4)) (bitAt n.1 2 && bitAt n.1 5))

private lemma isQ3ZeroBool_true_iff (n : Fin 64) :
    isQ3ZeroBool n = true ↔ hyperbolicQ (ZMod 2) 3 (decodeQ3Pt n) = 0 := by
  simp only [isQ3ZeroBool, Bool.not_eq_true', hyperbolicQ, dotProduct, Fin.sum_univ_three,
    decodeQ3Pt_fst_eq, decodeQ3Pt_snd_eq, Fin.val_zero, Fin.val_one, Fin.val_two,
    ← boolToF2_and, ← boolToF2_xor, boolToF2_eq_zero_iff]

private def starMask1 (n : Fin 64) : Nat :=
  (List.finRange 33).foldl (fun acc i =>
    if memStarBool (pg32SqCover33[i.1]'(by simp [pg32SqCover33])).1 n
    then acc ||| (1 <<< i.1) else acc) 0

private def starMask2 (n : Fin 64) : Nat :=
  (List.finRange 33).foldl (fun acc i =>
    if memStarBool (pg32SqCover33[i.1]'(by simp [pg32SqCover33])).2 n
    then acc ||| (1 <<< i.1) else acc) 0

private def checkCover33 : Bool :=
  let q3 := Array.ofFn isQ3ZeroBool
  let m1 := Array.ofFn starMask1
  let m2 := Array.ofFn starMask2
  (List.finRange 64).all fun n₁ =>
    !(q3[n₁.1]'(by simp [q3])) ||
    (List.finRange 64).all fun n₂ =>
      !(q3[n₂.1]'(by simp [q3])) ||
      ((m1[n₁.1]'(by simp [m1])) &&& (m2[n₂.1]'(by simp [m2]))) != 0

private lemma checkCover33_eq_true : checkCover33 = true := by decide

private lemma pg32SqCover33_masks_hit :
    ∀ n₁ n₂ : Fin 64, isQ3ZeroBool n₁ = true → isQ3ZeroBool n₂ = true →
      (starMask1 n₁ &&& starMask2 n₂) ≠ 0 := by
  intro n₁ n₂ h1 h2; have h := checkCover33_eq_true; unfold checkCover33 at h; dsimp only at h; rw [List.all_eq_true] at h; have hn₁ := h n₁ (List.mem_finRange n₁)
  simp only [Array.getElem_ofFn, h1, Bool.not_true, Bool.false_or, List.all_eq_true] at hn₁; have hn₂ := hn₁ n₂ (List.mem_finRange n₂); simp only [h2, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hn₂; exact hn₂

private lemma foldl_mask_bit (f : Fin 33 → Bool) (L : List (Fin 33)) (acc : Nat) (k : Nat) :
    ((L.foldl (fun a i => if f i then a ||| (1 <<< i.1) else a) acc).testBit k = true) →
    acc.testBit k = true ∨ ∃ i ∈ L, i.1 = k ∧ f i = true := by
  induction L generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons x xs ih =>
    intro h; rcases ih _ h with hacc | ⟨i, hi, hik, hfi⟩
    · by_cases hfx : f x = true
      · simp only [hfx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc; rcases hacc with h0 | h1
        · exact Or.inl h0
        · rw [Nat.testBit_shiftLeft] at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          have hxk : x.1 = k := by
            have h1' := h1.2
            have hsub0 : k - x.1 = 0 := by
              by_contra hne
              cases hd : k - x.1 with
              | zero => exact hne hd
              | succ m => rw [hd] at h1'; simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1'
            omega
          exact Or.inr ⟨x, List.mem_cons_self, hxk, hfx⟩
      · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hacc; exact Or.inl hacc
    · exact Or.inr ⟨i, List.mem_cons_of_mem x hi, hik, hfi⟩

/-- **`[WALL A3.4]` Strict Submultiplicativity of `cover(Q_3⁻¹(0) × Q_3⁻¹(0), 𝔽₂)` (`33 < 36 = 6²`):**
Even using ONLY **uncoupled linear product subspaces** `W_1(α) × W_2(α) ⊆ Q_3⁻¹(0) × Q_3⁻¹(0)`,
there exists an explicit **`33`-sheet** cover of `Q_3⁻¹(0) × Q_3⁻¹(0)` over `𝔽₂`, strictly beating
`cover(Q_3⁻¹(0), 𝔽₂)² = 6² = 36`! This rigorously seals the direct-sum rim: naive product
multiplicativity `cover(S × S) ≥ cover(S)²` FAILS on `Q_3⁻¹(0)`, confirming why our exponential
lower bound `L · (q² + 1)^{t - 1}` (using fractional base `q² + 1`, not `q² + q`) is the right law! -/
theorem hyperbolic_b3_prod_submultiplicative_wall_f2 :
    ∃ (W : Fin 33 → Submodule (ZMod 2)
        (((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) × ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)))),
      (∀ α, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 3 w.1 = 0 ∧ hyperbolicQ (ZMod 2) 3 w.2 = 0) ∧
      (∀ z₁ z₂ : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2),
        hyperbolicQ (ZMod 2) 3 z₁ = 0 → hyperbolicQ (ZMod 2) 3 z₂ = 0 →
        ∃ α : Fin 33, (z₁, z₂) ∈ W α) := by
  let W : Fin 33 → Submodule (ZMod 2)
      (((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) × ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))) :=
    fun α =>
      let pair := pg32SqCover33[α.1]'(by simp [pg32SqCover33])
      (pg32StarSub pair.1).prod (pg32StarSub pair.2)
  refine ⟨W, ?_, ?_⟩
  · intro α w hw; exact ⟨pg32StarSub_in_Q3 _ w.1 hw.1, pg32StarSub_in_Q3 _ w.2 hw.2⟩
  · intro z₁ z₂ hz₁ hz₂; let n₁ := encodeQ3Pt z₁; let n₂ := encodeQ3Pt z₂; have h1 : isQ3ZeroBool n₁ = true := by rw [isQ3ZeroBool_true_iff, decode_encode_Q3Pt]; exact hz₁
    have h2 : isQ3ZeroBool n₂ = true := by rw [isQ3ZeroBool_true_iff, decode_encode_Q3Pt]; exact hz₂
    have hne := pg32SqCover33_masks_hit n₁ n₂ h1 h2
    -- Extract a set bit `k` in `starMask1 n₁ &&& starMask2 n₂`!
    have hex_bit : ∃ k : ℕ, (starMask1 n₁ &&& starMask2 n₂).testBit k = true := by
      by_contra hall; push Not at hall; apply hne; apply Nat.eq_of_testBit_eq; intro k; have hk := hall k
      cases hb : (starMask1 n₁ &&& starMask2 n₂).testBit k
      · simp
      · exact absurd hb hk
    obtain ⟨k, hk⟩ := hex_bit; rw [Nat.testBit_and, Bool.and_eq_true] at hk; have hm1 := foldl_mask_bit _ _ 0 k hk.1; have hm2 := foldl_mask_bit _ _ 0 k hk.2
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hm1 hm2; obtain ⟨i₁, _, hi₁k, hfi₁⟩ := hm1; obtain ⟨i₂, _, hi₂k, hfi₂⟩ := hm2; have hi_eq : i₁ = i₂ := Fin.ext (hi₁k.trans hi₂k.symm); subst hi_eq; refine ⟨i₁, ?_, ?_⟩
    · rw [← decode_encode_Q3Pt z₁]; exact (memStarBool_true_iff _ n₁).mp hfi₁
    · rw [← decode_encode_Q3Pt z₂]; exact (memStarBool_true_iff _ n₂).mp hfi₂

end Section2FrontAC12

/-! ## Section 3 — `[FRONT B1]` Odd-`b` Hyperbolic Zero-Fiber Covers & Exact `Q_5` Linear Classification -/

section Section3FrontB1OddCovers

/-! ### 3.0 Compact Combinatorial & Submodule Counting Helpers -/

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]; congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma card_sub_nz {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [DecidableEq V] (U : Submodule K V) [DecidablePred (· ∈ U)] :
    ((Finset.univ.filter fun v : V => v ∈ U).erase 0).card = Fintype.card K ^ finrank K U - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.zero_mem⟩)]
  have h1 : (Finset.univ.filter fun v : V => v ∈ U).card = Fintype.card U := (Fintype.card_subtype (· ∈ U)).symm
  rw [h1, Module.card_eq_pow_finrank (K := K) (V := U)]

private lemma card_affineSheet {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [Fintype V] [DecidableEq V] (z₀ : V) (W : Submodule K V)
    [DecidablePred fun x : V => x ∈ affineSheetSet z₀ W] :
    (Finset.univ.filter fun x : V => x ∈ affineSheetSet z₀ W).card = Fintype.card K ^ finrank K W := by
  classical
  have hbij : Finset.univ.filter (fun x : V => x ∈ affineSheetSet z₀ W) =
      Finset.univ.image (fun w : W => z₀ + w.1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨⟨x - z₀, h⟩, add_sub_cancel z₀ x⟩,
      fun ⟨w, hw⟩ => by rw [← hw]; change (z₀ + w.1) - z₀ ∈ W; simp [w.2]⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (add_left_cancel h)),
    Finset.card_univ, Module.card_eq_pow_finrank (K := K) (V := W)]

private lemma sum_mult_eq {α β : Type*} (S : Finset α) (I : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ a ∈ S, (I.filter fun b => R a b).card = ∑ b ∈ I, (S.filter fun a => R a b).card := by
  simp_rw [Finset.card_filter]; exact Finset.sum_comm

private lemma sum_mult_pair_eq {α β : Type*} [DecidableEq β]
    (S : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    ∑ a ∈ S, (I.filter fun b => R a b).card * ((I.filter fun b => R a b).card - 1) =
    ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, (S.filter fun a => R a b₁ ∧ R a b₂).card := by
  have h1 : ∀ a ∈ S, (I.filter fun b => R a b).card * ((I.filter fun b => R a b).card - 1) =
      ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, if R a b₁ ∧ R a b₂ then 1 else 0 := fun a _ => by
    let T := I.filter fun b => R a b
    have hT : ∑ b₁ ∈ I, ∑ b₂ ∈ I.erase b₁, (if R a b₁ ∧ R a b₂ then 1 else 0) =
        ∑ b₁ ∈ T, (T.erase b₁).card := by
      have hite : ∀ b₁ ∈ I, (∑ b₂ ∈ I.erase b₁, if R a b₁ ∧ R a b₂ then 1 else 0) =
          if R a b₁ then (T.erase b₁).card else 0 := fun b₁ _ => by
        by_cases hR1 : R a b₁
        · simp only [hR1, ↓reduceIte, true_and]; rw [← Finset.card_filter]; congr 1; ext b₂; simp only [T, Finset.mem_filter, Finset.mem_erase]; tauto
        · simp [hR1]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    rw [hT, Finset.sum_congr rfl fun b₁ hb₁ => Finset.card_erase_of_mem hb₁, Finset.sum_const, smul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ => by rw [Finset.card_filter]

private lemma card_sym_pair_even {α : Type*} [DecidableEq α] (S : Finset α) (R : α → α → Prop)
    [∀ x y, Decidable (R x y)] (hsym : ∀ x y, R x y → R y x) :
    2 * (((S ×ˢ S).filter fun x => x.1 ≠ x.2 ∧ R x.1 x.2).image fun x => ({x.1, x.2} : Finset α)).card =
      ∑ a ∈ S, ((S.erase a).filter fun b => R a b).card := by
  let P := (S ×ˢ S).filter fun x => x.1 ≠ x.2 ∧ R x.1 x.2; let Q := P.image fun x => ({x.1, x.2} : Finset α)
  have hP_card : P.card = ∑ a ∈ S, ((S.erase a).filter fun b => R a b).card := by
    let mkEmb : α → (α ↪ α × α) := fun a => ⟨fun b => (a, b), fun _ _ h => congrArg Prod.snd h⟩
    have h1 : P = S.biUnion fun a => ((S.erase a).filter fun b => R a b).map (mkEmb a) := by
      ext ⟨a, b⟩
      simp only [P, mkEmb, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Finset.mem_erase]
      constructor
      · rintro ⟨⟨ha, hb⟩, hne, hR⟩
        exact ⟨a, ha, b, ⟨⟨hne.symm, hb⟩, hR⟩, rfl⟩
      · rintro ⟨a', ha', b', ⟨⟨hne, hb'⟩, hR⟩, hEq⟩
        have haeq : a' = a := congrArg Prod.fst hEq; have hbeq : b' = b := congrArg Prod.snd hEq; subst haeq; subst hbeq; exact ⟨⟨ha', hb'⟩, hne.symm, hR⟩
    rw [h1, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun a _ => Finset.card_map _
    · intro a₁ _ a₂ _ hne
      change Disjoint (((S.erase a₁).filter fun b => R a₁ b).map (mkEmb a₁))
                      (((S.erase a₂).filter fun b => R a₂ b).map (mkEmb a₂))
      rw [Finset.disjoint_left]; intro x h1 h2; rcases Finset.mem_map.mp h1 with ⟨b₁, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨b₂, _, hEq⟩; exact hne (congrArg Prod.fst hEq).symm
  have hfib2 : ∀ s ∈ Q, (P.filter fun x => ({x.1, x.2} : Finset α) = s).card = 2 := fun s hs => by
    rcases Finset.mem_image.mp hs with ⟨⟨a₀, b₀⟩, hab, rfl⟩; have hab' := Finset.mem_filter.mp hab; have hab_ne : a₀ ≠ b₀ := hab'.2.1
    have heq : P.filter (fun x => ({x.1, x.2} : Finset α) = {a₀, b₀}) = {(a₀, b₀), (b₀, a₀)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; constructor
      · rintro ⟨huvP, hset⟩
        have huv : u ≠ v := (Finset.mem_filter.mp huvP).2.1; have hu : u ∈ ({a₀, b₀} : Finset α) := hset ▸ Finset.mem_insert_self u {v}
        have hv : v ∈ ({a₀, b₀} : Finset α) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v); rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact absurd rfl huv
          · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hv'⟩
        · rw [Finset.mem_singleton.mp hu'] at huv ⊢; rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Or.inr ⟨rfl, rfl⟩
          · rw [Finset.mem_singleton.mp hv'] at huv; exact absurd rfl huv
      · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · subst u; subst v; exact ⟨hab, rfl⟩
        · subst u; subst v
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hab'.1).2,
            (Finset.mem_product.mp hab'.1).1⟩, hab_ne.symm, hsym a₀ b₀ hab'.2.2⟩, Finset.pair_comm b₀ a₀⟩
    rw [heq, Finset.card_pair (fun h => hab_ne (congrArg Prod.fst h))]
  rw [← hP_card, Finset.card_eq_sum_card_fiberwise (f := fun x : α × α => ({x.1, x.2} : Finset α))
    (s := P) (t := Q) (fun x hx => Finset.mem_image_of_mem _ hx),
    Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 3.1 Universal Alternating-Form Parity & Totally-Singular 2-Family Law -/

/-- Standard `b`-dimensional totally singular coordinate subspace `W₀ = {(x, 0)} ⊆ K^b × K^b`. -/
def stdW0 (K : Type*) [Field K] (b : ℕ) : Submodule K ((Fin b → K) × (Fin b → K)) where
  carrier := { p | p.2 = 0 }
  zero_mem' := rfl
  add_mem' {p q} hp hq := by change p.2 + q.2 = 0; rw [hp, hq, add_zero]
  smul_mem' c {p} hp := by change c • p.2 = 0; rw [hp, smul_zero]

private lemma stdW0_sing (K : Type*) [Field K] (b : ℕ) :
    ∀ v ∈ stdW0 K b, hyperbolicQ K b v = 0 := fun v hv => by
  change dotProduct v.1 v.2 = 0; rw [hv, dotProduct_zero]

private lemma stdW0_dim (K : Type*) [Field K] (b : ℕ) : finrank K (stdW0 K b) = b := by
  let eW₀ : stdW0 K b ≃ₗ[K] (Fin b → K) :=
    { toFun := fun v => v.1.1
      invFun := fun x => ⟨(x, 0), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, hy⟩ => Subtype.ext (Prod.ext rfl hy.symm)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [eW₀.finrank_eq, Module.finrank_fin_fun]

private lemma stdW0_perp (K : Type*) [Field K] (b : ℕ) : hypPerp (stdW0 K b) = stdW0 K b := by
  have hle : stdW0 K b ≤ hypPerp (stdW0 K b) := fun v₁ hv₁ v₂ hv₂ => by change dotProduct v₁.1 v₂.2 + dotProduct v₂.1 v₁.2 = 0; rw [hv₁, hv₂, dotProduct_zero, dotProduct_zero, add_zero]
  have hsum := finrank_add_finrank_hypPerp (stdW0 K b); have hdim := stdW0_dim K b; exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Every linear totally singular subspace `U ⊆ Q_b⁻¹(0)` extends in ONE step to a `b`-dimensional
linear totally singular subspace `W' = U ⊔ (hypPerp U ⊓ stdW0)` over EVERY field `K` (including `𝔽₂`). -/
private lemma hyperbolic_linear_extends_to_max {K : Type*} [Field K] {b : ℕ}
    (U : Submodule K ((Fin b → K) × (Fin b → K)))
    (hU : ∀ u ∈ U, hyperbolicQ K b u = 0) :
    ∃ W' : Submodule K ((Fin b → K) × (Fin b → K)),
      finrank K W' = b ∧ U ≤ W' ∧ ∀ w ∈ W', hyperbolicQ K b w = 0 := by
  have hU_iso : U ≤ hypPerp U := fun u₁ hu₁ u₂ hu₂ => by have h1 := hU u₁ hu₁; have h2 := hU u₂ hu₂; have h3 := hU (u₁ + u₂) (U.add_mem hu₁ hu₂); rw [hyperbolicQ_add] at h3; linear_combination h3 - h1 - h2
  let W' : Submodule K ((Fin b → K) × (Fin b → K)) := U ⊔ (hypPerp U ⊓ stdW0 K b); refine ⟨W', ?_, le_sup_left, ?_⟩
  · have hinf_eq : U ⊓ (hypPerp U ⊓ stdW0 K b) = U ⊓ stdW0 K b := by
      ext z; constructor
      · rintro ⟨hu, _, hw0⟩; exact ⟨hu, hw0⟩
      · rintro ⟨hu, hw0⟩; exact ⟨hu, hU_iso hu, hw0⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (hypPerp U ⊓ stdW0 K b); rw [hinf_eq] at h1; have h2 := Submodule.finrank_sup_add_finrank_inf_eq (hypPerp U) (stdW0 K b)
    have h3 : hypPerp U ⊔ stdW0 K b = hypPerp (U ⊓ stdW0 K b) := by rw [hypPerp_inf_eq_sup, stdW0_perp]
    rw [h3] at h2; have h4 := finrank_add_finrank_hypPerp U; have h5 := finrank_add_finrank_hypPerp (U ⊓ stdW0 K b); have h6 := stdW0_dim K b; change finrank K ↥(U ⊔ (hypPerp U ⊓ stdW0 K b)) = b; omega
  · intro z hz; rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, ⟨hv_perp, hv0⟩, rfl⟩; rw [hyperbolicQ_add, hU u hu, stdW0_sing K b v hv0, hyperbolicPolar_symm, hv_perp u hu]; ring

/-- Every alternating bilinear form `B` (`∀ v, B v v = 0`) on a finite-dimensional `K`-vector space
has EVEN rank (`Even (finrank K V - finrank K (ker B))`), over EVERY field `K` (including char 2)! -/
private lemma alternating_bilin_rank_even {K : Type*} [Field K] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V ≤ n →
      ∀ (B : V →ₗ[K] V →ₗ[K] K), (∀ v : V, B v v = 0) →
      Even (finrank K V - finrank K (LinearMap.ker B)) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hle B _; have h0 : finrank K V = 0 := by omega
    rw [h0, Nat.zero_sub]; exact ⟨0, rfl⟩
  | succ n ih =>
    intro V _ _ _ hle B halt; have hskew : ∀ x y : V, B x y + B y x = 0 := fun x y => by have h := halt (x + y); simp only [map_add, LinearMap.add_apply, halt x, halt y, add_zero, zero_add] at h; rw [add_comm]; exact h
    by_cases hker : LinearMap.ker B = ⊤
    · rw [hker, finrank_top, Nat.sub_self]; exact Even.zero
    · have hex_u : ∃ u : V, u ∉ LinearMap.ker B := by
        by_contra hall; push Not at hall; exact hker (top_unique fun x _ => hall x)
      obtain ⟨u, hu⟩ := hex_u; have hex_v : ∃ v : V, B u v ≠ 0 := by by_contra hall; push Not at hall; exact hu (LinearMap.mem_ker.mpr (LinearMap.ext hall))
      obtain ⟨v₀, hv₀⟩ := hex_v; let v : V := (B u v₀)⁻¹ • v₀; have hBuv : B u v = 1 := by simp [v, inv_mul_cancel₀ hv₀]
      have hBvu : B v u = -1 := by have h := hskew u v; rw [hBuv] at h; linear_combination h
      let U : Submodule K V := LinearMap.ker (B u) ⊓ LinearMap.ker (B v); let P : Submodule K V := Submodule.span K ({u, v} : Set V); have hP_eq : P = (K ∙ u) ⊔ (K ∙ v) := by dsimp only [P]; rw [← Submodule.span_union, Set.singleton_union]
      have hcomp : IsCompl P U := by
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff]; ext w; simp only [Submodule.mem_inf, Submodule.mem_bot]; constructor
          · rintro ⟨hwP, hwU⟩
            rw [hP_eq] at hwP; rcases Submodule.mem_sup.mp hwP with ⟨x, hx, y, hy, rfl⟩; rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
            rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩; have h1 : B u (a • u + c • v) = 0 := hwU.1; have h2 : B v (a • u + c • v) = 0 := hwU.2
            simp only [map_add, map_smul, smul_eq_mul, halt u, halt v, hBuv, hBvu,
              mul_zero, mul_one, zero_add, add_zero, mul_neg] at h1 h2
            rw [neg_eq_zero.mp h2, h1, zero_smul, zero_smul, add_zero]
          · rintro rfl; exact ⟨P.zero_mem, U.zero_mem⟩
        · rw [codisjoint_iff]; ext w; simp only [Submodule.mem_top, iff_true]; let a : K := B w v; let c : K := B u w; let w' : V := w - (a • u + c • v)
          have hw'U : w' ∈ U := ⟨by
            change B u (w - (a • u + c • v)) = 0
            simp only [map_sub, map_add, map_smul, smul_eq_mul, halt u, hBuv, mul_zero, zero_add, mul_one, c, sub_self],
            by change B v (w - (a • u + c • v)) = 0
               simp only [map_sub, map_add, map_smul, smul_eq_mul, halt v, hBvu, mul_zero, add_zero, mul_neg, mul_one, a]
               linear_combination hskew v w⟩
          have hP : a • u + c • v ∈ P := P.add_mem
            (P.smul_mem a (Submodule.subset_span (Set.mem_insert u {v})))
            (P.smul_mem c (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))
          rw [← add_sub_cancel (a • u + c • v) w]; exact Submodule.add_mem_sup hP hw'U
      have hdimP : finrank K P = 2 := by
        let f : Fin 2 → P := ![⟨u, Submodule.subset_span (Set.mem_insert u {v})⟩,
          ⟨v, Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))⟩]
        have hind : LinearIndependent K f := by
          rw [Fintype.linearIndependent_iff]; intro g hg; have hval : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two, f] using congrArg Subtype.val hg
          have h1 := congrArg (B u) hval; have h2 := congrArg (B v) hval
          simp only [map_add, map_smul, map_zero, smul_eq_mul, halt u, halt v, hBuv, hBvu,
            mul_zero, zero_add, add_zero, mul_one, mul_neg] at h1 h2
          have hg0 : g 0 = 0 := neg_eq_zero.mp h2; intro i; fin_cases i <;> assumption
        have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
          intro x _; have hx : x.1 ∈ (K ∙ u) ⊔ (K ∙ v) := hP_eq ▸ x.2; rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, hsum⟩; rcases Submodule.mem_span_singleton.mp hx₁ with ⟨a, rfl⟩; rcases Submodule.mem_span_singleton.mp hx₂ with ⟨c, rfl⟩
          rw [show x = a • f 0 + c • f 1 from Subtype.ext (by simpa [f] using hsum.symm)]
          exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨1, rfl⟩))
        rw [Module.finrank_eq_card_basis (Basis.mk hind hsp), Fintype.card_fin]
      have hdimU : finrank K U + 2 = finrank K V := by have h := Submodule.finrank_add_eq_of_isCompl hcomp; omega
      let BU : U →ₗ[K] U →ₗ[K] K :=
        { toFun := fun x => (B x.1).comp U.subtype
          map_add' := fun x y => by ext z; simp
          map_smul' := fun c x => by ext z; simp }
      have hker_le_U : LinearMap.ker B ≤ U := fun w hw => by
        have hBw : B w = 0 := LinearMap.mem_ker.mp hw; refine ⟨?_, ?_⟩
        · change B u w = 0; have hwu : B w u = 0 := by rw [hBw]; simp
          linear_combination hskew u w - hwu
        · change B v w = 0; have hwv : B w v = 0 := by rw [hBw]; simp
          linear_combination hskew v w - hwv
      have hker_map : (LinearMap.ker BU).map U.subtype = LinearMap.ker B := by
        ext w; simp only [Submodule.mem_map, LinearMap.mem_ker]; constructor
        · rintro ⟨⟨w', hw'U⟩, hBUw', rfl⟩
          ext z; rcases Submodule.mem_sup.mp (show z ∈ P ⊔ U by rw [hcomp.sup_eq_top]; trivial) with ⟨p, hpP, z', hz'U, rfl⟩
          have hBp : B w' p = 0 := by
            rw [hP_eq] at hpP; rcases Submodule.mem_sup.mp hpP with ⟨p₁, hp₁, p₂, hp₂, rfl⟩; rcases Submodule.mem_span_singleton.mp hp₁ with ⟨a, rfl⟩
            rcases Submodule.mem_span_singleton.mp hp₂ with ⟨c, rfl⟩; have hwu : B w' u = 0 := by have huw : B u w' = 0 := hw'U.1; linear_combination hskew u w' - huw
            have hwv : B w' v = 0 := by have hvw : B v w' = 0 := hw'U.2; linear_combination hskew v w' - hvw
            simp [hwu, hwv]
          have hBz' : B w' z' = 0 := congrArg (fun f => f ⟨z', hz'U⟩) hBUw'; simp [hBp, hBz']
        · intro hBw; refine ⟨⟨w, hker_le_U hBw⟩, ?_, rfl⟩
          ext z; change B w z.1 = 0; rw [hBw]; rfl
      have hker_dim : finrank K (LinearMap.ker BU) = finrank K (LinearMap.ker B) := by rw [← hker_map, Submodule.finrank_map_subtype_eq]
      obtain ⟨r, hr⟩ := ih U (by omega) BU (fun x => halt x.1); rw [hker_dim] at hr; have hkle : finrank K (LinearMap.ker B) ≤ finrank K U := by rw [← hker_dim]; exact Submodule.finrank_le _
      exact ⟨r + 1, by omega⟩

/-- Extract the canonical alternating bilinear form on `π_y(W)` for a totally singular linear `W ⊆ Q_b⁻¹(0)`. -/
private lemma exists_alt_bilin_of_ts {K : Type*} [Field K] {b : ℕ}
    (W : Submodule K ((Fin b → K) × (Fin b → K))) (hQ : ∀ w ∈ W, hyperbolicQ K b w = 0) :
    let sndMap : ((Fin b → K) × (Fin b → K)) →ₗ[K] (Fin b → K) := LinearMap.snd K _ _
    ∃ A : (W.map sndMap) →ₗ[K] (W.map sndMap) →ₗ[K] K,
      (∀ y : W.map sndMap, A y y = 0) ∧
      (∀ (x : Fin b → K) (y : W.map sndMap), (x, y.1) ∈ W → ∀ y' : W.map sndMap, A y y' = dotProduct x y'.1) := by
  classical
  let sndMap : ((Fin b → K) × (Fin b → K)) →ₗ[K] (Fin b → K) := LinearMap.snd K _ _; have hiso : W ≤ hypPerp W := (hyperbolic_const_sheet_totally_isotropic 0 W 0 (by simpa using hQ)).1
  have hlift : ∀ y : W.map sndMap, ∃ x : Fin b → K, (x, y.1) ∈ W := fun y => by rcases Submodule.mem_map.mp y.2 with ⟨⟨x, y'⟩, hw, hy'⟩; change y' = y.1 at hy'; subst hy'; exact ⟨x, hw⟩
  have hwd : ∀ (x₁ x₂ y : Fin b → K), (x₁, y) ∈ W → (x₂, y) ∈ W →
      ∀ y' ∈ W.map sndMap, dotProduct x₁ y' = dotProduct x₂ y' := fun x₁ x₂ y h1 h2 y' hy' => by
    rcases Submodule.mem_map.mp hy' with ⟨⟨x', y''⟩, hw', rfl⟩; have hdiff : (x₁ - x₂, (0 : Fin b → K)) ∈ W := by have hsub : (x₁, y) - (x₂, y) = (x₁ - x₂, (0 : Fin b → K)) := Prod.ext rfl (sub_self y); rw [← hsub]; exact W.sub_mem h1 h2
    have hp := hiso hdiff (x', y'') hw'; change dotProduct (x₁ - x₂) y'' + dotProduct x' 0 = 0 at hp; rw [dotProduct_zero, add_zero, sub_dotProduct, sub_eq_zero] at hp; exact hp
  let A : (W.map sndMap) →ₗ[K] (W.map sndMap) →ₗ[K] K :=
    { toFun := fun y =>
        { toFun := fun y' => dotProduct (hlift y).choose y'.1
          map_add' := fun _ _ => dotProduct_add _ _ _
          map_smul' := fun _ _ => by simp [dotProduct_smul] }
      map_add' := fun y₁ y₂ => by
        ext y'; have hsum : ((hlift y₁).choose + (hlift y₂).choose, (y₁ + y₂).1) ∈ W := W.add_mem (hlift y₁).choose_spec (hlift y₂).choose_spec; simpa [add_dotProduct] using hwd _ _ (y₁ + y₂).1 (hlift (y₁ + y₂)).choose_spec hsum y'.1 y'.2
      map_smul' := fun c y => by
        ext y'; have hsm : (c • (hlift y).choose, (c • y).1) ∈ W := W.smul_mem c (hlift y).choose_spec
        simpa [smul_dotProduct] using hwd _ _ (c • y).1 (hlift (c • y)).choose_spec hsm y'.1 y'.2 }
  exact ⟨A, fun y => hQ _ (hlift y).choose_spec,
    fun x y hxy y' => hwd _ x y.1 (hlift y).choose_spec hxy y'.1 y'.2⟩

/-- **`[ADVANCE B1.1]` Universal Maximal Totally-Singular Intersection Parity Law (Every Field `K`, Every `b`):**
For EVERY field `K`, EVERY `b : ℕ`, and ANY two `b`-dimensional linear totally singular subspaces
`W₁, W₂ ⊆ Q_b⁻¹(0) ⊆ K^b × K^b`:
  `finrank K ↥(W₁ ⊓ W₂) % 2 = (b + finrank K ↥(W₁ ⊓ stdW0 K b) + finrank K ↥(W₂ ⊓ stdW0 K b)) % 2`. -/
theorem hyperbolic_max_ts_inter_parity {K : Type*} [Field K] {b : ℕ}
    (W₁ W₂ : Submodule K ((Fin b → K) × (Fin b → K)))
    (hd₁ : finrank K W₁ = b) (hd₂ : finrank K W₂ = b)
    (hQ₁ : ∀ w ∈ W₁, hyperbolicQ K b w = 0)
    (hQ₂ : ∀ w ∈ W₂, hyperbolicQ K b w = 0) :
    finrank K ↥(W₁ ⊓ W₂) % 2 =
      (b + finrank K ↥(W₁ ⊓ stdW0 K b) + finrank K ↥(W₂ ⊓ stdW0 K b)) % 2 := by
  classical
  let sndMap : ((Fin b → K) × (Fin b → K)) →ₗ[K] (Fin b → K) := LinearMap.snd K (Fin b → K) (Fin b → K)
  let inrMap : (Fin b → K) →ₗ[K] ((Fin b → K) × (Fin b → K)) := LinearMap.inr K (Fin b → K) (Fin b → K); let P₁ : Submodule K (Fin b → K) := W₁.map sndMap
  let P₂ : Submodule K (Fin b → K) := W₂.map sndMap; have hiso₁ : W₁ ≤ hypPerp W₁ := (hyperbolic_const_sheet_totally_isotropic 0 W₁ 0 (by simpa using hQ₁)).1
  have hiso₂ : W₂ ≤ hypPerp W₂ := (hyperbolic_const_sheet_totally_isotropic 0 W₂ 0 (by simpa using hQ₂)).1
  have hker_snd : ∀ W : Submodule K ((Fin b → K) × (Fin b → K)),
      finrank K ↥(W ⊓ stdW0 K b) + finrank K (W.map sndMap) = finrank K W := by
    intro W; have hrn := LinearMap.finrank_range_add_finrank_ker (sndMap.comp W.subtype); have hrg : LinearMap.range (sndMap.comp W.subtype) = W.map sndMap := by ext y; simp [Submodule.mem_map]
    have hker : (LinearMap.ker (sndMap.comp W.subtype)).map W.subtype = W ⊓ stdW0 K b := by
      ext z; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.mem_inf]
      exact ⟨fun ⟨⟨z', hz'W⟩, hz'0, hz'eq⟩ => ⟨hz'eq ▸ hz'W, hz'eq ▸ hz'0⟩,
        fun ⟨hzW, hz0⟩ => ⟨⟨z, hzW⟩, hz0, rfl⟩⟩
    rw [hrg, ← Submodule.finrank_map_subtype_eq W (LinearMap.ker (sndMap.comp W.subtype)), hker] at hrn; omega
  have hdim_emb_perp : ∀ Q : Submodule K (Fin b → K),
      finrank K ↥(hypPerp (Q.map inrMap) ⊓ stdW0 K b) + finrank K Q = b := by
    intro Q
    have hdisj : Q.map inrMap ⊓ stdW0 K b = ⊥ := by
      ext ⟨x, y⟩; simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.mem_bot]; constructor
      · rintro ⟨⟨q, _, hq⟩, hy0⟩
        exact Prod.ext (congrArg Prod.fst hq).symm hy0
      · intro h0; have hx : x = 0 := congrArg Prod.fst h0; have hy : y = 0 := congrArg Prod.snd h0; subst hx; subst hy; exact ⟨⟨0, Q.zero_mem, rfl⟩, rfl⟩
    have hsup : hypPerp (Q.map inrMap) ⊔ stdW0 K b = ⊤ := by
      rw [← stdW0_perp K b, ← hypPerp_inf_eq_sup, hdisj]; ext z; simp only [Submodule.mem_top, iff_true]; intro u hu; have hu0 : u = 0 := by simpa [Submodule.mem_bot] using hu
      rw [hu0, map_zero]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (hypPerp (Q.map inrMap)) (stdW0 K b); rw [hsup, finrank_top] at h1; have hV : finrank K ((Fin b → K) × (Fin b → K)) = 2 * b := by simp; ring
    have h2 := finrank_add_finrank_hypPerp (Q.map inrMap); have h3 : finrank K (Q.map inrMap) = finrank K Q := (Submodule.equivMapOfInjective inrMap (fun _ _ h => congrArg Prod.snd h) Q).finrank_eq.symm; have h4 := stdW0_dim K b
    rw [hV, h4] at h1; rw [h3] at h2; omega
  have hW_inf_W0_eq : ∀ W : Submodule K ((Fin b → K) × (Fin b → K)), finrank K W = b → W ≤ hypPerp W →
      W ⊓ stdW0 K b = hypPerp ((W.map sndMap).map inrMap) ⊓ stdW0 K b := by
    intro W hdW hiso
    have hle : W ⊓ stdW0 K b ≤ hypPerp ((W.map sndMap).map inrMap) ⊓ stdW0 K b := by
      rintro ⟨x, y⟩ ⟨hW, hy0⟩
      change y = 0 at hy0; subst hy0; refine ⟨?_, rfl⟩
      rintro u hu
      rcases Submodule.mem_map.mp hu with ⟨y', hy', rfl⟩; rcases Submodule.mem_map.mp hy' with ⟨⟨x', y''⟩, hw', hy''⟩; change y'' = y' at hy''; subst hy''
      have hp := hiso hW (x', y'') hw'; change dotProduct x y'' + dotProduct x' 0 = 0 at hp; rw [dotProduct_zero, add_zero] at hp; change dotProduct x y'' + dotProduct 0 0 = 0; simpa using hp
    have h1 := hker_snd W; have h2 := hdim_emb_perp (W.map sndMap); have hfeq : finrank K ↥(W ⊓ stdW0 K b) = finrank K ↥(hypPerp ((W.map sndMap).map inrMap) ⊓ stdW0 K b) := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfeq
  have hW1_W0 := hW_inf_W0_eq W₁ hd₁ hiso₁; have hW2_W0 := hW_inf_W0_eq W₂ hd₂ hiso₂; obtain ⟨A₁, hA₁_alt, hA₁_dot⟩ := exists_alt_bilin_of_ts W₁ hQ₁
  obtain ⟨A₂, hA₂_alt, hA₂_dot⟩ := exists_alt_bilin_of_ts W₂ hQ₂; let P12 : Submodule K (Fin b → K) := P₁ ⊓ P₂; let i1 : P12 →ₗ[K] P₁ := Submodule.inclusion inf_le_left; let i2 : P12 →ₗ[K] P₂ := Submodule.inclusion inf_le_right
  let B : P12 →ₗ[K] P12 →ₗ[K] K :=
    { toFun := fun y => (A₁ (i1 y)).comp i1 - (A₂ (i2 y)).comp i2
      map_add' := fun a c => by ext z; simp [map_add]; ring
      map_smul' := fun r a => by ext z; simp [map_smul, mul_sub] }
  have hBalt : ∀ y : P12, B y y = 0 := fun y => by change A₁ (i1 y) (i1 y) - A₂ (i2 y) (i2 y) = 0; rw [hA₁_alt, hA₂_alt, sub_self]
  obtain ⟨r, hr⟩ := alternating_bilin_rank_even (finrank K P12) P12 le_rfl B hBalt
  have hmap_eq : (W₁ ⊓ W₂).map sndMap = (LinearMap.ker B).map P12.subtype := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_ker]; constructor
    · rintro ⟨⟨x, y'⟩, ⟨h1, h2⟩, hy'⟩
      change y' = y at hy'; subst hy'; have hyP12 : y' ∈ P12 := ⟨Submodule.mem_map.mpr ⟨(x, y'), h1, rfl⟩, Submodule.mem_map.mpr ⟨(x, y'), h2, rfl⟩⟩; refine ⟨⟨y', hyP12⟩, ?_, rfl⟩
      ext z; change A₁ (i1 ⟨y', hyP12⟩) (i1 z) - A₂ (i2 ⟨y', hyP12⟩) (i2 z) = 0; rw [hA₁_dot x (i1 ⟨y', hyP12⟩) h1 (i1 z), hA₂_dot x (i2 ⟨y', hyP12⟩) h2 (i2 z)]; change dotProduct x z.1 - dotProduct x z.1 = 0; rw [sub_self]
    · rintro ⟨⟨y', hy'P12⟩, hBy', rfl⟩
      rcases Submodule.mem_map.mp hy'P12.1 with ⟨⟨x₁, y₁⟩, hx₁, hy₁⟩; change y₁ = y' at hy₁; subst y₁; rcases Submodule.mem_map.mp hy'P12.2 with ⟨⟨x₂, y₂⟩, hx₂, hy₂⟩; change y₂ = y' at hy₂; subst y₂
      have hdiff_perp : (x₁ - x₂, (0 : Fin b → K)) ∈ hypPerp (P12.map inrMap) := by
        intro u hu; rcases Submodule.mem_map.mp hu with ⟨z, hzP12, rfl⟩; have hz0 : A₁ (i1 ⟨y', hy'P12⟩) (i1 ⟨z, hzP12⟩) - A₂ (i2 ⟨y', hy'P12⟩) (i2 ⟨z, hzP12⟩) = 0 := congrArg (fun f => f ⟨z, hzP12⟩) hBy'
        rw [hA₁_dot x₁ _ hx₁ _, hA₂_dot x₂ _ hx₂ _] at hz0; change dotProduct (x₁ - x₂) z + dotProduct 0 0 = 0; rw [dotProduct_zero, add_zero, sub_dotProduct]; exact hz0
      have hP12_inr : P12.map inrMap = P₁.map inrMap ⊓ P₂.map inrMap := by
        ext ⟨a, c⟩; simp only [Submodule.mem_map, Submodule.mem_inf, P12, inrMap]; constructor
        · rintro ⟨q, ⟨hq1, hq2⟩, hEq⟩; exact ⟨⟨q, hq1, hEq⟩, ⟨q, hq2, hEq⟩⟩
        · rintro ⟨⟨q1, hq1, h1⟩, ⟨q2, hq2, h2⟩⟩
          have hq : q1 = q2 := congrArg Prod.snd (h1.trans h2.symm); subst hq; exact ⟨q1, ⟨hq1, hq2⟩, h1⟩
      rw [hP12_inr, hypPerp_inf_eq_sup, Submodule.mem_sup] at hdiff_perp; rcases hdiff_perp with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
      have hu₁' : (u₁.1, (0 : Fin b → K)) ∈ W₁ ⊓ stdW0 K b := by
        rw [hW1_W0]; refine ⟨fun v hv => ?_, rfl⟩
        rcases Submodule.mem_map.mp hv with ⟨z, hz, rfl⟩; have h := hu₁ (inrMap z) (Submodule.mem_map.mpr ⟨z, hz, rfl⟩); change dotProduct u₁.1 z + dotProduct 0 u₁.2 = 0 at h; change dotProduct u₁.1 z + dotProduct 0 0 = 0; simpa using h
      have hu₂' : (u₂.1, (0 : Fin b → K)) ∈ W₂ ⊓ stdW0 K b := by
        rw [hW2_W0]; refine ⟨fun v hv => ?_, rfl⟩
        rcases Submodule.mem_map.mp hv with ⟨z, hz, rfl⟩; have h := hu₂ (inrMap z) (Submodule.mem_map.mpr ⟨z, hz, rfl⟩); change dotProduct u₂.1 z + dotProduct 0 u₂.2 = 0 at h; change dotProduct u₂.1 z + dotProduct 0 0 = 0; simpa using h
      have hsum1 : u₁.1 + u₂.1 = x₁ - x₂ := congrArg Prod.fst hsum; have hx_eq : x₁ - u₁.1 = x₂ + u₂.1 := funext fun i => by have hi := congrFun hsum1 i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linear_combination -hi
      have h1 : (x₁ - u₁.1, y') ∈ W₁ := by have hsub : (x₁, y') - (u₁.1, (0 : Fin b → K)) = (x₁ - u₁.1, y') := Prod.ext rfl (sub_zero y'); rw [← hsub]; exact W₁.sub_mem hx₁ hu₁'.1
      have h2 : (x₁ - u₁.1, y') ∈ W₂ := by rw [hx_eq]; have hadd : (x₂, y') + (u₂.1, (0 : Fin b → K)) = (x₂ + u₂.1, y') := Prod.ext rfl (add_zero y'); rw [← hadd]; exact W₂.add_mem hx₂ hu₂'.1
      exact ⟨(x₁ - u₁.1, y'), ⟨h1, h2⟩, rfl⟩
  have hinfW0 : (W₁ ⊓ W₂) ⊓ stdW0 K b = hypPerp ((P₁ ⊔ P₂).map inrMap) ⊓ stdW0 K b := by
    have h1 : (W₁ ⊓ W₂) ⊓ stdW0 K b = (W₁ ⊓ stdW0 K b) ⊓ (W₂ ⊓ stdW0 K b) := by ext z; simp only [Submodule.mem_inf]; tauto
    rw [h1, hW1_W0, hW2_W0]
    have h2 : (hypPerp (P₁.map inrMap) ⊓ stdW0 K b) ⊓ (hypPerp (P₂.map inrMap) ⊓ stdW0 K b) =
        (hypPerp (P₁.map inrMap) ⊓ hypPerp (P₂.map inrMap)) ⊓ stdW0 K b := by
      ext z; simp only [Submodule.mem_inf]; tauto
    rw [h2]
    have h3 : hypPerp (P₁.map inrMap) ⊓ hypPerp (P₂.map inrMap) = hypPerp ((P₁ ⊔ P₂).map inrMap) := by
      rw [Submodule.map_sup]; ext z; simp only [Submodule.mem_inf]
      exact ⟨fun ⟨hz1, hz2⟩ u hu => by
          rcases Submodule.mem_sup.mp hu with ⟨a, ha, c, hc, rfl⟩
          rw [map_add, hz1 a ha, hz2 c hc, add_zero],
        fun hz => ⟨fun a ha => hz a (Submodule.mem_sup_left ha), fun c hc => hz c (Submodule.mem_sup_right hc)⟩⟩
    rw [h3]
  have hrn12 := hker_snd (W₁ ⊓ W₂); rw [hmap_eq, Submodule.finrank_map_subtype_eq, hinfW0] at hrn12; have hdim_sup_perp := hdim_emb_perp (P₁ ⊔ P₂)
  have hdim_P12 := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂; have hrn1 := hker_snd W₁; have hrn2 := hker_snd W₂
  have hkerB_le : finrank K (LinearMap.ker B) ≤ finrank K P12 := Submodule.finrank_le _; have hrn1' : finrank K ↥(W₁ ⊓ stdW0 K b) + finrank K P₁ = b := hrn1.trans hd₁; have hrn2' : finrank K ↥(W₂ ⊓ stdW0 K b) + finrank K P₂ = b := hrn2.trans hd₂
  have hdim_P12' : finrank K ↥(P₁ ⊔ P₂) + finrank K P12 = finrank K P₁ + finrank K P₂ := hdim_P12; omega

/-! ### 3.2 Orthogonality Multiplicity Ceiling & Universal Odd-`b` `𝔽_q` Super-Constant Lower Bound -/

open Classical in
/-- Exact count `#{ z ∈ Q_b⁻¹(0) | ω_b(p, z) ≠ 0 } = (q - 1) * q^(2b - 2)` for `p ∈ Q_b⁻¹(0) \ {0}`. -/
private lemma hyperbolic_outside_perp_card {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    (p : (Fin b → K) × (Fin b → K)) (hpQ : hyperbolicQ K b p = 0) (hp0 : p ≠ 0) :
    (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) =>
      hyperbolicQ K b z = 0 ∧ hyperbolicPolar K b p z ≠ 0).card =
      (Fintype.card K - 1) * Fintype.card K ^ (2 * b - 2) := by
  classical
  let q := Fintype.card K; have hq_pos : 0 < q := Fintype.card_pos; let V := (Fin b → K) × (Fin b → K); let A : Finset V := Finset.univ.filter fun z : V => hyperbolicQ K b z = 0 ∧ hyperbolicPolar K b p z ≠ 0
  let B : Finset V := Finset.univ.filter fun w : V => hyperbolicPolar K b p w ≠ 0
  have hcard_mul : A.card * q = B.card := by
    have hbij : (A ×ˢ (Finset.univ : Finset K)).card = B.card := by
      refine Finset.card_bij (fun x _ => x.1 + x.2 • p) ?_ ?_ ?_
      · rintro ⟨z, t⟩ hx
        have hz := (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [map_add, map_smul, smul_eq_mul, hyperbolicPolar_self, hpQ, mul_zero, mul_zero, add_zero]; exact hz.2
      · rintro ⟨z₁, t₁⟩ hx₁ ⟨z₂, t₂⟩ hx₂ hEq
        have hz₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hx₁).1).2; have hz₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hx₂).1).2
        have hQ1 : hyperbolicQ K b (z₁ + t₁ • p) = t₁ * hyperbolicPolar K b p z₁ := by
          rw [hyperbolicQ_add, hz₁.1, zero_add, hyperbolicQ_smul, hpQ, mul_zero, add_zero,
            map_smul, smul_eq_mul, hyperbolicPolar_symm]
        have hQ2 : hyperbolicQ K b (z₂ + t₂ • p) = t₂ * hyperbolicPolar K b p z₂ := by
          rw [hyperbolicQ_add, hz₂.1, zero_add, hyperbolicQ_smul, hpQ, mul_zero, add_zero,
            map_smul, smul_eq_mul, hyperbolicPolar_symm]
        have hpol_eq : hyperbolicPolar K b p z₁ = hyperbolicPolar K b p z₂ := by have h1 := congrArg (hyperbolicPolar K b p) hEq; simp only [map_add, map_smul, smul_eq_mul, hyperbolicPolar_self, hpQ, mul_zero, add_zero] at h1; exact h1
        have ht : t₁ = t₂ := by have hQeq := congrArg (hyperbolicQ K b) hEq; rw [hQ1, hQ2, hpol_eq] at hQeq; exact mul_right_cancel₀ hz₂.2 hQeq
        subst ht; exact Prod.ext (add_right_cancel hEq) rfl
      · intro w hwB; have hw := (Finset.mem_filter.mp hwB).2; let t : K := hyperbolicQ K b w / hyperbolicPolar K b p w
        refine ⟨(w - t • p, t),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Finset.mem_univ _⟩,
          sub_add_cancel w (t • p)⟩
        · have hsub : w - t • p = w + (-t) • p := by rw [sub_eq_add_neg, neg_smul]
          rw [hsub, hyperbolicQ_add, hyperbolicQ_smul, hpQ, mul_zero, add_zero,
            map_smul, smul_eq_mul, hyperbolicPolar_symm]
          simp only [t, neg_mul, div_mul_cancel₀ _ hw, add_neg_cancel]
        · rw [map_sub, map_smul, smul_eq_mul, hyperbolicPolar_self, hpQ, mul_zero, mul_zero, sub_zero]; exact hw
    simpa [Finset.card_product, q] using hbij
  have hB_card : B.card = (q - 1) * q ^ (2 * b - 1) := by
    let L : V →ₗ[K] K := hyperbolicPolar K b p; have hL_ne : L ≠ 0 := fun h0 => hp0 (hyperbolicPolar_nondegen p fun z => congrArg (fun f => f z) h0)
    have hL_surj : Function.Surjective L := by
      have hex : ∃ v : V, L v ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      obtain ⟨v, hv⟩ := hex; intro c; exact ⟨(c * (L v)⁻¹) • v, by simp [mul_assoc, inv_mul_cancel₀ hv]⟩
    have hker_dim : finrank K (LinearMap.ker L) = 2 * b - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self] at hrn; have hV : finrank K V = 2 * b := by simp [V]; ring
      omega
    have hker_card : (Finset.univ.filter fun w : V => hyperbolicPolar K b p w = 0).card = q ^ (2 * b - 1) := by
      have h1 : (Finset.univ.filter fun w : V => hyperbolicPolar K b p w = 0).card = Fintype.card (LinearMap.ker L) :=
        (Fintype.card_subtype (· ∈ LinearMap.ker L)).symm
      rw [h1, Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L), hker_dim]
    have hcomp := card_filter_add_not (Finset.univ : Finset V) (fun w => hyperbolicPolar K b p w = 0)
    have hV_card : (Finset.univ : Finset V).card = q ^ (2 * b) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_add]; congr 1; omega
    rw [hV_card, hker_card] at hcomp
    have hpow : q ^ (2 * b) = q * q ^ (2 * b - 1) := by
      conv_lhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ']
    have hZ : ((B.card : ℕ) : ℤ) = (((q - 1) * q ^ (2 * b - 1) : ℕ) : ℤ) := by
      have hcompZ : (q ^ (2 * b - 1) : ℤ) + (B.card : ℤ) = (q : ℤ) * (q ^ (2 * b - 1) : ℤ) := by
        exact_mod_cast (hpow ▸ hcomp)
      simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q from hq_pos), Nat.cast_one]; push_cast at hcompZ ⊢; linarith
    exact_mod_cast hZ
  rw [hB_card] at hcard_mul
  have hpow : q ^ (2 * b - 1) = q ^ (2 * b - 2) * q := by
    conv_lhs => rw [show 2 * b - 1 = (2 * b - 2) + 1 by omega, pow_succ]
  rw [hpow, ← mul_assoc] at hcard_mul; exact Nat.eq_of_mul_eq_mul_right hq_pos hcard_mul

open Classical in
/-- Exact count `#{ z ∈ W | ω_b(p, z) ≠ 0 } = 0` if `p ∈ W`, else `(q - 1) * q^(b - 1)`. -/
private lemma hyperbolic_sheet_outside_perp_card {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    (W : Submodule K ((Fin b → K) × (Fin b → K))) (hdW : finrank K W = b)
    (hQ : ∀ w ∈ W, hyperbolicQ K b w = 0) (p : (Fin b → K) × (Fin b → K)) :
    (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) =>
      z ∈ W ∧ hyperbolicPolar K b p z ≠ 0).card =
      if p ∈ W then 0 else (Fintype.card K - 1) * Fintype.card K ^ (b - 1) := by
  classical
  let q := Fintype.card K; have hq_pos : 0 < q := Fintype.card_pos; have hiso : W ≤ hypPerp W := (hyperbolic_const_sheet_totally_isotropic 0 W 0 (by simpa using hQ)).1
  have hperp : hypPerp W = W := (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp W; omega)).symm; split_ifs with hpW
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro z _ ⟨hzW, hne⟩; exact hne (hiso hpW z hzW)
  · let L : W →ₗ[K] K := (hyperbolicPolar K b p).comp W.subtype; have hL_ne : L ≠ 0 := fun h0 => hpW (hperp ▸ fun w hw => congrArg (fun f => f ⟨w, hw⟩) h0)
    have hL_surj : Function.Surjective L := by
      have hex : ∃ w : W, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
      obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
    have hker_dim : finrank K (LinearMap.ker L) = b - 1 := by have hrn := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self, hdW] at hrn; omega
    have hcard_eq : (Finset.univ.filter fun z : (Fin b → K) × (Fin b → K) =>
        z ∈ W ∧ hyperbolicPolar K b p z ≠ 0).card = (Finset.univ.filter fun w : W => L w ≠ 0).card :=
      Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2.1⟩)
        (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨z, hzW⟩ hz => ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzW, (Finset.mem_filter.mp hz).2⟩, rfl⟩)
    rw [hcard_eq]
    have hker_card : (Finset.univ.filter fun w : W => L w = 0).card = q ^ (b - 1) := by
      have h1 : (Finset.univ.filter fun w : W => L w = 0).card = Fintype.card (LinearMap.ker L) :=
        (Fintype.card_subtype (· ∈ LinearMap.ker L)).symm
      rw [h1, Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L), hker_dim]
    have hcomp := card_filter_add_not (Finset.univ : Finset W) (fun w => L w = 0); rw [Finset.card_univ, Module.card_eq_pow_finrank (K := K) (V := W), hdW, hker_card] at hcomp
    have hpow : q ^ b = q * q ^ (b - 1) := by conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hZ : (((Finset.univ.filter fun w : W => L w ≠ 0).card : ℕ) : ℤ) =
        (((q - 1) * q ^ (b - 1) : ℕ) : ℤ) := by
      have hcompZ : (q ^ (b - 1) : ℤ) + ((Finset.univ.filter fun w : W => L w ≠ 0).card : ℤ) =
          (q : ℤ) * (q ^ (b - 1) : ℤ) := by exact_mod_cast (hpow ▸ hcomp)
      simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q from hq_pos), Nat.cast_one]; push_cast at hcompZ ⊢; linarith
    exact_mod_cast hZ

open Classical in
/-- Universal orthogonality multiplicity ceiling: `q^(b - 1) + m(p) ≤ |I|` for EVERY `p ∈ Q_b⁻¹(0) \ {0}`! -/
private lemma hyperbolic_linear_cover_mult_le {K : Type*} [Field K] [Fintype K] {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι) (W : ι → Submodule K ((Fin b → K) × (Fin b → K)))
    (hdim : ∀ α ∈ I, finrank K (W α) = b)
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K b w = 0)
    (hcov : ∀ z : (Fin b → K) × (Fin b → K), hyperbolicQ K b z = 0 → ∃ α ∈ I, z ∈ W α)
    (p : (Fin b → K) × (Fin b → K)) (hpQ : hyperbolicQ K b p = 0) (hp0 : p ≠ 0) :
    Fintype.card K ^ (b - 1) + (I.filter fun α => p ∈ W α).card ≤ I.card := by
  classical
  let q := Fintype.card K; have hq2 : 2 ≤ q := Fintype.one_lt_card; let Ep : Finset ((Fin b → K) × (Fin b → K)) := Finset.univ.filter fun z => hyperbolicQ K b z = 0 ∧ hyperbolicPolar K b p z ≠ 0; let Iout : Finset ι := I.filter fun α => p ∉ W α
  have hEp_cov : Ep ⊆ Iout.biUnion fun α =>
      Finset.univ.filter fun z => z ∈ W α ∧ hyperbolicPolar K b p z ≠ 0 := by
    intro z hz; have hz' := (Finset.mem_filter.mp hz).2; obtain ⟨α, hαI, hzW⟩ := hcov z hz'.1
    have hp_not : p ∉ W α := fun hpW =>
      hz'.2 ((hyperbolic_const_sheet_totally_isotropic 0 (W α) 0 (by simpa using hQ α hαI)).1 hpW z hzW)
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hp_not⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzW, hz'.2⟩⟩
  have hcard_le : Ep.card ≤ Iout.card * ((q - 1) * q ^ (b - 1)) := by
    calc Ep.card
        ≤ (Iout.biUnion fun α => Finset.univ.filter fun z => z ∈ W α ∧ hyperbolicPolar K b p z ≠ 0).card :=
          Finset.card_le_card hEp_cov
      _ ≤ ∑ α ∈ Iout, (Finset.univ.filter fun z => z ∈ W α ∧ hyperbolicPolar K b p z ≠ 0).card :=
          Finset.card_biUnion_le
      _ = ∑ _α ∈ Iout, ((q - 1) * q ^ (b - 1)) := Finset.sum_congr rfl fun α hα => by
          have hα' := Finset.mem_filter.mp hα
          rw [hyperbolic_sheet_outside_perp_card hb (W α) (hdim α hα'.1) (hQ α hα'.1) p]
          simp only [hα'.2, ↓reduceIte]; rfl
      _ = Iout.card * ((q - 1) * q ^ (b - 1)) := by simp
  rw [hyperbolic_outside_perp_card hb p hpQ hp0] at hcard_le; have hpow : q ^ (2 * b - 2) = q ^ (b - 1) * q ^ (b - 1) := by rw [← pow_add]; congr 1; omega
  change (q - 1) * q ^ (2 * b - 2) ≤ _ at hcard_le; rw [hpow] at hcard_le
  have hIout_ge : q ^ (b - 1) ≤ Iout.card := Nat.le_of_mul_le_mul_right
    (by have heq : q ^ (b - 1) * ((q - 1) * q ^ (b - 1)) = (q - 1) * (q ^ (b - 1) * q ^ (b - 1)) := by ring
        rw [heq]; exact hcard_le)
    (Nat.mul_pos (by omega) (Nat.pow_pos Fintype.card_pos))
  have hpart := card_filter_add_not I (fun α => p ∈ W α); change (I.filter fun α => p ∈ W α).card + Iout.card = I.card at hpart; change q ^ (b - 1) + (I.filter fun α => p ∈ W α).card ≤ I.card; omega

/-- **`[ADVANCE B1.2]` Universal Odd-`b` Linear Cover Inequality Over Every Finite Field `𝔽_q` (`b = 2k + 1`):**
  `N * (N - 2) * (q - 1) ≤ 2 * (N - q^{2k}) * (N - q^{2k} - 1) * (q^{2k+1} - 1)`
proving **`cover_linear(Q_{2k+1}⁻¹(0), 𝔽_q) ≥ q^{2k} + Ω(q^k)`**! -/
theorem hyperbolic_odd_fq_linear_cover_ineq {K : Type*} [Field K] [Fintype K] {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} (I : Finset ι)
    (W : ι → Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
    (hQ : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K (2 * k + 1) w = 0)
    (hcov : ∀ z : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) z = 0 → ∃ α ∈ I, z ∈ W α) :
    let q := Fintype.card K; let N := I.card
    q ^ (2 * k) + 1 ≤ N ∧
    N * (N - 2) * (q - 1) ≤
      2 * (N - q ^ (2 * k)) * (N - q ^ (2 * k) - 1) * (q ^ (2 * k + 1) - 1) := by
  classical
  let b := 2 * k + 1; let q := Fintype.card K; let N := I.card; have hb : 1 ≤ b := by omega
  have hq2 : 2 ≤ q := Fintype.one_lt_card; have hq_pos : 0 < q := Fintype.card_pos
  have hext : ∀ α : ι, ∃ W' : Submodule K ((Fin b → K) × (Fin b → K)),
      α ∈ I → finrank K W' = b ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ K b w = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_linear_extends_to_max (W α) (hQ α hα); exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext; have hcov' : ∀ z : (Fin b → K) × (Fin b → K), hyperbolicQ K b z = 0 → ∃ α ∈ I, z ∈ W' α := fun z hz => by obtain ⟨α, hα, hzW⟩ := hcov z hz; exact ⟨α, hα, (hW' α hα).2.1 hzW⟩
  let Fnz : Finset ((Fin b → K) × (Fin b → K)) := Finset.univ.filter fun p => hyperbolicQ K b p = 0 ∧ p ≠ 0
  have hFnz_card : Fnz.card = (q ^ (2 * k) + 1) * (q ^ b - 1) := by
    have hF0 := hyperbolic_fiber0_card_general (K := K) hb
    have h0_mem : (0 : (Fin b → K) × (Fin b → K)) ∈
        Finset.univ.filter (fun p : (Fin b → K) × (Fin b → K) => hyperbolicQ K b p = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : Fnz = (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) =>
        hyperbolicQ K b p = 0).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0, show b - 1 = 2 * k by omega]; have hqb : q ^ b = q ^ (2 * k) * q := by rw [show b = 2 * k + 1 by rfl, pow_succ]
    have h1 : 1 ≤ q ^ b := Nat.one_le_pow b q hq_pos; have h2 : 1 ≤ q ^ (2 * k) * (q ^ b + q - 1) := Nat.mul_pos (Nat.one_le_pow _ q hq_pos) (by omega)
    have hZ : ((q ^ (2 * k) * (q ^ b + q - 1) - 1 : ℕ) : ℤ) = (((q ^ (2 * k) + 1) * (q ^ b - 1) : ℕ) : ℤ) := by
      simp only [Nat.cast_sub h2, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1, Nat.cast_one]; have hsubq : ((q ^ b + q - 1 : ℕ) : ℤ) = (q ^ b : ℤ) + (q : ℤ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q ^ b + q)]; push_cast; ring
      rw [hsubq]; have hqbZ : ((q ^ b : ℕ) : ℤ) = ((q ^ (2 * k) : ℕ) : ℤ) * (q : ℤ) := by exact_mod_cast hqb
      push_cast at hqbZ ⊢; nlinarith
    exact_mod_cast hZ
  have hsheet_nz_card : ∀ α ∈ I, (Fnz.filter fun p => p ∈ W' α).card = q ^ b - 1 := fun α hα => by
    have hsub : (Fnz.filter fun p => p ∈ W' α) =
        (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ W' α).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; exact ⟨fun ⟨⟨_, hp0⟩, hpW⟩ => ⟨hp0, hpW⟩, fun ⟨hp0, hpW⟩ => ⟨⟨(hW' α hα).2.2 p hpW, hp0⟩, hpW⟩⟩
    rw [hsub, card_sub_nz (W' α), (hW' α hα).1]
  let m : ((Fin b → K) × (Fin b → K)) → ℕ := fun p => (I.filter fun α => p ∈ W' α).card
  have hm_ge1 : ∀ p ∈ Fnz, 1 ≤ m p := fun p hp => by obtain ⟨α, hα, hpW⟩ := hcov' p (Finset.mem_filter.mp hp).2.1; exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpW⟩⟩
  have hN_ge : q ^ (2 * k) + 1 ≤ N := by
    let p0 : (Fin b → K) × (Fin b → K) := (Pi.single ⟨0, by omega⟩ 1, 0)
    have hp0F : p0 ∈ Fnz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p0, hyperbolicQ, dotProduct],
      fun h0 => by have h1 := congrFun (congrArg Prod.fst h0) ⟨0, by omega⟩; simp [p0] at h1⟩
    have hle := hyperbolic_linear_cover_mult_le hb I W' (fun α hα => (hW' α hα).1)
      (fun α hα => (hW' α hα).2.2) hcov' p0 (Finset.mem_filter.mp hp0F).2.1 (Finset.mem_filter.mp hp0F).2.2
    have hm1 := hm_ge1 p0 hp0F; have hbm1 : b - 1 = 2 * k := by omega
    change q ^ (b - 1) + m p0 ≤ N at hle; rw [hbm1] at hle; omega
  refine ⟨hN_ge, ?_⟩
  let c := N - q ^ (2 * k)
  have hm_le_c : ∀ p ∈ Fnz, m p ≤ c := fun p hp => by
    have hle := hyperbolic_linear_cover_mult_le hb I W' (fun α hα => (hW' α hα).1)
      (fun α hα => (hW' α hα).2.2) hcov' p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    change q ^ (b - 1) + m p ≤ N at hle; rw [show b - 1 = 2 * k by omega] at hle; omega
  have hsum_m : ∑ p ∈ Fnz, m p = N * (q ^ b - 1) := by rw [sum_mult_eq, Finset.sum_congr rfl hsheet_nz_card, Finset.sum_const, smul_eq_mul]
  have hsum_ex : ∑ p ∈ Fnz, (m p - 1) = (c - 1) * (q ^ b - 1) := by
    have hadd : ∑ p ∈ Fnz, (m p - 1) + Fnz.card = ∑ p ∈ Fnz, m p := by rw [show Fnz.card = ∑ _p ∈ Fnz, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm_ge1 p hp)
    rw [hsum_m, hFnz_card,
      show N * (q ^ b - 1) = (q ^ (2 * k) + 1) * (q ^ b - 1) + (c - 1) * (q ^ b - 1) by
        rw [← add_mul]; congr 1; omega] at hadd
    omega
  have hub : ∑ p ∈ Fnz, m p * (m p - 1) ≤ c * (c - 1) * (q ^ b - 1) := by
    calc ∑ p ∈ Fnz, m p * (m p - 1) ≤ ∑ p ∈ Fnz, c * (m p - 1) :=
          Finset.sum_le_sum fun p hp => Nat.mul_le_mul_right _ (hm_le_c p hp)
      _ = c * ∑ p ∈ Fnz, (m p - 1) := (Finset.mul_sum _ _ _).symm
      _ = c * (c - 1) * (q ^ b - 1) := by rw [hsum_ex]; ring
  let G : Finset ι := I.filter fun α => finrank K ↥(W' α ⊓ stdW0 K b) % 2 = 0; let L : Finset ι := I.filter fun α => ¬ (finrank K ↥(W' α ⊓ stdW0 K b) % 2 = 0); have hGL_card : G.card + L.card = N := card_filter_add_not I _
  have hsame_ge : ∀ α ∈ I, ∀ β ∈ I,
      finrank K ↥(W' α ⊓ stdW0 K b) % 2 = finrank K ↥(W' β ⊓ stdW0 K b) % 2 →
      q - 1 ≤ (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := fun α hα β hβ hpar => by
    have hodd := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hW' α hα).1 (hW' β hβ).1
      (hW' α hα).2.2 (hW' β hβ).2.2
    have hdim_ge1 : 1 ≤ finrank K ↥(W' α ⊓ W' β) := by
      have : finrank K ↥(W' α ⊓ W' β) % 2 = 1 := by omega
      omega
    have hsub : (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β) =
        (Finset.univ.filter fun p : (Fin b → K) × (Fin b → K) => p ∈ (W' α ⊓ W' β : Submodule K _)).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]; exact ⟨fun ⟨⟨_, hp0⟩, h1, h2⟩ => ⟨hp0, h1, h2⟩, fun ⟨hp0, h1, h2⟩ => ⟨⟨(hW' α hα).2.2 p h1, hp0⟩, h1, h2⟩⟩
    rw [hsub, card_sub_nz (W' α ⊓ W' β)]; have hqle : q ^ 1 ≤ q ^ finrank K ↥(W' α ⊓ W' β) := Nat.pow_le_pow_right hq_pos hdim_ge1; rw [pow_one] at hqle; change q - 1 ≤ q ^ finrank K ↥(W' α ⊓ W' β) - 1; omega
  have hfam_lb : ∀ S : Finset ι, S ⊆ I →
      (∀ α ∈ S, ∀ β ∈ S, finrank K ↥(W' α ⊓ stdW0 K b) % 2 = finrank K ↥(W' β ⊓ stdW0 K b) % 2) →
      S.card * (S.card - 1) * (q - 1) ≤
        ∑ α ∈ S, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := fun S hSI hpar => by
    calc S.card * (S.card - 1) * (q - 1)
        = ∑ α ∈ S, ∑ _β ∈ S.erase α, (q - 1) := by
            rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hα]]
            simp [mul_assoc]
      _ ≤ ∑ α ∈ S, ∑ β ∈ S.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card :=
          Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ =>
            hsame_ge α (hSI hα) β (hSI (Finset.mem_of_mem_erase hβ)) (hpar α hα β (Finset.mem_of_mem_erase hβ))
      _ ≤ ∑ α ∈ S, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase α hSI)
  have hlb_fam : (G.card * (G.card - 1) + L.card * (L.card - 1)) * (q - 1) ≤
      ∑ p ∈ Fnz, m p * (m p - 1) := by
    rw [sum_mult_pair_eq]
    have hsplit : ∑ α ∈ I, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        ∑ α ∈ G, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card +
        ∑ α ∈ L, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]; congr 1; ext α; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hsplit, add_mul]
    exact Nat.add_le_add
      (hfam_lb G (Finset.filter_subset _ _) fun α hα β hβ =>
        (Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm)
      (hfam_lb L (Finset.filter_subset _ _) fun α hα β hβ => by
        have h1 := (Finset.mem_filter.mp hα).2; have h2 := (Finset.mem_filter.mp hβ).2; omega)
  have hcs : N * (N - 2) ≤ 2 * (G.card * (G.card - 1) + L.card * (L.card - 1)) := by
    have hN2 : 2 ≤ N := by have : 1 ≤ q ^ (2 * k) := Nat.one_le_pow _ q hq_pos; omega
    have hZ : ((N * (N - 2) : ℕ) : ℤ) ≤ ((2 * (G.card * (G.card - 1) + L.card * (L.card - 1)) : ℕ) : ℤ) := by
      have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
        cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
      have hGLZ : (G.card : ℤ) + (L.card : ℤ) = (N : ℤ) := by exact_mod_cast hGL_card
      rw [Nat.cast_mul, Nat.cast_sub hN2, Nat.cast_mul, Nat.cast_add, hcase G.card, hcase L.card]
      push_cast; nlinarith [sq_nonneg ((G.card : ℤ) - (L.card : ℤ))]
    exact_mod_cast hZ
  have h1 := Nat.mul_le_mul_right (q - 1) hcs; have h2 : 2 * (G.card * (G.card - 1) + L.card * (L.card - 1)) * (q - 1) ≤ 2 * (c * (c - 1) * (q ^ b - 1)) := by have := Nat.mul_le_mul_left 2 (hlb_fam.trans hub); linarith
  have h3 := h1.trans h2; simpa [mul_assoc] using h3

/-- **`[ADVANCE B1.2B]` Universal Odd-`b` ALL-AFFINE Cover Inequality Over Every `𝔽_q` (`q ≥ 3`):** -/
theorem hyperbolic_odd_fq_affine_cover_ineq {K : Type*} [Field K] [Fintype K]
    (hK3 : ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1) {k : ℕ} (hk : 1 ≤ k)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K))
    (W : ι → Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K),
      hyperbolicQ K (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    let q := Fintype.card K; let N := I.card
    q ^ (2 * k) + 1 ≤ N ∧
    N * (N - 2) * (q - 1) ≤
      2 * (N - q ^ (2 * k)) * (N - q ^ (2 * k) - 1) * (q ^ (2 * k + 1) - 1) := by
  classical
  have hlift : ∀ α : ι, ∃ W' : Submodule K ((Fin (2 * k + 1) → K) × (Fin (2 * k + 1) → K)),
      α ∈ I → (∀ p ∈ affineSheetSet (z α) (W α), p ∈ W') ∧
        ∀ w ∈ W', hyperbolicQ K (2 * k + 1) w = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', _, hsub, hQ⟩ := hyperbolic_affine_sheet_lifts_to_linear hK3 (z α) (W α) (hin α hα); exact ⟨W', fun _ => ⟨hsub, hQ⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hlift
  exact hyperbolic_odd_fq_linear_cover_ineq hk I W'
    (fun α hα => (hW' α hα).2)
    (fun p hp => by obtain ⟨α, hα, hmem⟩ := hcov p hp; exact ⟨α, hα, (hW' α hα).1 p hmem⟩)

/-- **`[ADVANCE B1.2C]` Upgraded `Q_5⁻¹(0)` Lower Bound Over `𝔽₃` (`≥ 88`, Tightening `[83, 91]` → `[88, 91]`; prior `83` in `Track17.lean:5741`, `91` in `Track20.lean:5723`):** -/
theorem hyperbolic_b5_f3_cover_ge_88 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 3) × (Fin 5 → ZMod 3))
    (W : ι → Submodule (ZMod 3) ((Fin 5 → ZMod 3) × (Fin 5 → ZMod 3)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 3) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 3) × (Fin 5 → ZMod 3),
      hyperbolicQ (ZMod 3) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    88 ≤ I.card := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hge, hineq⟩ := hyperbolic_odd_fq_affine_cover_ineq ⟨(2 : ZMod 3), h20, h21⟩
    (k := 2) (by omega) I z W hin hcov
  rw [ZMod.card] at hge hineq; norm_num at hge hineq; by_contra hlt; push Not at hlt; have : I.card ≤ 87 := by omega
  interval_cases h : I.card <;> omega

/-- **`[ADVANCE B1.2D]` Upgraded `Q_5⁻¹(0)` Lower Bound Over `𝔽₄` (`≥ 267`, Tightening `[258, 274]` → `[267, 274]`; prior `258` in `Track17.lean:5741`, `274` in `Track20.lean:5723`):** -/
theorem hyperbolic_b5_f4_cover_ge_267 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → F4) × (Fin 5 → F4))
    (W : ι → Submodule F4 ((Fin 5 → F4) × (Fin 5 → F4)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → F4) × (Fin 5 → F4),
      hyperbolicQ F4 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    267 ≤ I.card := by
  obtain ⟨hge, hineq⟩ := hyperbolic_odd_fq_affine_cover_ineq ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
    (k := 2) (by omega) I z W hin hcov
  rw [F4.card_eq_four] at hge hineq; norm_num at hge hineq; by_contra hlt; push Not at hlt; have : I.card ≤ 266 := by omega
  interval_cases h : I.card <;> omega

open Classical in
/-- **`[ADVANCE B1.2E]` Upgraded `t`-Block `Q_5` `𝔽₄`-Sound `Res(⊕)` First-Capture Seam Cover (`≥ 267 · 257^{t - 1}`):** -/
theorem res_xor_f4_tblock_q5_seam_cover_ge {t n : ℕ} (ht : 1 ≤ t)
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
    (hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
    (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4)))
    (hsurj_var : ∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
      (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f)
    (hconf : ∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
      ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0) :
    267 * 257 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
      IsFirstCaptureSeamStep F4 F pf.lines u.1).card := by
  classical
  let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u =>
    IsFirstCaptureSeamStep F4 F pf.lines u.1
  have hpick : ∀ u : Fin pf.lines.length, ∃ z₀ : Fin n → F4, u ∈ I → z₀ ∈ sheet F4 pf.lines[u.1] := fun u => by
    by_cases hu : u ∈ I
    · obtain ⟨_, _, z₀, _, hz₀, _⟩ := (Finset.mem_filter.mp hu).2; exact ⟨z₀, fun _ => hz₀⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose z₀ hz₀ using hpick
  have hlb := hyperbolic_prod_cover_lb_general (K := F4) ⟨F4.omega, F4.omega_ne_zero, F4.omega_ne_one⟩
    (b := 5) (by omega) (L := 267) hyperbolic_b5_f4_cover_ge_267 t ht I
    (fun u => π (z₀ u)) (fun u => (clauseDir F4 pf.lines[u.1]).map π)
    (fun u hu w hw i => by
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hzv : z₀ u + v ∈ sheet F4 pf.lines[u.1] := by rw [(sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).1 (z₀ u) (hz₀ u hu)]; simpa using hv
      rw [show π (z₀ u) i + π v i = π (z₀ u + v) i by simp [map_add]]
      exact hconf u (Finset.mem_filter.mp hu).2 (z₀ u + v) hzv i)
    (fun f hf => by
      obtain ⟨z, hzV, rfl⟩ := hsurj_var f hf; obtain ⟨u, hu, p₀, q₀, _, _, _, _, _, hbin, hleak, _, hmin⟩ := seam_conservation_cover F4 F Clauses hsound pf z hzV; let uFin : Fin pf.lines.length := ⟨u, hu⟩
      have huI : uFin ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p₀, q₀, hbin⟩, hu, z, hzV, hleak.1.2, hmin⟩⟩; refine ⟨uFin, huI, ?_⟩
      have hdiff : z - z₀ uFin ∈ clauseDir F4 pf.lines[uFin.1] := ((sheet_eq_affine_and_codim_invariance F4 pf.lines[uFin.1]).1 (z₀ uFin) (hz₀ uFin huI) z).mp hleak.1.2
      rw [← map_sub]; exact Submodule.mem_map_of_mem hdiff)
  have h257 : Fintype.card F4 ^ (5 - 1) + 1 = 257 := by rw [F4.card_eq_four]; norm_num
  rwa [h257] at hlb

/-! ### 3.3 Exact `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20` (`[ADVANCE B1.3]`) -/

private lemma min_pair_sum_19 (a b : ℕ) (h : a + b = 19) :
    162 ≤ a * (a - 1) + b * (b - 1) := by
  have hZ : (162 : ℤ) ≤ ((a * (a - 1) + b * (b - 1) : ℕ) : ℤ) := by
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
    rw [Nat.cast_add, hcase a, hcase b]; have hab : (a : ℤ) + (b : ℤ) = 19 := by exact_mod_cast h
    have hne : (a : ℤ) - (b : ℤ) ≠ 0 := by omega
    have habs := Int.one_le_abs hne; nlinarith [sq_abs ((a : ℤ) - (b : ℤ))]
  exact_mod_cast hZ

private lemma q5_f2_linear19_arith_cases (g l eG eL e2 c0 c1 c2 c3 IG IL : ℕ)
    (hgl : g + l = 19)
    (hbal : g * (g - 1) + l * (l - 1) + 12 * eG + 12 * eL + 6 * e2 = 186)
    (hc : c0 + c1 + c2 + c3 = 31)
    (hIG : IG = c1 + 2 * c2 + 3 * c3) (hIL : IL = 3 * c0 + 2 * c1 + c2)
    (hGG : 2 * c2 + 6 * c3 = g * (g - 1) + 12 * eG)
    (hLL : 2 * c1 + 6 * c0 = l * (l - 1) + 12 * eL)
    (hGL : 4 * (c1 + c2) = 6 * e2) (hmod : IG % 6 = g % 6) :
    (g = 12 ∧ l = 7 ∧ eG = 0 ∧ eL = 1 ∧ e2 = 0 ∧ IG = 66 ∧ IL = 27) ∨
    (g = 12 ∧ l = 7 ∧ eG = 1 ∧ eL = 0 ∧ e2 = 0 ∧ IG = 72 ∧ IL = 21 ∧ c0 = 7 ∧ c1 = 0 ∧ c2 = 0) ∨
    (g = 9 ∧ l = 10 ∧ eG = 0 ∧ eL = 1 ∧ e2 = 2 ∧ IG = 39 ∧ IL = 54) ∨
    (g = 9 ∧ l = 10 ∧ eG = 1 ∧ eL = 0 ∧ e2 = 2 ∧ IG = 45 ∧ IL = 48) := by
  have hg_rng : 6 ≤ g ∧ g ≤ 13 := by
    have h186 : g * (g - 1) + l * (l - 1) ≤ 186 := by omega
    have hZ : ((g * (g - 1) + l * (l - 1) : ℕ) : ℤ) ≤ 186 := by exact_mod_cast h186
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ x => simp [Nat.cast_add]; ring
    rw [Nat.cast_add, hcase g, hcase l] at hZ; have hglZ : (g : ℤ) + (l : ℤ) = 19 := by exact_mod_cast hgl
    have : 6 ≤ (g : ℤ) ∧ (g : ℤ) ≤ 13 := by constructor <;> nlinarith
    omega
  obtain ⟨hg1, hg2⟩ := hg_rng; have hl : l = 19 - g := by omega
  subst hl
  interval_cases g
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · have heG_le : eG ≤ 2 := by omega
    have heL_le : eL ≤ 2 := by omega
    interval_cases eG <;> interval_cases eL
    · exfalso; omega
    · right; right; left; refine ⟨rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
    · exfalso; omega
    · right; right; right; refine ⟨rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · have heG_le : eG ≤ 1 := by omega
    interval_cases eG
    · left; refine ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega⟩
    · right; left; refine ⟨rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exfalso; omega

open Classical in
/-- Stage 1 of `ip_f2_b5_linear_cover_exact_20`: any 19-sheet maximal totally singular cover of
`Q_5⁻¹(0)` over `𝔽₂` possesses a unique 5-dimensional totally singular concentration space `Wstar`
with multiplicity `3` on `Wstar \ {0}` and multiplicity `1` on `(Q_5⁻¹(0) \ {0}) \ Wstar`. -/
private lemma ip_f2_b5_linear19_extract_Wstar {ι : Type*} (I : Finset ι)
    (W' : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hcard19 : I.card = 19)
    (hdim5 : ∀ α ∈ I, finrank (ZMod 2) (W' α) = 5)
    (hQ' : ∀ α ∈ I, ∀ w ∈ W' α, hyperbolicQ (ZMod 2) 5 w = 0)
    (hcov' : ∀ z : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ α ∈ I, z ∈ W' α) :
    ∃ Wstar : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)),
      finrank (ZMod 2) Wstar = 5 ∧
      (∀ w ∈ Wstar, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)), hyperbolicQ (ZMod 2) 5 p = 0 → p ≠ 0 →
        (I.filter fun α => p ∈ W' α).card = if p ∈ Wstar then 3 else 1) := by
  classical
  let Fnz : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) 5 p = 0 ∧ p ≠ 0
  have hFnz_card : Fnz.card = 527 := by
    have hF0 : (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => hyperbolicQ (ZMod 2) 5 p = 0).card = 528 := by
      have h := hyperbolic_fiber0_card_general (K := ZMod 2) (b := 5) (by omega); rw [ZMod.card] at h; norm_num at h; rw [← h]; congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0_mem : (0 : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) ∈ Finset.univ.filter (fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => hyperbolicQ (ZMod 2) 5 p = 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hyperbolicQ, dotProduct]⟩
    have herase : Fnz = (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => hyperbolicQ (ZMod 2) 5 p = 0).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [herase, Finset.card_erase_of_mem h0_mem, hF0]
  have hW'_nz : ∀ α ∈ I, (Fnz.filter fun p => p ∈ W' α).card = 31 := fun α hα => by
    have hsub : (Fnz.filter fun p => p ∈ W' α) = (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => p ∈ W' α).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; exact ⟨fun ⟨⟨_, hp0⟩, hpW⟩ => ⟨hp0, hpW⟩, fun ⟨hp0, hpW⟩ => ⟨⟨hQ' α hα p hpW, hp0⟩, hpW⟩⟩
    rw [hsub, card_sub_nz (W' α), hdim5 α hα, ZMod.card]; norm_num
  have hinter_card : ∀ α ∈ I, ∀ β ∈ I,
      (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ W' β) - 1 := fun α hα β _ => by
    have hsub : (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β) =
        (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => p ∈ (W' α ⊓ W' β : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))).erase 0 := by
      ext p; simp only [Fnz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]; exact ⟨fun ⟨⟨_, hp0⟩, h1, h2⟩ => ⟨hp0, h1, h2⟩, fun ⟨hp0, h1, h2⟩ => ⟨⟨hQ' α hα p h1, hp0⟩, h1, h2⟩⟩
    rw [hsub, card_sub_nz (W' α ⊓ W' β), ZMod.card]
  let m : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (I.filter fun α => p ∈ W' α).card
  have hm_ge1 : ∀ p ∈ Fnz, 1 ≤ m p := fun p hp => by obtain ⟨α, hα, hpW⟩ := hcov' p (Finset.mem_filter.mp hp).2.1; exact Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpW⟩⟩
  have hm_le3 : ∀ p ∈ Fnz, m p ≤ 3 := fun p hp => by
    have hle := hyperbolic_linear_cover_mult_le (b := 5) (by omega) I W' hdim5 hQ' hcov' p
      (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
    change Fintype.card (ZMod 2) ^ 4 + m p ≤ I.card at hle; rw [ZMod.card, hcard19] at hle; norm_num at hle; omega
  have hsum_m : ∑ p ∈ Fnz, m p = 589 := by rw [sum_mult_eq, Finset.sum_congr rfl hW'_nz, Finset.sum_const, smul_eq_mul, hcard19]
  let n2 := (Fnz.filter fun p => m p = 2).card; let n3 := (Fnz.filter fun p => m p = 3).card
  have hsum_ex : ∑ p ∈ Fnz, (m p - 1) = 62 := by
    have hadd : ∑ p ∈ Fnz, (m p - 1) + Fnz.card = ∑ p ∈ Fnz, m p := by rw [show Fnz.card = ∑ _p ∈ Fnz, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (hm_ge1 p hp)
    omega
  have hn23_ex : n2 + 2 * n3 = 62 := by
    have ht : ∀ p ∈ Fnz, m p - 1 = (if m p = 2 then 1 else 0) + 2 * (if m p = 3 then 1 else 0) := fun p hp => by have := hm_ge1 p hp; have := hm_le3 p hp; split_ifs <;> omega
    have h1 : ∑ p ∈ Fnz, (m p - 1) = n2 + 2 * n3 := by rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter]
    omega
  have hsum_mm : ∑ p ∈ Fnz, m p * (m p - 1) = 2 * n2 + 6 * n3 := by
    have ht : ∀ p ∈ Fnz, m p * (m p - 1) =
        2 * (if m p = 2 then 1 else 0) + 6 * (if m p = 3 then 1 else 0) := fun p hp => by
      have h1 := hm_ge1 p hp; have h3 := hm_le3 p hp; interval_cases h : m p <;> simp
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.card_filter, ← Finset.card_filter]
  have hn3_ge19 : 19 ≤ n3 := by
    let G0 := I.filter fun α => finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0; let L0 := I.filter fun α => ¬ (finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0); have hGL0 : G0.card + L0.card = 19 := by rw [card_filter_add_not, hcard19]
    have hGL0_u : G0 ∪ L0 = I := Finset.ext fun α => by simp only [G0, L0, Finset.mem_union, Finset.mem_filter]; exact ⟨fun h => h.elim And.left And.left, fun h => by by_cases hp : finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = 0 <;> simp [h, hp]⟩
    have hsplit : ∑ α ∈ I, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        ∑ α ∈ G0, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card +
        ∑ α ∈ L0, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := by
      rw [← hGL0_u, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), hGL0_u]
    have hfam_ge : ∀ S : Finset ι, S ⊆ I →
        (∀ α ∈ S, ∀ β ∈ S, finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 =
          finrank (ZMod 2) ↥(W' β ⊓ stdW0 (ZMod 2) 5) % 2) →
        S.card * (S.card - 1) ≤ ∑ α ∈ S, ∑ β ∈ I.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := fun S hSI hpar => by
      calc S.card * (S.card - 1) = ∑ α ∈ S, (S.erase α).card := by
            rw [Finset.sum_congr rfl fun α hα => Finset.card_erase_of_mem hα, Finset.sum_const, smul_eq_mul]
        _ = ∑ α ∈ S, ∑ _β ∈ S.erase α, 1 := Finset.sum_congr rfl fun _ _ => by simp
        _ ≤ ∑ α ∈ S, ∑ β ∈ S.erase α, (Fnz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card :=
            Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => by
              have hβS := Finset.mem_of_mem_erase hβ
              rw [hinter_card α (hSI hα) β (hSI hβS)]
              have hodd := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hdim5 α (hSI hα)) (hdim5 β (hSI hβS))
                (hQ' α (hSI hα)) (hQ' β (hSI hβS))
              have hpeq := hpar α hα β hβS
              have hpos : 1 ≤ finrank (ZMod 2) ↥(W' α ⊓ W' β) := by omega
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hpos; omega
        _ ≤ _ := Finset.sum_le_sum fun α _ => Finset.sum_le_sum_of_subset (Finset.erase_subset_erase α hSI)
    have hG_ge := hfam_ge G0 (Finset.filter_subset _ _) fun α hα β hβ =>
      (Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm
    have hL_ge := hfam_ge L0 (Finset.filter_subset _ _) fun α hα β hβ => by have := (Finset.mem_filter.mp hα).2; have := (Finset.mem_filter.mp hβ).2; omega
    have h162 := min_pair_sum_19 G0.card L0.card hGL0; have hdc := sum_mult_pair_eq Fnz I (fun p α => p ∈ W' α); change ∑ p ∈ Fnz, m p * (m p - 1) = _ at hdc; omega
  let T : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := Fnz.filter fun p => m p = 3; have hT_card : T.card = n3 := rfl
  have hT_ortho_m1 : ∀ p ∈ T, ∀ q ∈ Fnz, hyperbolicPolar (ZMod 2) 5 p q ≠ 0 → m q = 1 := fun p hpT q hqF hpol => by
    have hpF := (Finset.mem_filter.mp hpT).1; have hmp : m p = 3 := (Finset.mem_filter.mp hpT).2; let Ep : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := Finset.univ.filter fun z => hyperbolicQ (ZMod 2) 5 z = 0 ∧ hyperbolicPolar (ZMod 2) 5 p z ≠ 0
    let Iout : Finset ι := I.filter fun α => p ∉ W' α; have hIout_card : Iout.card = 16 := by have := card_filter_add_not I (fun α => p ∈ W' α); change m p + Iout.card = I.card at this; omega
    have hEp_card : Ep.card = 256 := by
      have h := hyperbolic_outside_perp_card (K := ZMod 2) (b := 5) (by omega) p
        (Finset.mem_filter.mp hpF).2.1 (Finset.mem_filter.mp hpF).2.2
      rw [ZMod.card] at h; norm_num at h; exact h
    have hEp_sub : Ep ⊆ Fnz := fun z hz => by have hz' := (Finset.mem_filter.mp hz).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'.1, fun h0 => by subst h0; exact hz'.2 (by simp)⟩
    have hsum_Ep : ∑ z ∈ Ep, m z = 256 := by
      have h1 : ∀ z ∈ Ep, m z = (Iout.filter fun α => z ∈ W' α).card := fun z hz =>
        congrArg Finset.card (Finset.ext fun α => by
          simp only [Iout, Finset.mem_filter]
          exact ⟨fun ⟨hαI, hzW⟩ => ⟨⟨hαI, fun hpW => (Finset.mem_filter.mp hz).2.2
            ((hyperbolic_const_sheet_totally_isotropic 0 (W' α) 0 (by simpa using hQ' α hαI)).1 hpW z hzW)⟩, hzW⟩,
            fun ⟨⟨hαI, _⟩, hzW⟩ => ⟨hαI, hzW⟩⟩)
      rw [Finset.sum_congr rfl h1, sum_mult_eq]
      have h2 : ∀ α ∈ Iout, (Ep.filter fun z => z ∈ W' α).card = 16 := fun α hα => by
        have hα' := Finset.mem_filter.mp hα; have hsheet := hyperbolic_sheet_outside_perp_card (b := 5) (by omega) (W' α) (hdim5 α hα'.1) (hQ' α hα'.1) p
        simp only [hα'.2, ↓reduceIte, ZMod.card] at hsheet; norm_num at hsheet; rw [← hsheet]; refine congrArg Finset.card (Finset.ext fun z => ?_)
        simp only [Ep, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun ⟨⟨_, hne⟩, hzW⟩ => ⟨hzW, hne⟩, fun ⟨hzW, hne⟩ => ⟨⟨hQ' α hα'.1 z hzW, hne⟩, hzW⟩⟩
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hIout_card]
    have hsum_ex_Ep : ∑ z ∈ Ep, (m z - 1) = 0 := by
      have hadd : ∑ z ∈ Ep, (m z - 1) + Ep.card = ∑ z ∈ Ep, m z := by rw [show Ep.card = ∑ _z ∈ Ep, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z hz => Nat.sub_add_cancel (hm_ge1 z (hEp_sub hz))
      omega
    have hq0 := (Finset.sum_eq_zero_iff.mp hsum_ex_Ep) q
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hqF).2.1, hpol⟩)
    have hq1 := hm_ge1 q hqF; omega
  let Wstar : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := Submodule.span (ZMod 2) (T : Set ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
  have hWstar_iso : Wstar ≤ hypPerp Wstar := fun u hu v hv => by
    have hT_iso : ∀ p ∈ T, ∀ q ∈ T, hyperbolicPolar (ZMod 2) 5 p q = 0 := fun p hp q hq => by by_contra hne; have hm1 := hT_ortho_m1 p hp q (Finset.mem_filter.mp hq).1 hne; have hm3 : m q = 3 := (Finset.mem_filter.mp hq).2; omega
    refine Submodule.span_induction (p := fun x _ => hyperbolicPolar (ZMod 2) 5 x v = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add, LinearMap.add_apply, h1, h2, add_zero])
      (fun _ _ _ hx => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]) hu
    intro x hx
    exact Submodule.span_induction (p := fun y _ => hyperbolicPolar (ZMod 2) 5 x y = 0)
      (fun y hy => hT_iso x hx y hy) (by simp)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun _ _ _ hy => by rw [map_smul, smul_eq_mul, hy, mul_zero]) hv
  have hWstar_dim : finrank (ZMod 2) Wstar = 5 := by
    have hle5 : finrank (ZMod 2) Wstar ≤ 5 := by have h1 := Submodule.finrank_mono hWstar_iso; have h2 := finrank_add_finrank_hypPerp Wstar; omega
    have hcard_ge20 : 20 ≤ Fintype.card Wstar := by
      have h0notT : (0 : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) ∉ T := fun h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2 rfl
      have hsub : insert (0 : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) T ⊆ Finset.univ.filter fun v : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => v ∈ Wstar := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases Finset.mem_insert.mp hv with rfl | hvT
          · exact Wstar.zero_mem
          · exact Submodule.subset_span hvT⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h0notT, hT_card, (Fintype.card_subtype (· ∈ Wstar)).symm] at h2; omega
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Wstar), ZMod.card] at hcard_ge20; by_contra hne5; have : 2 ^ finrank (ZMod 2) Wstar ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega); omega
  have hWstar_perp : hypPerp Wstar = Wstar := (Submodule.eq_of_le_of_finrank_eq hWstar_iso (by have h := finrank_add_finrank_hypPerp Wstar; omega)).symm
  have hout_m1 : ∀ q ∈ Fnz, q ∉ Wstar → m q = 1 := fun q hqF hqnot => by
    have hex : ∃ p ∈ T, hyperbolicPolar (ZMod 2) 5 p q ≠ 0 := by
      by_contra hall; push Not at hall; apply (show q ∉ hypPerp Wstar by rwa [hWstar_perp]); intro v hv; rw [hyperbolicPolar_symm]
      exact Submodule.span_induction (p := fun x _ => hyperbolicPolar (ZMod 2) 5 x q = 0)
        (fun x hx => hall x hx) (by simp)
        (fun _ _ _ _ h1 h2 => by rw [map_add, LinearMap.add_apply, h1, h2, add_zero])
        (fun _ _ _ hx => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]) hv
    obtain ⟨p, hpT, hne⟩ := hex; exact hT_ortho_m1 p hpT q hqF hne
  let WstarNz : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := (Finset.univ.filter fun v : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => v ∈ Wstar).erase 0
  have hWstarNz_card : WstarNz.card = 31 := by rw [card_sub_nz Wstar, hWstar_dim, ZMod.card]; norm_num
  have hsum_in_Wstar : ∑ p ∈ Fnz.filter (· ∈ Wstar), (m p - 1) = 62 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Fnz (· ∈ Wstar) (fun p => m p - 1)).symm
    have hzero : ∑ p ∈ Fnz.filter (· ∉ Wstar), (m p - 1) = 0 := Finset.sum_eq_zero fun q hq => by have hq' := Finset.mem_filter.mp hq; simp [hout_m1 q hq'.1 hq'.2]
    omega
  have hFW_eq : Fnz.filter (· ∈ Wstar) = WstarNz := by
    have hsub : Fnz.filter (· ∈ Wstar) ⊆ WstarNz := fun p hp => by have hp' := Finset.mem_filter.mp hp; exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp'.1).2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩⟩
    have hub_ex : ∑ p ∈ Fnz.filter (· ∈ Wstar), (m p - 1) ≤ (Fnz.filter (· ∈ Wstar)).card * 2 := by
      calc ∑ p ∈ Fnz.filter (· ∈ Wstar), (m p - 1) ≤ ∑ _p ∈ Fnz.filter (· ∈ Wstar), 2 :=
            Finset.sum_le_sum fun p hp => by have := hm_le3 p (Finset.mem_filter.mp hp).1; omega
        _ = (Fnz.filter (· ∈ Wstar)).card * 2 := by simp
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hWstar_Q : ∀ w ∈ Wstar, hyperbolicQ (ZMod 2) 5 w = 0 := fun w hw => by
    by_cases hw0 : w = 0
    · subst hw0; simp [hyperbolicQ, dotProduct]
    · have hwNz : w ∈ WstarNz := Finset.mem_erase.mpr ⟨hw0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hFW_eq ▸ hwNz)).1).2.1
  have hm_Wstar3 : ∀ p ∈ WstarNz, m p = 3 := by
    have hsum2 : ∑ p ∈ WstarNz, (2 - (m p - 1)) = 0 := by
      have h1 : ∑ p ∈ WstarNz, (2 - (m p - 1)) + ∑ p ∈ WstarNz, (m p - 1) = ∑ _p ∈ WstarNz, 2 := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => by have := hm_le3 p (Finset.mem_filter.mp (hFW_eq ▸ hp)).1; omega
      have h31 : (∑ _p ∈ WstarNz, 2) = 62 := by simp [hWstarNz_card]
      rw [← hFW_eq] at h1; rw [hsum_in_Wstar] at h1; rw [hFW_eq, h31] at h1; omega
    intro p hp; have h0 := (Finset.sum_eq_zero_iff.mp hsum2) p hp; have := hm_le3 p (Finset.mem_filter.mp (hFW_eq ▸ hp)).1; omega
  refine ⟨Wstar, hWstar_dim, hWstar_Q, fun p hpQ hp0 => ?_⟩
  by_cases hpW : p ∈ Wstar
  · simp only [hpW, ↓reduceIte]; exact hm_Wstar3 p (Finset.mem_erase.mpr ⟨hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpW⟩⟩)
  · simp only [hpW, ↓reduceIte]; exact hout_m1 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpQ, hp0⟩) hpW

open Classical in
/-- Fano-plane closure elimination for Case 2 (`|G| = 12, |L| = 7, eL = 0, c0 = 7, c1 = c2 = 0`)
of `ip_f2_b5_linear_cover_exact_20`. -/
private lemma ip_f2_b5_linear19_case2_fano_contra {ι : Type*} (I G L : Finset ι)
    (W' : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (Wstar : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hWstar_dim : finrank (ZMod 2) Wstar = 5)
    (hWstar_Q : ∀ w ∈ Wstar, hyperbolicQ (ZMod 2) 5 w = 0)
    (hL_sub : L ⊆ I)
    (hL_even : ∀ β ∈ L, finrank (ZMod 2) ↥(W' β ⊓ Wstar) % 2 = 0)
    (hW'_dim : ∀ α ∈ I, finrank (ZMod 2) (W' α) = 5)
    (hW'_Q : ∀ α ∈ I, ∀ w ∈ W' α, hyperbolicQ (ZMod 2) 5 w = 0)
    (hdim_lt5 : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → finrank (ZMod 2) ↥(W' α ⊓ W' β) ≤ 4)
    (hinter_Wstar_card : ∀ α ∈ I, ∀ β ∈ I, α ≠ β →
      (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
        fun p => p ∈ W' α ∧ p ∈ W' β).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ W' β) - 1)
    (hWstar_inter_card : ∀ α ∈ I,
      (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
        fun p => p ∈ W' α).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ Wstar) - 1)
    (hmGL : ∀ p ∈ (Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0,
      (G.filter fun α => p ∈ W' α).card + (L.filter fun β => p ∈ W' β).card = 3)
    (hL7 : L.card = 7)
    (hIL21 : ∑ β ∈ L, (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
      fun p => p ∈ W' β).card = 21)
    (heL0 : ∑ β ∈ L, ((L.erase β).filter fun γ => finrank (ZMod 2) ↥(W' β ⊓ W' γ) = 3).card = 0)
    (hc0_7 : (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
      fun p => (G.filter fun α => p ∈ W' α).card = 0).card = 7)
    (hc1_0 : (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
      fun p => (G.filter fun α => p ∈ W' α).card = 1).card = 0)
    (hc2_0 : (((Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0).filter
      fun p => (G.filter fun α => p ∈ W' α).card = 2).card = 0)
    (hG3_pos : 0 < (G.filter fun α => finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3).card) : False := by
  classical
  let WstarNz : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := (Finset.univ.filter fun v : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2) => v ∈ Wstar).erase 0; let mG : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (G.filter fun α => p ∈ W' α).card
  let mL : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (L.filter fun β => p ∈ W' β).card; let S0 : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := WstarNz.filter fun p => mG p = 0
  have hL_in_S0 : ∀ β ∈ L, ∀ p ∈ WstarNz, p ∈ W' β → p ∈ S0 := fun β hβ p hpW hpβ => by
    refine Finset.mem_filter.mpr ⟨hpW, ?_⟩; by_contra hne0
    have h1 : mG p ≠ 1 := fun hm1 => by have hpos : 1 ≤ (WstarNz.filter fun q => mG q = 1).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpW, hm1⟩⟩; exact absurd hpos (by rw [hc1_0]; decide)
    have h2 : mG p ≠ 2 := fun hm2 => by have hpos : 1 ≤ (WstarNz.filter fun q => mG q = 2).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpW, hm2⟩⟩; exact absurd hpos (by rw [hc2_0]; decide)
    have hsum := hmGL p hpW; have hLpos : 1 ≤ mL p := Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ, hpβ⟩⟩; change mG p + mL p = 3 at hsum; omega
  have hL_card3 : ∀ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card = 3 := by
    have hle3 : ∀ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card ≤ 3 := fun β hβ => by
      have hle7 : (WstarNz.filter fun p => p ∈ W' β).card ≤ 7 :=
        (Finset.card_le_card fun p hp =>
          hL_in_S0 β hβ p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).trans hc0_7.le
      have hβI := hL_sub hβ; rw [hWstar_inter_card β hβI] at hle7 ⊢; have hle5 : finrank (ZMod 2) ↥(W' β ⊓ Wstar) ≤ 5 := (Submodule.finrank_mono inf_le_right).trans hWstar_dim.le; have hpb := hL_even β hβ
      have hd : finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 0 ∨ finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 2 ∨
          finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4 := by omega
      rcases hd with h0 | h2 | h4
      · rw [h0] at hle7 ⊢; omega
      · rw [h2] at hle7 ⊢; omega
      · rw [h4] at hle7 ⊢; omega
    have hsum0 : ∑ β ∈ L, (3 - (WstarNz.filter fun p => p ∈ W' β).card) = 0 := by
      have h1 : ∑ β ∈ L, (3 - (WstarNz.filter fun p => p ∈ W' β).card) +
          ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card = ∑ _β ∈ L, 3 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun β hβ => Nat.sub_add_cancel (hle3 β hβ)
      change ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card = 21 at hIL21; simp only [Finset.sum_const, smul_eq_mul, hL7, hIL21] at h1; omega
    intro β hβ; have h0 := (Finset.sum_eq_zero_iff.mp hsum0) β hβ; have hl := hle3 β hβ; omega
  have hS0_add : ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → x + y ∈ S0 := fun x hx y hy hxy => by
    let Lx : Finset ι := L.filter fun β => x ∈ W' β; have hLx_card : Lx.card = 3 := by have hsum := hmGL x (Finset.mem_filter.mp hx).1; have hm0 := (Finset.mem_filter.mp hx).2; change mG x + Lx.card = 3 at hsum; omega
    let parts : ι → Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := fun β => (WstarNz.filter fun p => p ∈ W' β).erase x
    have hdisj : Set.PairwiseDisjoint (Lx : Set ι) parts := fun β₁ hβ₁ β₂ hβ₂ hne => by
      rw [Function.onFun, Finset.disjoint_left]; intro z hz₁ hz₂; have hz_ne : z ≠ x := Finset.ne_of_mem_erase hz₁; have hz1 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₁); have hz2 := Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₂)
      have hβ₁L := (Finset.mem_filter.mp hβ₁).1; have hβ₂L := (Finset.mem_filter.mp hβ₂).1; have hβ₁I := hL_sub hβ₁L; have hβ₂I := hL_sub hβ₂L
      have hcard2 : 2 ≤ 2 ^ finrank (ZMod 2) ↥(W' β₁ ⊓ W' β₂) - 1 := by
        rw [← hinter_Wstar_card β₁ hβ₁I β₂ hβ₂I hne]
        have hsub : ({x, z} : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) ⊆
            WstarNz.filter fun p => p ∈ W' β₁ ∧ p ∈ W' β₂ := fun p hp => by
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
              (Finset.mem_filter.mp hβ₁).2, (Finset.mem_filter.mp hβ₂).2⟩
          · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_filter.mpr ⟨hz1.1, hz1.2, hz2.2⟩
        have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hz_ne.symm] at hc
      have hpar := hyperbolic_max_ts_inter_parity (W' β₁) (W' β₂) (hW'_dim β₁ hβ₁I) (hW'_dim β₂ hβ₂I)
        (hW'_Q β₁ hβ₁I) (hW'_Q β₂ hβ₂I)
      have hpar1 := hyperbolic_max_ts_inter_parity (W' β₁) Wstar (hW'_dim β₁ hβ₁I) hWstar_dim
        (hW'_Q β₁ hβ₁I) hWstar_Q
      have hpar2 := hyperbolic_max_ts_inter_parity (W' β₂) Wstar (hW'_dim β₂ hβ₂I) hWstar_dim
        (hW'_Q β₂ hβ₂I) hWstar_Q
      have hle4 := hdim_lt5 β₁ hβ₁I β₂ hβ₂I hne; have hgt1 : 1 < finrank (ZMod 2) ↥(W' β₁ ⊓ W' β₂) := by by_contra hle1; push Not at hle1; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle1; omega
      have hpb1 := hL_even β₁ hβ₁L; have hpb2 := hL_even β₂ hβ₂L; have hdim3 : finrank (ZMod 2) ↥(W' β₁ ⊓ W' β₂) = 3 := by omega
      have hpos : 1 ≤ ∑ a ∈ L, ((L.erase a).filter fun γ => finrank (ZMod 2) ↥(W' a ⊓ W' γ) = 3).card :=
        (Finset.card_pos.mpr ⟨β₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hβ₂L⟩, hdim3⟩⟩).trans_le
          (Finset.single_le_sum (f := fun a => ((L.erase a).filter fun γ => finrank (ZMod 2) ↥(W' a ⊓ W' γ) = 3).card)
            (fun _ _ => Nat.zero_le _) hβ₁L)
      omega
    have hbi_card : (Lx.biUnion parts).card = 6 := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun β hβ => by
        have hβ' := Finset.mem_filter.mp hβ
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hβ'.2⟩),
          hL_card3 β hβ'.1],
        Finset.sum_const, smul_eq_mul, hLx_card]
    have hsub : Lx.biUnion parts ⊆ S0.erase x := fun z hz => by
      rcases Finset.mem_biUnion.mp hz with ⟨β, hβ, hzβ⟩
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hzβ,
        hL_in_S0 β (Finset.mem_filter.mp hβ).1 z (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzβ)).1
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hzβ)).2⟩
    have heq_er := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hc0_7, hbi_card]); rcases Finset.mem_biUnion.mp (heq_er.symm ▸ Finset.mem_erase.mpr ⟨hxy.symm, hy⟩) with ⟨β, hβ, hyβ⟩
    have hxy_ne0 : x + y ≠ 0 := fun h0 => hxy (by
      have h := congrArg (· + y) h0; rw [add_assoc, char2_add_self y, add_zero, zero_add] at h; exact h)
    exact hL_in_S0 β (Finset.mem_filter.mp hβ).1 (x + y)
      (Finset.mem_erase.mpr ⟨hxy_ne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Wstar.add_mem (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)).2
                      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1)).2⟩⟩)
      ((W' β).add_mem (Finset.mem_filter.mp hβ).2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hyβ)).2)
  let V0 : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) :=
    { carrier := { v | v = 0 ∨ v ∈ S0 }
      zero_mem' := Or.inl rfl
      add_mem' := fun {a b} ha hb => by
        rcases ha with rfl | haS; · simpa using hb
        rcases hb with rfl | hbS; · simpa using Or.inr haS
        by_cases hab : a = b
        · subst hab; exact Or.inl (char2_add_self a)
        · exact Or.inr (hS0_add a haS b hbS hab)
      smul_mem' := fun c {a} ha => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · exact Or.inl (by simp)
        · simpa using ha }
  have hV0_le : V0 ≤ Wstar := fun v hv => hv.elim (fun h => h ▸ Wstar.zero_mem)
    (fun hvS => (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hvS).1)).2)
  have hV0_dim : finrank (ZMod 2) V0 = 3 := by
    have h0not : (0 : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))) ∉ S0 := fun h => Finset.ne_of_mem_erase (Finset.mem_filter.mp h).1 rfl
    have hcard : Fintype.card V0 = 8 := by
      have hset : Finset.univ.filter (fun v : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => v ∈ V0) = insert 0 S0 := by ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; rfl
      rw [Fintype.card_subtype, hset, Finset.card_insert_of_notMem h0not, hc0_7]
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V0), ZMod.card] at hcard; exact Nat.pow_right_injective (le_refl 2) (show 2 ^ finrank (ZMod 2) V0 = 2 ^ 3 by omega)
  obtain ⟨α, hαG3⟩ := Finset.card_pos.mp hG3_pos; have hα' := Finset.mem_filter.mp hαG3; have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W' α ⊓ Wstar) V0
  have hsup_le : finrank (ZMod 2) ↥((W' α ⊓ Wstar) ⊔ V0) ≤ 5 := (Submodule.finrank_mono (sup_le inf_le_right hV0_le)).trans hWstar_dim.le; have hinf_pos : 0 < finrank (ZMod 2) ↥((W' α ⊓ Wstar) ⊓ V0) := by omega
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (W' α ⊓ Wstar) ⊓ V0)
    (fun hbot => by rw [hbot, finrank_bot] at hinf_pos; omega)
  have hmG0 : mG p = 0 := (Finset.mem_filter.mp (hp.2.resolve_left hp0)).2; have hposG : 1 ≤ mG p := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα'.1, hp.1.1⟩⟩; omega

/-- **`[ADVANCE B1.3]` EXACT Linear Cover Number `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`:** -/
theorem ip_f2_b5_linear_cover_exact_20 :
    (∀ {ι : Type*} (I : Finset ι)
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 w = 0) →
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ α ∈ I, z ∈ W α) →
      20 ≤ I.card) ∧
    (∃ (W : Fin 20 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ i, z ∈ W i)) := by
  refine ⟨?_, ip_f2_b5_cover_le_20⟩
  intro ι I W hQ hcov
  classical
  have hge19 : 19 ≤ I.card := by
    obtain ⟨hge, hineq⟩ := hyperbolic_odd_fq_linear_cover_ineq (K := ZMod 2) (k := 2) (by omega) I W hQ hcov; rw [ZMod.card] at hge hineq; norm_num at hge hineq; by_contra hlt; push Not at hlt; interval_cases h : I.card <;> omega
  by_contra hlt20; push Not at hlt20; have hcard19 : I.card = 19 := by omega
  have hext : ∀ α : ι, ∃ W' : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)),
      α ∈ I → finrank (ZMod 2) W' = 5 ∧ W α ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) 5 w = 0 := fun α => by
    by_cases hα : α ∈ I
    · obtain ⟨W', hd, hle, hQ'⟩ := hyperbolic_linear_extends_to_max (W α) (hQ α hα); exact ⟨W', fun _ => ⟨hd, hle, hQ'⟩⟩
    · exact ⟨⊥, fun h => absurd h hα⟩
  choose W' hW' using hext; have hcov' : ∀ z : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ α ∈ I, z ∈ W' α := fun z hz => by obtain ⟨α, hα, hzW⟩ := hcov z hz; exact ⟨α, hα, (hW' α hα).2.1 hzW⟩
  have hdistinct : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → W' α ≠ W' β := fun α hα β hβ hne hEq => by
    have hcov_er : ∀ z : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ γ ∈ I.erase β, z ∈ W' γ := fun z hz => by
      obtain ⟨γ, hγ, hzW⟩ := hcov' z hz
      by_cases hγβ : γ = β
      · subst hγβ; exact ⟨α, Finset.mem_erase.mpr ⟨hne, hα⟩, hEq ▸ hzW⟩
      · exact ⟨γ, Finset.mem_erase.mpr ⟨hγβ, hγ⟩, hzW⟩
    obtain ⟨_, hineq⟩ := hyperbolic_odd_fq_linear_cover_ineq (K := ZMod 2) (k := 2) (by omega)
      (I.erase β) W' (fun γ hγ => (hW' γ (Finset.mem_of_mem_erase hγ)).2.2) hcov_er
    rw [Finset.card_erase_of_mem hβ, hcard19, ZMod.card] at hineq; norm_num at hineq
  have hdim_lt5 : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → finrank (ZMod 2) ↥(W' α ⊓ W' β) ≤ 4 := fun α hα β hβ hne => by
    by_contra hge5; push Not at hge5; have hle5 : finrank (ZMod 2) ↥(W' α ⊓ W' β) ≤ 5 := (Submodule.finrank_mono inf_le_left).trans (hW' α hα).1.le; have heq5 : finrank (ZMod 2) ↥(W' α ⊓ W' β) = 5 := by omega
    exact hdistinct α hα β hβ hne
      ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [heq5, (hW' α hα).1])).symm.trans
       (Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [heq5, (hW' β hβ).1])))
  obtain ⟨Wstar, hWstar_dim, hWstar_Q, hm_exact⟩ := ip_f2_b5_linear19_extract_Wstar I W' hcard19
    (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hcov'
  let WstarNz : Finset ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) := (Finset.univ.filter fun v : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => v ∈ Wstar).erase 0
  have hWstarNz_card : WstarNz.card = 31 := by rw [card_sub_nz Wstar, hWstar_dim, ZMod.card]; norm_num
  have hinter_le_Wstar : ∀ α ∈ I, ∀ β ∈ I, α ≠ β → W' α ⊓ W' β ≤ Wstar := fun α hα β hβ hne v ⟨hvα, hvβ⟩ => by
    by_cases hv0 : v = 0
    · subst hv0; exact Wstar.zero_mem
    · by_contra hvnot; have hm1 := hm_exact v ((hW' α hα).2.2 v hvα) hv0; simp only [hvnot, ↓reduceIte] at hm1
      have hsub : ({α, β} : Finset ι) ⊆ I.filter fun γ => v ∈ W' γ := fun γ hγ => by
        rcases Finset.mem_insert.mp hγ with rfl | hγ'
        · exact Finset.mem_filter.mpr ⟨hα, hvα⟩
        · rw [Finset.mem_singleton.mp hγ']; exact Finset.mem_filter.mpr ⟨hβ, hvβ⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hne] at h2; omega
  have hinter_Wstar_card : ∀ α ∈ I, ∀ β ∈ I, α ≠ β →
      (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ W' β) - 1 := fun α hα β hβ hne => by
    have hsub : (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β) =
        (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => p ∈ (W' α ⊓ W' β : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))).erase 0 := by
      ext p; simp only [WstarNz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]
      exact ⟨fun ⟨⟨hp0, _⟩, h1, h2⟩ => ⟨hp0, h1, h2⟩,
        fun ⟨hp0, h1, h2⟩ => ⟨⟨hp0, hinter_le_Wstar α hα β hβ hne ⟨h1, h2⟩⟩, h1, h2⟩⟩
    rw [hsub, card_sub_nz (W' α ⊓ W' β), ZMod.card]
  have hWstar_inter_card : ∀ α ∈ I,
      (WstarNz.filter fun p => p ∈ W' α).card = 2 ^ finrank (ZMod 2) ↥(W' α ⊓ Wstar) - 1 := fun α _ => by
    have hsub : (WstarNz.filter fun p => p ∈ W' α) =
        (Finset.univ.filter fun p : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) => p ∈ (W' α ⊓ Wstar : Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))).erase 0 := by
      ext p; simp only [WstarNz, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Submodule.mem_inf]; exact ⟨fun ⟨⟨hp0, hpW⟩, hpα⟩ => ⟨hp0, hpα, hpW⟩, fun ⟨hp0, hpα, hpW⟩ => ⟨⟨hp0, hpW⟩, hpα⟩⟩
    rw [hsub, card_sub_nz (W' α ⊓ Wstar), ZMod.card]
  -- Partition `I = G ∪ L` relative to `W*`'s family!
  let parWstar := finrank (ZMod 2) ↥(Wstar ⊓ stdW0 (ZMod 2) 5) % 2; let G : Finset ι := I.filter fun α => finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = parWstar
  let L : Finset ι := I.filter fun α => ¬ (finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = parWstar); have hGL_card : G.card + L.card = 19 := by rw [card_filter_add_not, hcard19]
  have hdisjGL : Disjoint G L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunGL : G ∪ L = I := Finset.ext fun α => by
    simp only [G, L, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => by
      by_cases hp : finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 = parWstar <;> simp [h, hp]⟩
  let eG := (((G ×ˢ G).filter fun x => x.1 ≠ x.2 ∧ finrank (ZMod 2) ↥(W' x.1 ⊓ W' x.2) = 3).image
    fun x => ({x.1, x.2} : Finset ι)).card
  let eL := (((L ×ˢ L).filter fun x => x.1 ≠ x.2 ∧ finrank (ZMod 2) ↥(W' x.1 ⊓ W' x.2) = 3).image
    fun x => ({x.1, x.2} : Finset ι)).card
  let e2 := G.sum fun α => (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2).card; let e4 := G.sum fun α => (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 4).card
  have heG_eq := card_sym_pair_even G (fun α β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3) (fun _ _ h => by rwa [inf_comm]); have heL_eq := card_sym_pair_even L (fun α β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3) (fun _ _ h => by rwa [inf_comm])
  have hsame_sum : ∀ S : Finset ι, S ⊆ I →
      (∀ α ∈ S, ∀ β ∈ S, finrank (ZMod 2) ↥(W' α ⊓ stdW0 (ZMod 2) 5) % 2 =
        finrank (ZMod 2) ↥(W' β ⊓ stdW0 (ZMod 2) 5) % 2) →
      ∑ α ∈ S, ∑ β ∈ S.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        S.card * (S.card - 1) + 6 * ∑ α ∈ S, ((S.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card := fun S hSI hpar => by
    have ha : ∀ α ∈ S, ∑ β ∈ S.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        (S.card - 1) + 6 * ((S.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card := fun α hα => by
      have ht : ∀ β ∈ S.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
          1 + 6 * (if finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3 then 1 else 0) := fun β hβ => by
        have hβS := Finset.mem_of_mem_erase hβ; have hne := (Finset.ne_of_mem_erase hβ).symm; rw [hinter_Wstar_card α (hSI hα) β (hSI hβS) hne]
        have hodd := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hW' α (hSI hα)).1 (hW' β (hSI hβS)).1
          (hW' α (hSI hα)).2.2 (hW' β (hSI hβS)).2.2
        have hle4 := hdim_lt5 α (hSI hα) β (hSI hβS) hne; have hpeq := hpar α hα β hβS; have hd : finrank (ZMod 2) ↥(W' α ⊓ W' β) = 1 ∨ finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3 := by omega
        rcases hd with h1 | h3
        · rw [h1]; decide
        · rw [h3]; decide
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hα, ← Finset.mul_sum, ← Finset.card_filter]
    rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
  have hGG_sum : ∑ α ∈ G, ∑ β ∈ G.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
      G.card * (G.card - 1) + 12 * eG := by
    have h := hsame_sum G (Finset.filter_subset _ _) fun α hα β hβ =>
      (Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm
    change 2 * eG = _ at heG_eq; omega
  have hLL_sum : ∑ α ∈ L, ∑ β ∈ L.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
      L.card * (L.card - 1) + 12 * eL := by
    have h := hsame_sum L (Finset.filter_subset _ _) fun α hα β hβ => by have h1 := (Finset.mem_filter.mp hα).2; have h2 := (Finset.mem_filter.mp hβ).2; dsimp only [parWstar] at h1 h2; omega
    change 2 * eL = _ at heL_eq; omega
  have hGL_sum : ∑ α ∈ G, ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card = 3 * e2 + 15 * e4 := by
    have ha : ∀ α ∈ G, ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        3 * (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2).card +
        15 * (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 4).card := fun α hα => by
      have hα' := Finset.mem_filter.mp hα
      have ht : ∀ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
          3 * (if finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2 then 1 else 0) +
          15 * (if finrank (ZMod 2) ↥(W' α ⊓ W' β) = 4 then 1 else 0) := fun β hβ => by
        have hβ' := Finset.mem_filter.mp hβ; have hne : α ≠ β := fun hEq => Finset.disjoint_left.mp hdisjGL hα (hEq ▸ hβ); rw [hinter_Wstar_card α hα'.1 β hβ'.1 hne]
        have hev := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hW' α hα'.1).1 (hW' β hβ'.1).1
          (hW' α hα'.1).2.2 (hW' β hβ'.1).2.2
        have hle4 := hdim_lt5 α hα'.1 β hβ'.1 hne; have hpa := hα'.2; have hpb := hβ'.2; dsimp only [parWstar] at hpa hpb
        have hd : finrank (ZMod 2) ↥(W' α ⊓ W' β) = 0 ∨ finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2 ∨
            finrank (ZMod 2) ↥(W' α ⊓ W' β) = 4 := by omega
        rcases hd with h0 | h2 | h4
        · rw [h0]; decide
        · rw [h2]; decide
        · rw [h4]; decide
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.card_filter, ← Finset.card_filter]
    rw [Finset.sum_congr rfl ha, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hbal_full : G.card * (G.card - 1) + L.card * (L.card - 1) + 12 * eG + 12 * eL + 6 * e2 + 30 * e4 = 186 := by
    have h186 : ∑ p ∈ WstarNz, (I.filter fun α => p ∈ W' α).card * ((I.filter fun α => p ∈ W' α).card - 1) = 186 := by
      have ht : ∀ p ∈ WstarNz, (I.filter fun α => p ∈ W' α).card * ((I.filter fun α => p ∈ W' α).card - 1) = 6 := fun p hp => by
        have hpW := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2; have hm3 := hm_exact p (hWstar_Q p hpW) (Finset.ne_of_mem_erase hp); simp only [hpW, ↓reduceIte] at hm3; rw [hm3]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, hWstarNz_card]
    rw [sum_mult_pair_eq] at h186
    have hLG_sum : ∑ α ∈ L, ∑ β ∈ G, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card = 3 * e2 + 15 * e4 := by
      rw [Finset.sum_comm, ← hGL_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        congrArg Finset.card (Finset.ext fun p => by simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, c, b⟩, fun ⟨a, b, c⟩ => ⟨a, c, b⟩⟩)
    have hfull : ∑ α ∈ I, ∑ β ∈ I.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card =
        (∑ α ∈ G, ∑ β ∈ G.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card +
         ∑ α ∈ G, ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card) +
        (∑ α ∈ L, ∑ β ∈ L.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card +
         ∑ α ∈ L, ∑ β ∈ G, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card) := by
      rw [← hunGL, Finset.sum_union hdisjGL]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α hα => ?_
        have h_er : (G ∪ L).erase α = G.erase α ∪ L := Finset.ext fun β => by
          simp only [Finset.mem_erase, Finset.mem_union]
          exact ⟨fun ⟨hne, h⟩ => h.elim (fun h1 => Or.inl ⟨hne, h1⟩) Or.inr,
            fun h => h.elim (fun ⟨hne, h1⟩ => ⟨hne, Or.inl h1⟩)
              (fun h2 => ⟨fun hEq => Finset.disjoint_left.mp hdisjGL hα (hEq ▸ h2), Or.inr h2⟩)⟩
        rw [h_er, Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisjGL)]
      · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α hα => ?_
        have h_er : (G ∪ L).erase α = L.erase α ∪ G := Finset.ext fun β => by
          simp only [Finset.mem_erase, Finset.mem_union]
          exact ⟨fun ⟨hne, h⟩ => h.elim Or.inr (fun h2 => Or.inl ⟨hne, h2⟩),
            fun h => h.elim (fun ⟨hne, h2⟩ => ⟨hne, Or.inr h2⟩)
              (fun h1 => ⟨fun hEq => Finset.disjoint_left.mp hdisjGL (hEq ▸ h1) hα, Or.inl h1⟩)⟩
        rw [h_er, Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisjGL.symm)]
    rw [hfull, hGG_sum, hLL_sum, hGL_sum, hLG_sum] at h186; omega
  have he4_zero : e4 = 0 := by have := min_pair_sum_19 G.card L.card hGL_card; omega
  -- Local counts `c0, c1, c2, c3`, `IG`, `IL` on `W* \ {0}`!
  let mG : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (G.filter fun α => p ∈ W' α).card; let mL : ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)) → ℕ := fun p => (L.filter fun α => p ∈ W' α).card
  have hmGL : ∀ p ∈ WstarNz, mG p + mL p = 3 := fun p hp => by
    have hdisj : Disjoint (G.filter fun α => p ∈ W' α) (L.filter fun α => p ∈ W' α) :=
      Finset.disjoint_left.mpr fun α h1 h2 =>
        Finset.disjoint_left.mp hdisjGL (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
    have h1 : mG p + mL p = (I.filter fun α => p ∈ W' α).card := by
      dsimp only [mG, mL]; rw [← Finset.card_union_of_disjoint hdisj]; refine congrArg Finset.card (Finset.ext fun α => ?_)
      simp only [Finset.mem_union, Finset.mem_filter]; rw [← hunGL]; simp only [Finset.mem_union]
      exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩),
        fun ⟨h, b⟩ => h.elim (fun a => Or.inl ⟨a, b⟩) (fun a => Or.inr ⟨a, b⟩)⟩
    have hpW := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2; have hm3 := hm_exact p (hWstar_Q p hpW) (Finset.ne_of_mem_erase hp); simp only [hpW, ↓reduceIte] at hm3; rw [h1, hm3]
  let c0 := (WstarNz.filter fun p => mG p = 0).card; let c1 := (WstarNz.filter fun p => mG p = 1).card; let c2 := (WstarNz.filter fun p => mG p = 2).card; let c3 := (WstarNz.filter fun p => mG p = 3).card
  have hc_sum : c0 + c1 + c2 + c3 = 31 := by
    have ht : ∀ p ∈ WstarNz, (1 : ℕ) = (if mG p = 0 then 1 else 0) + (if mG p = 1 then 1 else 0) +
        (if mG p = 2 then 1 else 0) + (if mG p = 3 then 1 else 0) := fun p hp => by
      have := hmGL p hp; split_ifs <;> omega
    have h1 : WstarNz.card = c0 + c1 + c2 + c3 := by
      rw [show WstarNz.card = ∑ _p ∈ WstarNz, 1 by simp, Finset.sum_congr rfl ht,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]
    omega
  let IG := ∑ α ∈ G, (WstarNz.filter fun p => p ∈ W' α).card; let IL := ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card
  have hIG_eq : IG = c1 + 2 * c2 + 3 * c3 := by
    rw [show IG = ∑ p ∈ WstarNz, mG p from (sum_mult_eq WstarNz G (fun p α => p ∈ W' α)).symm]
    have ht : ∀ p ∈ WstarNz, mG p = (if mG p = 1 then 1 else 0) +
        2 * (if mG p = 2 then 1 else 0) + 3 * (if mG p = 3 then 1 else 0) := fun p hp => by
      have := hmGL p hp; split_ifs <;> omega
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]
  have hIL_eq : IL = 3 * c0 + 2 * c1 + c2 := by
    rw [show IL = ∑ p ∈ WstarNz, mL p from (sum_mult_eq WstarNz L (fun p β => p ∈ W' β)).symm]
    have ht : ∀ p ∈ WstarNz, mL p = 3 * (if mG p = 0 then 1 else 0) +
        2 * (if mG p = 1 then 1 else 0) + (if mG p = 2 then 1 else 0) := fun p hp => by
      have := hmGL p hp; split_ifs <;> omega
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, ← Finset.card_filter]
  have hGG_c : 2 * c2 + 6 * c3 = G.card * (G.card - 1) + 12 * eG := by
    have ht : ∀ p ∈ WstarNz, mG p * (mG p - 1) =
        2 * (if mG p = 2 then 1 else 0) + 6 * (if mG p = 3 then 1 else 0) := fun p hp => by
      have hle3 : mG p ≤ 3 := by have := hmGL p hp; omega
      interval_cases h : mG p <;> simp
    have h1 : ∑ p ∈ WstarNz, mG p * (mG p - 1) = 2 * c2 + 6 * c3 := by
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.card_filter, ← Finset.card_filter]
    have h2 : ∑ p ∈ WstarNz, mG p * (mG p - 1) = ∑ α ∈ G, ∑ β ∈ G.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := sum_mult_pair_eq WstarNz G (fun p α => p ∈ W' α); rw [h1, hGG_sum] at h2; exact h2
  have hLL_c : 2 * c1 + 6 * c0 = L.card * (L.card - 1) + 12 * eL := by
    have ht : ∀ p ∈ WstarNz, mL p * (mL p - 1) =
        2 * (if mG p = 1 then 1 else 0) + 6 * (if mG p = 0 then 1 else 0) := fun p hp => by
      have h3 := hmGL p hp; have hle3 : mG p ≤ 3 := by omega
      have hmL : mL p = 3 - mG p := by omega
      rw [hmL]; interval_cases h : mG p <;> simp
    have h1 : ∑ p ∈ WstarNz, mL p * (mL p - 1) = 2 * c1 + 6 * c0 := by
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.card_filter, ← Finset.card_filter]
    have h2 : ∑ p ∈ WstarNz, mL p * (mL p - 1) = ∑ α ∈ L, ∑ β ∈ L.erase α, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := sum_mult_pair_eq WstarNz L (fun p β => p ∈ W' β); rw [h1, hLL_sum] at h2; exact h2
  have hGL_c : 4 * (c1 + c2) = 6 * e2 := by
    have ht : ∀ p ∈ WstarNz, mG p * mL p = 2 * (if mG p = 1 then 1 else 0) + 2 * (if mG p = 2 then 1 else 0) := fun p hp => by
      have h3 := hmGL p hp; have hle3 : mG p ≤ 3 := by omega
      have hmL : mL p = 3 - mG p := by omega
      rw [hmL]; interval_cases h : mG p <;> simp
    have h1 : ∑ p ∈ WstarNz, mG p * mL p = 2 * (c1 + c2) := by
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.card_filter, ← Finset.card_filter, ← mul_add]
    have h2 : ∑ p ∈ WstarNz, mG p * mL p = ∑ α ∈ G, ∑ β ∈ L, (WstarNz.filter fun p => p ∈ W' α ∧ p ∈ W' β).card := by
      have hrew : ∀ p ∈ WstarNz, mG p * mL p = ∑ α ∈ G, ∑ β ∈ L, if p ∈ W' α ∧ p ∈ W' β then 1 else 0 := fun p _ => by
        dsimp only [mG, mL]; rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by
            by_cases h1 : p ∈ W' α <;> by_cases h2 : p ∈ W' β <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => (Finset.card_filter _ _).symm
    rw [h1, hGL_sum, he4_zero] at h2; omega
  have hIG_mod6 : IG % 6 = G.card % 6 := by
    have hsum_mod : ∀ (S : Finset ι) (f : ι → ℕ), (∀ x ∈ S, f x % 6 = 1) → (∑ x ∈ S, f x) % 6 = S.card % 6 := by
      intro S f hf; induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]; have := hf a (Finset.mem_insert_self a s); have := ih fun x hx => hf x (Finset.mem_insert_of_mem hx); omega
    refine hsum_mod G (fun α => (WstarNz.filter fun p => p ∈ W' α).card) fun α hα => ?_
    have hα' := Finset.mem_filter.mp hα; rw [hWstar_inter_card α hα'.1]; have hpar := hyperbolic_max_ts_inter_parity (W' α) Wstar (hW' α hα'.1).1 hWstar_dim (hW' α hα'.1).2.2 hWstar_Q
    have hle5 : finrank (ZMod 2) ↥(W' α ⊓ Wstar) ≤ 5 := (Submodule.finrank_mono inf_le_right).trans hWstar_dim.le; have hpa := hα'.2; dsimp only [parWstar] at hpa
    have hd : finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 1 ∨ finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3 ∨
        finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 5 := by omega
    rcases hd with h1 | h3 | h5
    · rw [h1]; decide
    · rw [h3]; decide
    · rw [h5]; decide
  have hcases := q5_f2_linear19_arith_cases G.card L.card eG eL e2 c0 c1 c2 c3 IG IL
    hGL_card (by omega) hc_sum hIG_eq hIL_eq hGG_c hLL_c hGL_c hIG_mod6
  -- Eliminate the ONLY 4 arithmetic survivors!
  let G3 : Finset ι := G.filter fun α => finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3; let L4 : Finset ι := L.filter fun β => finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4
  have hIG_ub_if_mem : (∃ α₀ ∈ G, W' α₀ = Wstar) → IG ≤ 31 + (G.card - 1) + 6 * eG := by
    rintro ⟨α₀, hα₀G, hα₀eq⟩
    have hsplit : IG = (WstarNz.filter fun p => p ∈ W' α₀).card +
        ∑ α ∈ G.erase α₀, (WstarNz.filter fun p => p ∈ W' α).card := (Finset.add_sum_erase G _ hα₀G).symm
    have h0_31 : (WstarNz.filter fun p => p ∈ W' α₀).card = 31 := by rw [hα₀eq, Finset.filter_true_of_mem fun p hp => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2, hWstarNz_card]
    let S3 := (G.erase α₀).filter fun α => finrank (ZMod 2) ↥(W' α₀ ⊓ W' α) = 3
    have hrest : ∑ α ∈ G.erase α₀, (WstarNz.filter fun p => p ∈ W' α).card = (G.card - 1) + 6 * S3.card := by
      have ht : ∀ α ∈ G.erase α₀, (WstarNz.filter fun p => p ∈ W' α).card =
          1 + 6 * (if finrank (ZMod 2) ↥(W' α₀ ⊓ W' α) = 3 then 1 else 0) := fun α hα => by
        have hα' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hα); have hα₀' := Finset.mem_filter.mp hα₀G; have hne := (Finset.ne_of_mem_erase hα).symm; rw [hWstar_inter_card α hα'.1, ← hα₀eq, inf_comm]
        have hpar := hyperbolic_max_ts_inter_parity (W' α₀) (W' α) (hW' α₀ hα₀'.1).1 (hW' α hα'.1).1
          (hW' α₀ hα₀'.1).2.2 (hW' α hα'.1).2.2
        have hle4 := hdim_lt5 α₀ hα₀'.1 α hα'.1 hne; have hpa := hα'.2; have hpa0 := hα₀'.2; dsimp only [parWstar] at hpa hpa0; have hd : finrank (ZMod 2) ↥(W' α₀ ⊓ W' α) = 1 ∨ finrank (ZMod 2) ↥(W' α₀ ⊓ W' α) = 3 := by omega
        rcases hd with h1 | h3
        · rw [h1]; decide
        · rw [h3]; decide
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hα₀G, ← Finset.mul_sum, ← Finset.card_filter]
    have hcnt_le : S3.card ≤ eG := by
      have hoG_split := (Finset.add_sum_erase G (fun α =>
        ((G.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card) hα₀G).symm
      have htail : S3.card ≤ ∑ α ∈ G.erase α₀, ((G.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card := by
        calc S3.card = ∑ _α ∈ S3, 1 := by simp
          _ ≤ ∑ α ∈ S3, ((G.erase α).filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 3).card :=
              Finset.sum_le_sum fun α hα => Finset.card_pos.mpr ⟨α₀, by
                have hα' := Finset.mem_filter.mp hα
                exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hα'.1).symm, hα₀G⟩,
                  by rw [inf_comm]; exact hα'.2⟩⟩
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      change 2 * eG = _ at heG_eq; change _ = S3.card + _ at hoG_split; omega
    omega
  have hIL_ub : IL ≤ 3 * L.card + 12 * L4.card := by
    have ht : ∀ β ∈ L, (WstarNz.filter fun p => p ∈ W' β).card ≤
        3 + 12 * (if finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4 then 1 else 0) := fun β hβ => by
      have hβ' := Finset.mem_filter.mp hβ; rw [hWstar_inter_card β hβ'.1]; have hpar := hyperbolic_max_ts_inter_parity (W' β) Wstar (hW' β hβ'.1).1 hWstar_dim (hW' β hβ'.1).2.2 hWstar_Q
      have hle5 : finrank (ZMod 2) ↥(W' β ⊓ Wstar) ≤ 5 := (Submodule.finrank_mono inf_le_right).trans hWstar_dim.le; have hpb := hβ'.2; dsimp only [parWstar] at hpb
      have hd : finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 0 ∨ finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 2 ∨
          finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4 := by omega
      rcases hd with h0 | h2 | h4
      · rw [h0]; decide
      · rw [h2]; decide
      · rw [h4]; decide
    calc IL ≤ ∑ β ∈ L, (3 + 12 * (if finrank (ZMod 2) ↥(W' β ⊓ Wstar) = 4 then 1 else 0)) := Finset.sum_le_sum ht
      _ = 3 * L.card + 12 * L4.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.mul_sum, ← Finset.card_filter]
  have hL4_pairs : L4.card * (L4.card - 1) ≤ 2 * eL := by
    rw [heL_eq]
    calc L4.card * (L4.card - 1) = ∑ β ∈ L4, (L4.erase β).card := by
          rw [Finset.sum_congr rfl fun β hβ => Finset.card_erase_of_mem hβ, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ β ∈ L4, ((L.erase β).filter fun γ => finrank (ZMod 2) ↥(W' β ⊓ W' γ) = 3).card :=
          Finset.sum_le_sum fun β hβ => Finset.card_le_card fun γ hγ => by
            have hβ' := Finset.mem_filter.mp hβ; have hγ' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hγ)
            have hne := (Finset.ne_of_mem_erase hγ).symm
            have hβI := (Finset.mem_filter.mp hβ'.1).1; have hγI := (Finset.mem_filter.mp hγ'.1).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hγ'.1⟩, ?_⟩
            have hle4 := hdim_lt5 β hβI γ hγI hne
            have hpar := hyperbolic_max_ts_inter_parity (W' β) (W' γ) (hW' β hβI).1 (hW' γ hγI).1
              (hW' β hβI).2.2 (hW' γ hγI).2.2
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W' β ⊓ Wstar) (W' γ ⊓ Wstar)
            have hsup_le : finrank (ZMod 2) ↥((W' β ⊓ Wstar) ⊔ (W' γ ⊓ Wstar)) ≤ 5 :=
              (Submodule.finrank_mono (sup_le inf_le_right inf_le_right)).trans hWstar_dim.le
            have hinf_le : finrank (ZMod 2) ↥((W' β ⊓ Wstar) ⊓ (W' γ ⊓ Wstar)) ≤ finrank (ZMod 2) ↥(W' β ⊓ W' γ) :=
              Submodule.finrank_mono fun v ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩
            have hpb := (Finset.mem_filter.mp hβ'.1).2; have hpg := (Finset.mem_filter.mp hγ'.1).2
            dsimp only [parWstar] at hpb hpg; omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hG3_L4_e2 : G3.card * L4.card ≤ e2 := by
    calc G3.card * L4.card = ∑ _α ∈ G3, L4.card := by simp
      _ ≤ ∑ α ∈ G3, (L.filter fun β => finrank (ZMod 2) ↥(W' α ⊓ W' β) = 2).card :=
          Finset.sum_le_sum fun α hα => Finset.card_le_card fun β hβ => by
            have hα' := Finset.mem_filter.mp hα; have hβ' := Finset.mem_filter.mp hβ
            have hαI := (Finset.mem_filter.mp hα'.1).1; have hβI := (Finset.mem_filter.mp hβ'.1).1
            refine Finset.mem_filter.mpr ⟨hβ'.1, ?_⟩
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W' α ⊓ Wstar) (W' β ⊓ Wstar)
            have hsup_le : finrank (ZMod 2) ↥((W' α ⊓ Wstar) ⊔ (W' β ⊓ Wstar)) ≤ 5 :=
              (Submodule.finrank_mono (sup_le inf_le_right inf_le_right)).trans hWstar_dim.le
            have hinf_le : finrank (ZMod 2) ↥((W' α ⊓ Wstar) ⊓ (W' β ⊓ Wstar)) ≤ finrank (ZMod 2) ↥(W' α ⊓ W' β) :=
              Submodule.finrank_mono fun v ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩
            have hpar := hyperbolic_max_ts_inter_parity (W' α) (W' β) (hW' α hαI).1 (hW' β hβI).1
              (hW' α hαI).2.2 (hW' β hβI).2.2
            have hne4 : finrank (ZMod 2) ↥(W' α ⊓ W' β) ≠ 4 := fun h4 => by
              have hpos : 0 < e4 := (Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ'.1, h4⟩⟩).trans_le
                (Finset.single_le_sum (f := fun x => (L.filter fun γ => finrank (ZMod 2) ↥(W' x ⊓ W' γ) = 4).card)
                  (fun _ _ => Nat.zero_le _) hα'.1)
              omega
            have hle5 : finrank (ZMod 2) ↥(W' α ⊓ W' β) ≤ 5 := (Submodule.finrank_mono inf_le_left).trans (hW' α hαI).1.le
            have hpa := (Finset.mem_filter.mp hα'.1).2; have hpb := (Finset.mem_filter.mp hβ'.1).2
            dsimp only [parWstar] at hpa hpb; omega
      _ ≤ e2 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hIG_of_not_mem : (∀ α ∈ G, W' α ≠ Wstar) → IG = G.card + 6 * G3.card := fun hnot => by
    have ht : ∀ α ∈ G, (WstarNz.filter fun p => p ∈ W' α).card =
        1 + 6 * (if finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3 then 1 else 0) := fun α hα => by
      have hα' := Finset.mem_filter.mp hα; rw [hWstar_inter_card α hα'.1]; have hpar := hyperbolic_max_ts_inter_parity (W' α) Wstar (hW' α hα'.1).1 hWstar_dim (hW' α hα'.1).2.2 hWstar_Q
      have hne5 : finrank (ZMod 2) ↥(W' α ⊓ Wstar) ≠ 5 := fun h5 => hnot α hα
        ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h5, (hW' α hα'.1).1])).symm.trans
         (Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h5, hWstar_dim])))
      have hle5 : finrank (ZMod 2) ↥(W' α ⊓ Wstar) ≤ 5 := (Submodule.finrank_mono inf_le_right).trans hWstar_dim.le; have hpa := hα'.2; dsimp only [parWstar] at hpa
      have hd : finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 1 ∨ finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3 := by omega
      rcases hd with h1 | h3
      · rw [h1]; decide
      · rw [h3]; decide
    calc IG = ∑ α ∈ G, (1 + 6 * (if finrank (ZMod 2) ↥(W' α ⊓ Wstar) = 3 then 1 else 0)) := Finset.sum_congr rfl ht
      _ = G.card + 6 * G3.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.card_filter]
  rcases hcases with
    ⟨hG12, hL7, heG0, heL1, he2_0, hIG66, hIL27⟩ |
    ⟨hG12, hL7, heG1, heL0, he2_0, hIG72, hIL21, hc0_7, hc1_0, hc2_0⟩ |
    ⟨hG9, hL10, heG0, heL1, he2_2, hIG39, hIL54⟩ |
    ⟨hG9, hL10, heG1, heL0, he2_2, hIG45, hIL48⟩
  · have hG3_9 : G3.card = 9 := by have := hIG_of_not_mem (fun α hα hEq => by have := hIG_ub_if_mem ⟨α, hα, hEq⟩; omega); omega
    have hL4_ge1 : 1 ≤ L4.card := by omega
    rw [hG3_9, he2_0] at hG3_L4_e2; omega
  · have hG3_10 : G3.card = 10 := by
      have := hIG_of_not_mem (fun α hα hEq => by have := hIG_ub_if_mem ⟨α, hα, hEq⟩; omega); omega
    exact ip_f2_b5_linear19_case2_fano_contra I G L W' Wstar hWstar_dim hWstar_Q
      (Finset.filter_subset _ _)
      (fun β hβ => by
        have hβ' := Finset.mem_filter.mp hβ; have hpar := hyperbolic_max_ts_inter_parity (W' β) Wstar (hW' β hβ'.1).1 hWstar_dim (hW' β hβ'.1).2.2 hWstar_Q
        have hpb := hβ'.2; dsimp only [parWstar] at hpb; omega)
      (fun α hα => (hW' α hα).1) (fun α hα => (hW' α hα).2.2) hdim_lt5
      hinter_Wstar_card hWstar_inter_card hmGL hL7 hIL21 (by change 2 * eL = _ at heL_eq; omega)
      hc0_7 hc1_0 hc2_0 (by change 0 < G3.card; omega)
  · have hL4_ge2 : 2 ≤ L4.card := by omega
    have hnot : ∀ α ∈ G, W' α ≠ Wstar := fun α hα hEq => by
      obtain ⟨β, hβL4⟩ := Finset.card_pos.mp (show 0 < L4.card by omega); have hβ' := Finset.mem_filter.mp hβL4
      have hpos : 0 < e4 := (Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨hβ'.1, by rw [hEq, inf_comm]; exact hβ'.2⟩⟩).trans_le
        (Finset.single_le_sum (f := fun x => (L.filter fun γ => finrank (ZMod 2) ↥(W' x ⊓ W' γ) = 4).card)
          (fun _ _ => Nat.zero_le _) hα)
      omega
    have hG3_5 : G3.card = 5 := by have := hIG_of_not_mem hnot; omega
    have hmul := Nat.mul_le_mul (show 5 ≤ G3.card by omega) hL4_ge2; omega
  · have hL4_le1 : L4.card ≤ 1 := by
      by_contra h; push Not at h; have : 2 * 1 ≤ L4.card * (L4.card - 1) := Nat.mul_le_mul (by omega) (by omega); omega
    omega

/-! ### 3.4 Unconditional All-Affine `𝔽₂` Odd-`b` Upgrade (`≥ 2^{2k} + 3`, `Q_5 ≥ 19`, Full Cube `≥ 50`) -/

/-- No `b`-dimensional affine sheet can lie in a nonzero fiber `Q_b⁻¹(val)` (`val ≠ 0`), over EVERY field `K`! -/
theorem hyperbolic_no_dim_b_sheet_in_nonzero_fiber {K : Type*} [Field K] {b : ℕ}
    (z₀ : (Fin b → K) × (Fin b → K)) (W : Submodule K ((Fin b → K) × (Fin b → K)))
    (val : K) (hval : val ≠ 0) (hconst : ∀ w ∈ W, hyperbolicQ K b (z₀ + w) = val) :
    finrank K W < b := by
  have ⟨hiso, hle⟩ := hyperbolic_const_sheet_totally_isotropic z₀ W val hconst; by_contra hge; push Not at hge; have hdb : finrank K W = b := by omega
  have hperpW : hypPerp W = W := (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp W; omega)).symm; have hQz₀ : hyperbolicQ K b z₀ = val := by simpa using hconst 0 W.zero_mem
  have hz₀_perp : z₀ ∈ hypPerp (W ⊓ stdW0 K b) := fun w ⟨hwW, hw0⟩ => by have h1 := hconst w hwW; rw [hyperbolicQ_add, hQz₀, stdW0_sing K b w hw0, add_zero] at h1; linear_combination h1
  rw [hypPerp_inf_eq_sup, hperpW, stdW0_perp, Submodule.mem_sup] at hz₀_perp; rcases hz₀_perp with ⟨u, huW, v, hv0, hsum⟩; have h1 := hconst (-u) (W.neg_mem huW)
  rw [show z₀ + -u = v by rw [← hsum]; abel, stdW0_sing K b v hv0] at h1; exact hval h1.symm

/-- Over `𝔽₂`, any `b`-dim affine sheet `p + W_ref ⊆ Q_b⁻¹(0)` induces a linear equivalence `Φ : V ≃ₗ V`
with `Q_b(p + Φ w) = Q_b(w)`, transferring the 2-family parity law to EVERY point `p ∈ Q_b⁻¹(0)`! -/
private lemma exists_shift_parity_f2 {b : ℕ}
    (p : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (Wref : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hd : finrank (ZMod 2) Wref = b)
    (hQ : ∀ w ∈ Wref, hyperbolicQ (ZMod 2) b (p + w) = 0) :
    ∃ fam : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) → ℕ,
      ∀ W₁ W₂ : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
        finrank (ZMod 2) W₁ = b → finrank (ZMod 2) W₂ = b →
        (∀ w ∈ W₁, hyperbolicQ (ZMod 2) b (p + w) = 0) →
        (∀ w ∈ W₂, hyperbolicQ (ZMod 2) b (p + w) = 0) →
        finrank (ZMod 2) ↥(W₁ ⊓ W₂) % 2 = (b + fam W₁ + fam W₂) % 2 ∧ fam W₁ < 2 ∧ fam W₂ < 2 := by
  classical
  have hQp : hyperbolicQ (ZMod 2) b p = 0 := by simpa using hQ 0 Wref.zero_mem
  have hiso : Wref ≤ hypPerp Wref := (hyperbolic_const_sheet_totally_isotropic p Wref 0 hQ).1; have hperp : hypPerp Wref = Wref := (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp Wref; omega)).symm
  let eBas := Module.finBasisOfFinrankEq (ZMod 2) Wref hd; let e : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun i => (eBas i).1; have he_mem : ∀ i, e i ∈ Wref := fun i => (eBas i).2
  let Ψ : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    { toFun := fun v i => hyperbolicPolar (ZMod 2) b (e i) v
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => by simp [map_smul] }
  have hkerΨ : LinearMap.ker Ψ = Wref := by
    rw [← hperp]; ext v; simp only [LinearMap.mem_ker, Ψ, funext_iff, Pi.zero_apply]; constructor
    · intro h w hw; have hw_val : w = ∑ i : Fin b, eBas.repr ⟨w, hw⟩ i • e i := by have h := congrArg Subtype.val (eBas.sum_repr ⟨w, hw⟩); rw [Submodule.coe_sum] at h; exact h.symm
      rw [hw_val, hyperbolicPolar_symm, map_sum, LinearMap.sum_apply]; exact Finset.sum_eq_zero fun i _ => by have hi : hyperbolicPolar (ZMod 2) b (e i) v = 0 := h i; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hi, mul_zero]
    · intro hv i; change hyperbolicPolar (ZMod 2) b (e i) v = 0; rw [hyperbolicPolar_symm]; exact hv (e i) (he_mem i)
  have hΨ_surj : Function.Surjective Ψ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ; have hV : finrank (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)) = 2 * b := by simp; ring
    rw [hkerΨ, hd] at hrn; exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  choose g hg using fun j : Fin b => hΨ_surj (Pi.single j 1); have heg : ∀ i j : Fin b, hyperbolicPolar (ZMod 2) b (e i) (g j) = if i = j then 1 else 0 := fun i j => by simpa [Ψ, Pi.single_apply, eq_comm] using congrFun (hg j) i
  let f : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun j =>
    g j + ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j), hyperbolicPolar (ZMod 2) b (g i) (g j) • e i
  have hef : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (e k) (f j) = if k = j then 1 else 0 := fun k j => by
    simp only [f, map_add, map_sum, map_smul, smul_eq_mul, heg]; rw [Finset.sum_eq_zero fun i _ => by rw [hiso (he_mem k) (e i) (he_mem i), mul_zero], add_zero]
  have hpol_self0 : ∀ v : (Fin b → ZMod 2) × (Fin b → ZMod 2), hyperbolicPolar (ZMod 2) b v v = 0 := fun v => by rw [hyperbolicPolar_self, two_mul]; exact char2_add_self _
  have hff : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (f k) (f j) = 0 := by
    have hlt : ∀ k j : Fin b, k < j → hyperbolicPolar (ZMod 2) b (f k) (f j) = 0 := fun k j hkj => by
      have h1 : hyperbolicPolar (ZMod 2) b (f k) (f j) =
          hyperbolicPolar (ZMod 2) b (g k) (g j) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j), hyperbolicPolar (ZMod 2) b (g i) (g j) * hyperbolicPolar (ZMod 2) b (g k) (e i) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < k), hyperbolicPolar (ZMod 2) b (g i) (g k) * hyperbolicPolar (ZMod 2) b (e i) (g j) := by
        have hzero : ∀ x : Fin b, ∑ x1 ∈ Finset.univ.filter (fun i : Fin b => i < k),
            hyperbolicPolar (ZMod 2) b (g x1) (g k) * hyperbolicPolar (ZMod 2) b (e x1) (e x) = 0 := fun x =>
          Finset.sum_eq_zero fun x1 _ => by rw [hiso (he_mem x1) (e x) (he_mem x), mul_zero]
        simp only [f, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hzero, add_zero]
        ring
      rw [h1]
      have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < j),
          hyperbolicPolar (ZMod 2) b (g i) (g j) * hyperbolicPolar (ZMod 2) b (g k) (e i) =
          hyperbolicPolar (ZMod 2) b (g k) (g j) := by
        rw [Finset.sum_eq_single k]
        · rw [hyperbolicPolar_symm (g k) (e k), heg k k]; simp
        · intro i _ hik; rw [hyperbolicPolar_symm (g k) (e i), heg i k]; simp [hik]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩) h
      have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin b => i < k),
          hyperbolicPolar (ZMod 2) b (g i) (g k) * hyperbolicPolar (ZMod 2) b (e i) (g j) = 0 :=
        Finset.sum_eq_zero fun i hi => by have hij : i ≠ j := ne_of_lt (lt_trans (Finset.mem_filter.mp hi).2 hkj); rw [heg i j]; simp [hij]
      rw [hs1, hs2, add_zero]; exact char2_add_self _
    intro k j; rcases lt_trichotomy k j with h | rfl | h
    · exact hlt k j h
    · exact hpol_self0 (f k)
    · rw [hyperbolicPolar_symm]; exact hlt j k h
  let f' : Fin b → (Fin b → ZMod 2) × (Fin b → ZMod 2) := fun j => f j + hyperbolicQ (ZMod 2) b (p + f j) • e j
  have hef' : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (e k) (f' j) = if k = j then 1 else 0 := fun k j => by simp only [f', map_add, map_smul, smul_eq_mul, hef, hiso (he_mem k) (e j) (he_mem j), mul_zero, add_zero]
  have hff' : ∀ k j : Fin b, hyperbolicPolar (ZMod 2) b (f' k) (f' j) = 0 := fun k j => by
    by_cases hkj : k = j
    · subst hkj; exact hpol_self0 (f' k)
    · simp only [f', map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hff k j, hiso (he_mem k) (e j) (he_mem j), hef k j, hkj, ↓reduceIte, mul_zero, add_zero, zero_add]
      rw [hyperbolicPolar_symm, hef j k]; simp [Ne.symm hkj]
  have hQf' : ∀ j : Fin b, hyperbolicQ (ZMod 2) b (p + f' j) = 0 := fun j => by
    let c := hyperbolicQ (ZMod 2) b (p + f j); have hpe : hyperbolicPolar (ZMod 2) b p (e j) + hyperbolicQ (ZMod 2) b (e j) = 0 := by have h := hQ (e j) (he_mem j); rw [hyperbolicQ_add, hQp, zero_add] at h; exact h
    have hc2 : c * c = c := by rcases zmod2_eq_zero_or_one c with h | h <;> rw [h] <;> decide
    rw [show p + f' j = (p + f j) + c • e j by simp only [f', c]; abel,
      hyperbolicQ_add, hyperbolicQ_smul, map_add, LinearMap.add_apply, map_smul, smul_eq_mul,
      map_smul, smul_eq_mul, hyperbolicPolar_symm (f j) (e j), hef j j]
    simp only [↓reduceIte, mul_one, hc2]; have h1 : c * hyperbolicPolar (ZMod 2) b p (e j) + c * hyperbolicQ (ZMod 2) b (e j) = 0 := by rw [← mul_add, hpe, mul_zero]
    linear_combination h1 + char2_add_self c
  let Φlin : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) →ₗ[ZMod 2] ((Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    { toFun := fun w => ∑ i : Fin b, w.1 i • e i + ∑ j : Fin b, w.2 j • f' j
      map_add' := fun a c => by
        change ∑ i : Fin b, (a.1 i + c.1 i) • e i + ∑ j : Fin b, (a.2 j + c.2 j) • f' j =
          (∑ i : Fin b, a.1 i • e i + ∑ j : Fin b, a.2 j • f' j) +
          (∑ i : Fin b, c.1 i • e i + ∑ j : Fin b, c.2 j • f' j)
        simp only [add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun c w => by
        change ∑ i : Fin b, (c * w.1 i) • e i + ∑ j : Fin b, (c * w.2 j) • f' j =
          c • (∑ i : Fin b, w.1 i • e i + ∑ j : Fin b, w.2 j • f' j)
        simp only [mul_smul, ← Finset.smul_sum, smul_add] }
  have hΦ_inj : Function.Injective Φlin := by
    rw [injective_iff_map_eq_zero]; intro w hw; apply Prod.ext <;> funext k
    · have h := congrArg (hyperbolicPolar (ZMod 2) b (f' k)) hw
      simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
        map_zero, hff', mul_zero, Finset.sum_const_zero, add_zero] at h
      have hs : ∑ i : Fin b, w.1 i * hyperbolicPolar (ZMod 2) b (f' k) (e i) = w.1 k := by
        rw [Finset.sum_eq_single k]
        · rw [hyperbolicPolar_symm, hef' k k]; simp
        · intro i _ hik; rw [hyperbolicPolar_symm, hef' i k]; simp [hik]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      rwa [hs] at h
    · have h := congrArg (hyperbolicPolar (ZMod 2) b (e k)) hw
      simp only [Φlin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, smul_eq_mul,
        map_zero, hiso (he_mem k) (e _) (he_mem _), mul_zero, Finset.sum_const_zero, zero_add] at h
      have hs : ∑ j : Fin b, w.2 j * hyperbolicPolar (ZMod 2) b (e k) (f' j) = w.2 k := by
        rw [Finset.sum_eq_single k]
        · rw [hef' k k]; simp
        · intro j _ hjk; rw [hef' k j]; simp [Ne.symm hjk]
        · intro hm; exact absurd (Finset.mem_univ k) hm
      rwa [hs] at h
  let Φ : ((Fin b → ZMod 2) × (Fin b → ZMod 2)) ≃ₗ[ZMod 2] ((Fin b → ZMod 2) × (Fin b → ZMod 2)) := LinearEquiv.ofBijective Φlin ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
  have hΦ : ∀ w, hyperbolicQ (ZMod 2) b (p + Φ w) = hyperbolicQ (ZMod 2) b w := by
    have hQ_sum_f' : ∀ (S : Finset (Fin b)) (y : Fin b → ZMod 2),
        hyperbolicQ (ZMod 2) b (p + ∑ j ∈ S, y j • f' j) = 0 := fun S y => by
      induction S using Finset.induction_on with
      | empty => simpa using hQp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, show p + (y a • f' a + ∑ j ∈ s, y j • f' j) =
          (p + ∑ j ∈ s, y j • f' j) + y a • f' a by abel, hyperbolicQ_add, ih, zero_add]
        have hpol_s : hyperbolicPolar (ZMod 2) b (p + ∑ j ∈ s, y j • f' j) (y a • f' a) =
            y a * hyperbolicPolar (ZMod 2) b p (f' a) := by
          simp only [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, map_smul,
            LinearMap.smul_apply, smul_eq_mul, hff', mul_zero, Finset.sum_const_zero, add_zero]
        rw [hpol_s, hyperbolicQ_smul]; rcases zmod2_eq_zero_or_one (y a) with hy | hy
        · simp [hy]
        · rw [hy, one_mul, one_mul, one_mul]; have h := hQf' a; rw [hyperbolicQ_add, hQp, zero_add] at h; exact h
    intro w; let u : (Fin b → ZMod 2) × (Fin b → ZMod 2) := ∑ i : Fin b, w.1 i • e i; let v : (Fin b → ZMod 2) × (Fin b → ZMod 2) := ∑ j : Fin b, w.2 j • f' j
    have hQu : hyperbolicQ (ZMod 2) b (p + u) = 0 := hQ u (Submodule.sum_mem Wref fun i _ => Wref.smul_mem _ (he_mem i)); have hQv : hyperbolicQ (ZMod 2) b (p + v) = 0 := hQ_sum_f' Finset.univ w.2
    have hQadd_p : hyperbolicQ (ZMod 2) b (p + (u + v)) =
        hyperbolicQ (ZMod 2) b (p + u) + hyperbolicQ (ZMod 2) b (p + v) +
        hyperbolicQ (ZMod 2) b p + hyperbolicPolar (ZMod 2) b u v := by
      have h1 := hyperbolicQ_add (p + u) v; have h2 := hyperbolicQ_add p v; rw [show p + (u + v) = (p + u) + v by abel, h1, map_add, LinearMap.add_apply, h2]; linear_combination -char2_add_self (hyperbolicQ (ZMod 2) b p)
    change hyperbolicQ (ZMod 2) b (p + (u + v)) = dotProduct w.1 w.2; rw [hQadd_p, hQu, hQv, hQp, zero_add, zero_add, zero_add]
    simp only [u, v, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hef', dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hji; simp [hji]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  refine ⟨fun W => finrank (ZMod 2) ↥(W.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) % 2, fun W₁ W₂ hd₁ hd₂ hQ₁ hQ₂ => ?_⟩
  have hQ1' : ∀ w ∈ W₁.map Φ.symm.toLinearMap, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩; change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0; rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ₁ u hu
  have hQ2' : ∀ w ∈ W₂.map Φ.symm.toLinearMap, hyperbolicQ (ZMod 2) b w = 0 := fun w hw => by rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩; change hyperbolicQ (ZMod 2) b (Φ.symm u) = 0; rw [← hΦ (Φ.symm u), Φ.apply_symm_apply]; exact hQ₂ u hu
  have hpar := hyperbolic_max_ts_inter_parity (W₁.map Φ.symm.toLinearMap) (W₂.map Φ.symm.toLinearMap)
    (by rw [LinearEquiv.finrank_map_eq, hd₁]) (by rw [LinearEquiv.finrank_map_eq, hd₂]) hQ1' hQ2'
  have hinf_eq : finrank (ZMod 2) ↥(W₁.map Φ.symm.toLinearMap ⊓ W₂.map Φ.symm.toLinearMap) = finrank (ZMod 2) ↥(W₁ ⊓ W₂) := by
    have hmap : (W₁ ⊓ W₂).map Φ.symm.toLinearMap = W₁.map Φ.symm.toLinearMap ⊓ W₂.map Φ.symm.toLinearMap := by
      ext x; simp only [Submodule.mem_map, Submodule.mem_inf]; constructor
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨u, h1, rfl⟩, ⟨u, h2, rfl⟩⟩
      · rintro ⟨⟨u1, h1, hu1⟩, ⟨u2, h2, hu2⟩⟩
        exact ⟨u1, ⟨h1, by rw [Φ.symm.injective (hu1.trans hu2.symm)]; exact h2⟩, hu1⟩
    rw [← hmap, LinearEquiv.finrank_map_eq]
  have hmod_eq : finrank (ZMod 2) ↥(W₁ ⊓ W₂) % 2 =
      (b + finrank (ZMod 2) ↥(W₁.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) % 2 +
        finrank (ZMod 2) ↥(W₂.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) % 2) % 2 := by
    have h1 : finrank (ZMod 2) ↥(W₁ ⊓ W₂) % 2 =
        (b + finrank (ZMod 2) ↥(W₁.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b) +
          finrank (ZMod 2) ↥(W₂.map Φ.symm.toLinearMap ⊓ stdW0 (ZMod 2) b)) % 2 := by
      rw [← hinf_eq]; exact hpar
    rw [h1]; omega
  exact ⟨hmod_eq, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

open Classical in
/-- All-affine `𝔽₂` directional multiplicity ceiling: `2^(b - 1) + c(v) ≤ |I|` for EVERY `v ≠ 0`! -/
private lemma hyperbolic_f2_dir_mult_le {b : ℕ} (hb : 1 ≤ b)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (z α + w) = 0)
    (hcov : ∀ p : (Fin b → ZMod 2) × (Fin b → ZMod 2),
      hyperbolicQ (ZMod 2) b p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α))
    (v : (Fin b → ZMod 2) × (Fin b → ZMod 2)) (hv0 : v ≠ 0) :
    2 ^ (b - 1) + (I.filter fun α => finrank (ZMod 2) (W α) = b ∧ v ∈ W α).card ≤ I.card := by
  classical
  let V := (Fin b → ZMod 2) × (Fin b → ZMod 2)
  let Ev : Finset V := Finset.univ.filter fun x =>
    hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = hyperbolicQ (ZMod 2) b v + 1
  have hEv_card : Ev.card = 2 ^ (2 * b - 2) := by
    rcases zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) b v) with hQv | hQv
    · have heq : Ev = Finset.univ.filter fun x => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x ≠ 0 := by
        ext x; simp only [Ev, hQv, zero_add, Finset.mem_filter, Finset.mem_univ, true_and]; rcases zmod2_eq_zero_or_one (hyperbolicPolar (ZMod 2) b v x) with h | h <;> simp [h]
      rw [heq]; have h := hyperbolic_outside_perp_card (K := ZMod 2) hb v hQv hv0; rw [ZMod.card] at h; simpa using h
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have heq : Ev = Finset.univ.filter fun x => hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0 := by ext x; simp only [Ev, hQv, h11, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq]; let H := Finset.univ.filter fun x : V => hyperbolicPolar (ZMod 2) b v x = 0; let H1 := Finset.univ.filter fun x : V => hyperbolicQ (ZMod 2) b x = 1 ∧ hyperbolicPolar (ZMod 2) b v x = 0
      have hpol_vv : hyperbolicPolar (ZMod 2) b v v = 0 := by rw [hyperbolicPolar_self, two_mul]; exact char2_add_self _
      have hbij : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card = H1.card :=
        Finset.card_bij (fun x _ => x + v)
          (fun x hx => by
            have hx' := (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [hyperbolicQ_add, hx'.1, hQv, hyperbolicPolar_symm, hx'.2]; simp,
              by rw [map_add, hx'.2, hpol_vv, add_zero]⟩)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun y hy => by
            have hy' := (Finset.mem_filter.mp hy).2
            exact ⟨y + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by rw [hyperbolicQ_add, hy'.1, hQv, hyperbolicPolar_symm, hy'.2, add_zero]; exact h11,
              by rw [map_add, hy'.2, hpol_vv, add_zero]⟩, by rw [add_assoc, char2_add_self v, add_zero]⟩)
      have hpart : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card + H1.card = H.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun x _ h1 h2 => by rw [h1.1] at h2; exact absurd h2.1 (by decide))]; congr 1; ext x; simp only [H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) b x) with h | h <;> simp [h]
      have hH_card : H.card = 2 ^ (2 * b - 1) := by
        let L : V →ₗ[ZMod 2] ZMod 2 := hyperbolicPolar (ZMod 2) b v; have hL_ne : L ≠ 0 := fun h0 => hv0 (hyperbolicPolar_nondegen v fun x => congrArg (fun f => f x) h0)
        have hL_surj : Function.Surjective L := by
          have hex : ∃ w, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
          obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
        have hker : finrank (ZMod 2) (LinearMap.ker L) = 2 * b - 1 := by
          have hrn := LinearMap.finrank_range_add_finrank_ker L; have hV : finrank (ZMod 2) V = 2 * b := by simp [V]; ring
          rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self] at hrn; omega
        have h1 : H.card = Fintype.card (LinearMap.ker L) := by
          rw [Fintype.card_subtype]; refine congrArg Finset.card (Finset.ext fun x => ?_)
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker, L]
        rw [h1, Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hker, ZMod.card]
      have hpow : 2 ^ (2 * b - 1) = 2 * 2 ^ (2 * b - 2) := by
        conv_lhs => rw [show 2 * b - 1 = (2 * b - 2) + 1 by omega, pow_succ']
      have hcard_eq : (Finset.univ.filter fun x : V =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card =
          (Finset.univ.filter fun x =>
          hyperbolicQ (ZMod 2) b x = 0 ∧ hyperbolicPolar (ZMod 2) b v x = 0).card := rfl
      rw [← hbij, hcard_eq, hH_card, hpow] at hpart; omega
  let Iout : Finset ι := I.filter fun α => ¬ (finrank (ZMod 2) (W α) = b ∧ v ∈ W α)
  have hEv_cov : Ev ⊆ Iout.biUnion fun α => Ev.filter fun x => x ∈ affineSheetSet (z α) (W α) := fun x hx => by
    have hx' := (Finset.mem_filter.mp hx).2; obtain ⟨α, hαI, hxS⟩ := hcov x hx'.1
    have hnot : ¬ (finrank (ZMod 2) (W α) = b ∧ v ∈ W α) := fun ⟨_, hvW⟩ => by
      have hxv : (x + v) - z α ∈ W α := by rw [show (x + v) - z α = (x - z α) + v by abel]; exact (W α).add_mem hxS hvW
      have hQxv : hyperbolicQ (ZMod 2) b (x + v) = 0 := by have h := hin α hαI _ hxv; rwa [add_sub_cancel] at h
      rw [hyperbolicQ_add, hx'.1, zero_add, hyperbolicPolar_symm, hx'.2] at hQxv; exact absurd (show (1 : ZMod 2) = 0 by linear_combination hQxv - char2_add_self (hyperbolicQ (ZMod 2) b v)) (by decide)
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hnot⟩, Finset.mem_filter.mpr ⟨hx, hxS⟩⟩
  have hhit_le : ∀ α ∈ Iout, (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card ≤ 2 ^ (b - 1) := fun α hα => by
    have hα' := Finset.mem_filter.mp hα; have ⟨hiso, hle_b⟩ := hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hα'.1)
    by_cases hdb : finrank (ZMod 2) (W α) = b
    · have hvnot : v ∉ W α := fun hvW => hα'.2 ⟨hdb, hvW⟩; have hperp : hypPerp (W α) = W α := (Submodule.eq_of_le_of_finrank_eq hiso (by have := finrank_add_finrank_hypPerp (W α); omega)).symm
      let L : W α →ₗ[ZMod 2] ZMod 2 := (hyperbolicPolar (ZMod 2) b v).comp (W α).subtype; have hL_ne : L ≠ 0 := fun h0 => hvnot (hperp ▸ fun w hw => congrArg (fun f => f ⟨w, hw⟩) h0)
      have hL_surj : Function.Surjective L := by
        have hex : ∃ w : W α, L w ≠ 0 := by by_contra h; push Not at h; exact hL_ne (LinearMap.ext h)
        obtain ⟨w, hw⟩ := hex; intro c; exact ⟨(c * (L w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
      have hker : finrank (ZMod 2) (LinearMap.ker L) = b - 1 := by have hrn := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hL_surj, finrank_top, Module.finrank_self, hdb] at hrn; omega
      let c0 : ZMod 2 := hyperbolicQ (ZMod 2) b v + 1 - hyperbolicPolar (ZMod 2) b v (z α); obtain ⟨w₀, hw₀⟩ := hL_surj c0
      have hsub : (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card ≤
          (Finset.univ.filter fun w : W α => L w = c0).card :=
        Finset.card_le_card_of_injOn (fun x => if h : x ∈ affineSheetSet (z α) (W α) then ⟨x - z α, h⟩ else (0 : W α))
          (fun x hx => by
            have hx' := Finset.mem_filter.mp hx; have hxE := (Finset.mem_filter.mp hx'.1).2; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hx'.2, ↓reduceDIte]
            change hyperbolicPolar (ZMod 2) b v (x - z α) = c0; rw [map_sub, hxE.2])
          (fun x₁ hx₁ x₂ hx₂ hEq => by
            have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2; simp only [h1, h2, ↓reduceDIte] at hEq
            exact sub_left_inj.mp (congrArg Subtype.val hEq))
      have hfib : (Finset.univ.filter fun w : W α => L w = c0).card = 2 ^ (b - 1) := by
        have hbij : (Finset.univ.filter fun w : W α => L w = c0) =
            (Finset.univ.filter fun w : W α => L w = 0).image (fun u => u + w₀) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hw => ⟨w - w₀, by rw [map_sub, hw, hw₀, sub_self], sub_add_cancel w w₀⟩,
            fun ⟨u, hu, hEq⟩ => by rw [← hEq, map_add, hu, zero_add, hw₀]⟩
        have hker_card : (Finset.univ.filter fun w : W α => L w = 0).card = Fintype.card (LinearMap.ker L) := by
          rw [Fintype.card_subtype]; refine congrArg Finset.card (Finset.ext fun w => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.mem_ker]
        rw [hbij, Finset.card_image_of_injective _ (add_left_injective w₀), hker_card,
          Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L), hker, ZMod.card]
      omega
    · calc (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card
          ≤ (Finset.univ.filter fun x : V => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        _ = 2 ^ finrank (ZMod 2) (W α) := by rw [card_affineSheet, ZMod.card]
        _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : 2 ^ (2 * b - 2) ≤ Iout.card * 2 ^ (b - 1) := by
    calc 2 ^ (2 * b - 2) = Ev.card := hEv_card.symm
      _ ≤ (Iout.biUnion fun α => Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hEv_cov
      _ ≤ ∑ α ∈ Iout, (Ev.filter fun x => x ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ Iout, 2 ^ (b - 1) := Finset.sum_le_sum hhit_le
      _ = Iout.card * 2 ^ (b - 1) := by simp
  rw [show 2 ^ (2 * b - 2) = 2 ^ (b - 1) * 2 ^ (b - 1) by rw [← pow_add]; congr 1; omega] at hmul; have hIout_ge := Nat.le_of_mul_le_mul_right hmul (by positivity); have hpart := card_filter_add_not I (fun α => finrank (ZMod 2) (W α) = b ∧ v ∈ W α)
  change (I.filter fun α => finrank (ZMod 2) (W α) = b ∧ v ∈ W α).card + Iout.card = I.card at hpart; omega

private def phiWeight (m : ℕ) : ℕ :=
  2 * m * (m - 1) - (m / 2) * (m / 2 - 1) - ((m + 1) / 2) * ((m + 1) / 2 - 1)

private def epMin (m : ℕ) : ℕ :=
  (m / 2) * (m / 2 - 1) / 2 + ((m + 1) / 2) * ((m + 1) / 2 - 1) / 2

private lemma two_mul_phiWeight_eq (m : ℕ) : 2 * phiWeight m = 3 * m * m - 2 * m - m % 2 := by
  unfold phiWeight; rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t) / 2 = t := by omega
    have h2 : (t + t + 1) / 2 = t := by omega
    have h3 : (t + t) % 2 = 0 := by omega
    rw [h1, h2, h3]
    cases t with
    | zero => simp
    | succ k =>
      have hk1 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
      have hA : (k + 1) * k ≤ 2 * (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) := by rw [hk1]; nlinarith
      have hB : (k + 1) * k ≤ 2 * (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) - (k + 1) * k := by
        rw [hk1]; have : (k + 1) * k + (k + 1) * k ≤ 2 * (k + 1 + (k + 1)) * (2 * k + 1) := by nlinarith
        omega
      have hC : 2 * (k + 1 + (k + 1)) ≤ 3 * (k + 1 + (k + 1)) * (k + 1 + (k + 1)) := by nlinarith
      have hZ : ((2 * (2 * (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) - (k + 1) * k - (k + 1) * k) : ℕ) : ℤ) =
          ((3 * (k + 1 + (k + 1)) * (k + 1 + (k + 1)) - 2 * (k + 1 + (k + 1)) - 0 : ℕ) : ℤ) := by
        rw [Nat.sub_zero, Nat.cast_mul, Nat.cast_sub hB, Nat.cast_sub hA, Nat.cast_sub hC, hk1]
        push_cast; ring
      simp only [Nat.add_sub_cancel] at hZ ⊢; exact_mod_cast hZ
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have h3 : (2 * t + 1) % 2 = 1 := by omega
    rw [h1, h2, h3]
    cases t with
    | zero => simp
    | succ k =>
      have hA : (k + 1) * k ≤ 2 * (2 * (k + 1) + 1) * (2 * (k + 1)) := by nlinarith
      have hB : (k + 1 + 1) * (k + 1) ≤ 2 * (2 * (k + 1) + 1) * (2 * (k + 1)) - (k + 1) * k := by
        have : (k + 1) * k + (k + 1 + 1) * (k + 1) ≤ 2 * (2 * (k + 1) + 1) * (2 * (k + 1)) := by nlinarith
        omega
      have hC : 2 * (2 * (k + 1) + 1) ≤ 3 * (2 * (k + 1) + 1) * (2 * (k + 1) + 1) := by nlinarith
      have hD : 1 ≤ 3 * (2 * (k + 1) + 1) * (2 * (k + 1) + 1) - 2 * (2 * (k + 1) + 1) := by
        have : 2 * (2 * (k + 1) + 1) + 1 ≤ 3 * (2 * (k + 1) + 1) * (2 * (k + 1) + 1) := by nlinarith
        omega
      have hZ : ((2 * (2 * (2 * (k + 1) + 1) * (2 * (k + 1)) - (k + 1) * k - (k + 1 + 1) * (k + 1)) : ℕ) : ℤ) =
          ((3 * (2 * (k + 1) + 1) * (2 * (k + 1) + 1) - 2 * (2 * (k + 1) + 1) - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hB, Nat.cast_sub hA, Nat.cast_sub hD, Nat.cast_sub hC]
        push_cast; ring
      simp only [Nat.add_sub_cancel] at hZ ⊢; exact_mod_cast hZ

private lemma phiWeight_ge_same_opp (g l : ℕ) :
    g * (g - 1) + l * (l - 1) + 4 * g * l ≤ phiWeight (g + l) := by
  have h1 := two_mul_phiWeight_eq (g + l)
  have hZ : ((2 * (g * (g - 1) + l * (l - 1) + 4 * g * l) : ℕ) : ℤ) ≤
      ((3 * (g + l) * (g + l) - 2 * (g + l) - (g + l) % 2 : ℕ) : ℤ) := by
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ k => simp [Nat.cast_add]; ring
    have hA : 2 * (g + l) ≤ 3 * (g + l) * (g + l) := by cases g + l <;> nlinarith
    have hB : (g + l) % 2 ≤ 3 * (g + l) * (g + l) - 2 * (g + l) := by
      cases hgl : g + l with
      | zero => simp
      | succ k =>
        have hlt := Nat.mod_lt (k + 1) (by omega : 0 < 2); have : 2 * (k + 1) + 1 ≤ 3 * (k + 1) * (k + 1) := by nlinarith
        omega
    rw [Nat.cast_sub hB, Nat.cast_sub hA, Nat.cast_mul, Nat.cast_add, Nat.cast_add, hcase g, hcase l]; rcases Nat.mod_two_eq_zero_or_one (g + l) with hm0 | hm1
    · rw [hm0]; push_cast; nlinarith [sq_nonneg ((g : ℤ) - (l : ℤ))]
    · rw [hm1]; push_cast; have hne0 : (g : ℤ) - (l : ℤ) ≠ 0 := by omega
      have habs := Int.one_le_abs hne0; nlinarith [sq_abs ((g : ℤ) - (l : ℤ))]
  have hN : 2 * (g * (g - 1) + l * (l - 1) + 4 * g * l) ≤ 2 * phiWeight (g + l) := by rw [h1]; exact_mod_cast hZ
  omega

private lemma epMin_le_same_pairs (g l : ℕ) :
    epMin (g + l) ≤ g * (g - 1) / 2 + l * (l - 1) / 2 := by
  have hev : ∀ n : ℕ, Even (n * (n - 1)) := fun n => by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
  have h1 := phiWeight_ge_same_opp g l
  have htot : g * (g - 1) + l * (l - 1) + 2 * g * l = (g + l) * ((g + l) - 1) := by
    have hcase : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) ^ 2 - (n : ℤ) := fun n => by
      cases n with | zero => simp | succ k => simp [Nat.cast_add]; ring
    have hZ : ((g * (g - 1) + l * (l - 1) + 2 * g * l : ℕ) : ℤ) = (((g + l) * ((g + l) - 1) : ℕ) : ℤ) := by rw [Nat.cast_add, Nat.cast_add, hcase g, hcase l, hcase (g + l)]; push_cast; ring
    exact_mod_cast hZ
  have hmul2 : 2 * (g + l) * (g + l - 1) = 2 * ((g + l) * (g + l - 1)) := by ring
  rcases hev ((g + l) / 2) with ⟨a, ha⟩; rcases hev (((g + l) + 1) / 2) with ⟨b, hb⟩; rcases hev g with ⟨c, hc⟩; rcases hev l with ⟨d, hd⟩
  by_cases hgl : g + l ≤ 1
  · have h0 : epMin (g + l) = 0 := by
      have hcases : g + l = 0 ∨ g + l = 1 := by omega
      rcases hcases with h | h <;> rw [h] <;> decide
    omega
  · have h2tot : 2 * (g + l) * (g + l - 1) = 4 * c + 4 * d + 4 * g * l := by
      rw [hmul2, ← htot, hc, hd]; ring
    have hpos : 0 < c + c + (d + d) + 4 * g * l := by
      rw [← hc, ← hd]; rcases eq_or_ne g 0 with rfl | hg0
      · have hl2 : 2 ≤ l := by omega
        have : 2 * 1 ≤ l * (l - 1) := Nat.mul_le_mul hl2 (by omega); omega
      · rcases eq_or_ne l 0 with rfl | hl0
        · have hg2 : 2 ≤ g := by omega
          have : 2 * 1 ≤ g * (g - 1) := Nat.mul_le_mul hg2 (by omega); omega
        · have hgl1 : 1 ≤ g * l := Nat.mul_pos (Nat.pos_of_ne_zero hg0) (Nat.pos_of_ne_zero hl0); have h4gl : 4 ≤ 4 * g * l := by rw [mul_assoc]; omega
          omega
    unfold phiWeight at h1; rw [h2tot, ha, hb, hc, hd] at h1; unfold epMin; rw [ha, hb, hc, hd]
    rw [show (a + a) / 2 = a by omega, show (b + b) / 2 = b by omega,
        show (c + c) / 2 = c by omega, show (d + d) / 2 = d by omega]
    omega

private lemma phiWeight_two_mul_le (m M : ℕ) (h1 : 1 ≤ m) (hmM : m ≤ M) (hM : 2 ≤ M) :
    2 * phiWeight m ≤ (3 * M + 2) * (m - 1) := by
  rw [two_mul_phiWeight_eq]
  cases m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero => simp
    | succ m'' =>
      have hA : 2 * (m'' + 2) ≤ 3 * (m'' + 2) * (m'' + 2) := by nlinarith
      have hB : (m'' + 2) % 2 ≤ 3 * (m'' + 2) * (m'' + 2) - 2 * (m'' + 2) := by
        have hlt := Nat.mod_lt (m'' + 2) (by omega : 0 < 2); have : 2 * (m'' + 2) + 1 ≤ 3 * (m'' + 2) * (m'' + 2) := by nlinarith
        omega
      have hZ : ((3 * (m'' + 2) * (m'' + 2) - 2 * (m'' + 2) - (m'' + 2) % 2 : ℕ) : ℤ) ≤
          (((3 * M + 2) * (m'' + 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hB, Nat.cast_sub hA]; push_cast; have : (m'' + 2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmM
        nlinarith [Nat.zero_le ((m'' + 2) % 2)]
      exact_mod_cast hZ

private lemma epMin_sq_bound (M : ℕ) (hM : 2 ≤ M) :
    (M + 1) ^ 2 ≤ 4 * (epMin M + (M - 1)) + 5 := by
  unfold epMin; rcases Nat.even_or_odd M with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (t + t) / 2 = t := by omega
    have h2 : (t + t + 1) / 2 = t := by omega
    rw [h1, h2]
    have hev : Even (t * (t - 1)) := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
    rcases hev with ⟨a, ha⟩
    cases t with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel] at ha ⊢; rw [ha, show (a + a) / 2 = a by omega, show k + 1 + (k + 1) - 1 = 2 * k + 1 by omega]; nlinarith
  · have h1 : (2 * t + 1) / 2 = t := by omega
    have h2 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    rw [h1, h2]
    have hev1 : Even (t * (t - 1)) := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
    have hev2 : Even ((t + 1) * t) := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    rcases hev1 with ⟨a, ha⟩; rcases hev2 with ⟨b, hb⟩
    cases t with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel] at ha hb ⊢; rw [ha, hb, show (a + a) / 2 = a by omega, show (b + b) / 2 = b by omega]; nlinarith

private lemma phiWeight_convex_slope (m M2 : ℕ) (h1 : 1 ≤ m) (hm : m ≤ M2) (hM2 : 3 ≤ M2) :
    (M2 - 2) * phiWeight m ≤ (M2 - 2) * (if 2 ≤ m then 4 else 0) +
      (phiWeight M2 - 4) * (if 2 ≤ m then m - 2 else m - 1) := by
  by_cases hm1 : m = 1
  · subst hm1; simp [phiWeight]
  · have hm2 : 2 ≤ m := by omega
    simp only [hm2, ↓reduceIte]; have hphi_m := two_mul_phiWeight_eq m; have hphi_M := two_mul_phiWeight_eq M2; have hA1 : 2 * m ≤ 3 * m * m := by nlinarith
    have hB1 : m % 2 ≤ 3 * m * m - 2 * m := by
      have hlt := Nat.mod_lt m (by omega : 0 < 2); have : 2 * m + 1 ≤ 3 * m * m := by nlinarith
      omega
    have hA2 : 2 * M2 ≤ 3 * M2 * M2 := by nlinarith
    have hB2 : M2 % 2 ≤ 3 * M2 * M2 - 2 * M2 := by
      have hlt := Nat.mod_lt M2 (by omega : 0 < 2); have : 2 * M2 + 1 ≤ 3 * M2 * M2 := by nlinarith
      omega
    have hC2 : 8 ≤ 3 * M2 * M2 - 2 * M2 - M2 % 2 := by
      have hlt := Nat.mod_lt M2 (by omega : 0 < 2); have : 8 + 2 * M2 + 1 ≤ 3 * M2 * M2 := by nlinarith
      omega
    have hge4 : 4 ≤ phiWeight M2 := by omega
    have hZ : (((M2 - 2) * (2 * phiWeight m) : ℕ) : ℤ) ≤
        (((M2 - 2) * 8 + (2 * phiWeight M2 - 8) * (m - 2) : ℕ) : ℤ) := by
      rw [hphi_m, hphi_M]; push_cast
      rw [Nat.cast_sub (by omega : 2 ≤ M2), Nat.cast_sub hB1, Nat.cast_sub hA1,
        Nat.cast_sub hC2, Nat.cast_sub hB2, Nat.cast_sub hA2, Nat.cast_sub hm2]; push_cast
      have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
      have hmMZ : (m : ℤ) ≤ (M2 : ℤ) := by exact_mod_cast hm
      have hM2Z : (3 : ℤ) ≤ (M2 : ℤ) := by exact_mod_cast hM2
      have hmod1 : (0 : ℤ) ≤ (m % 2 : ℤ) ∧ (m % 2 : ℤ) ≤ 1 := ⟨by omega, by omega⟩; have hmod2 : (0 : ℤ) ≤ (M2 % 2 : ℤ) ∧ (M2 % 2 : ℤ) ≤ 1 := ⟨by omega, by omega⟩
      by_cases hmeq : m = M2
      · subst hmeq; linarith
      · by_cases hm2eq : m = 2
        · subst hm2eq; simp
        · have hm3 : (3 : ℤ) ≤ (m : ℤ) := by omega
          have hlt : (m : ℤ) + 1 ≤ (M2 : ℤ) := by omega
          have hprod : (2 : ℤ) ≤ ((M2 : ℤ) - 2) * ((M2 : ℤ) - (m : ℤ)) := by nlinarith
          have hcub : (0 : ℤ) ≤ ((m : ℤ) - 2) * (3 * (((M2 : ℤ) - 2) * ((M2 : ℤ) - (m : ℤ))) - 1) := mul_nonneg (by omega) (by linarith)
          have hrem : (0 : ℤ) ≤ ((M2 : ℤ) - 2) * ((m : ℤ) % 2) := mul_nonneg (by omega) hmod1.1; have hrem2 : ((m : ℤ) - 2) * ((M2 : ℤ) % 2) ≤ (m : ℤ) - 2 := by nlinarith
          linarith
    have hN : (M2 - 2) * (2 * phiWeight m) ≤ (M2 - 2) * 8 + (2 * phiWeight M2 - 8) * (m - 2) := by exact_mod_cast hZ
    have hL : 2 * ((M2 - 2) * phiWeight m) = (M2 - 2) * (2 * phiWeight m) := by ring
    have hR : 2 * ((M2 - 2) * 4 + (phiWeight M2 - 4) * (m - 2)) = (M2 - 2) * 8 + (2 * phiWeight M2 - 8) * (m - 2) := by
      have hsub : 2 * (phiWeight M2 - 4) = 2 * phiWeight M2 - 8 := by omega
      calc 2 * ((M2 - 2) * 4 + (phiWeight M2 - 4) * (m - 2))
          = (M2 - 2) * 8 + (2 * (phiWeight M2 - 4)) * (m - 2) := by ring
        _ = (M2 - 2) * 8 + (2 * phiWeight M2 - 8) * (m - 2) := by rw [hsub]
    omega

private lemma q5_f2_affine_k2_smallM2_contra (r M : ℕ) (hr1 : 15 ≤ r) (hr2 : r ≤ 18)
    (hM1 : 2 ≤ M) (hM2 : M ≤ r) (hM2le : min M (r - M + 2) ≤ 2)
    (hD : M - 1 + epMin M ≤ 16 * (r + 18 - 33))
    (hphi : 2 * r * (r - 1) ≤ phiWeight M + 4 * (16 * (r + 18 - 33) - (M - 1))) : False := by
  have hM18 : M ≤ 18 := by omega
  interval_cases r <;> interval_cases M <;> simp [phiWeight, epMin] at hM2le hD hphi

private lemma q5_f2_affine_k2_largeM2_contra (r M : ℕ) (hr1 : 15 ≤ r) (hr2 : r ≤ 18)
    (hM1 : 2 ≤ M) (hM2 : M ≤ r) (hM2ge : 3 ≤ min M (r - M + 2))
    (hD : M - 1 + epMin M ≤ 16 * (r + 18 - 33))
    (hphi : (min M (r - M + 2) - 2) * (2 * r * (r - 1)) ≤
      (min M (r - M + 2) - 2) * (phiWeight M + 4 * epMin M) +
      (phiWeight (min M (r - M + 2)) - 4) * (16 * (r + 18 - 33) - (M - 1) - epMin M)) : False := by
  have hM18 : M ≤ 18 := by omega
  interval_cases r <;> interval_cases M <;> simp [phiWeight, epMin] at hM2ge hD hphi

private lemma ip_f2_kge4_arith_contra (K2 M : ℕ) (hK : 256 ≤ K2)
    (h1 : (M + 1) ^ 2 ≤ 12 * K2 + 5) (h2 : 4 * (K2 - 1) * (K2 - 2) ≤ (3 * M + 2) * (3 * K2)) : False := by
  have hZ1 : ((M + 1 : ℤ) ^ 2) ≤ 12 * (K2 : ℤ) + 5 := by exact_mod_cast h1
  have hZ2 : 4 * ((K2 : ℤ) - 1) * ((K2 : ℤ) - 2) ≤ 3 * (3 * (M : ℤ) + 2) * (K2 : ℤ) := by
    have h := Nat.cast_le (α := ℤ).mpr h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ K2),
      Nat.cast_sub (by omega : 2 ≤ K2)] at h
    push_cast at h ⊢; linarith
  have hK2Z : (256 : ℤ) ≤ (K2 : ℤ) := by exact_mod_cast hK
  have hlin : 4 * (K2 : ℤ) - 9 ≤ 9 * ((M : ℤ) + 1) := by nlinarith
  nlinarith

/-- **`[ADVANCE B1.4]` UNCONDITIONAL All-Affine Odd-`b` `𝔽₂` Lower Bound (`≥ 2^{2k} + 3` for ALL `k ≥ 2`):** -/
theorem ip_f2_odd_affine_cover_ge_2pow2k_add_3 {k : ℕ} (hk : 2 ≤ k) :
    ∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) (z α + w) = 0) →
      (∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
        hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      2 ^ (2 * k) + 3 ≤ I.card := by
  classical
  intro ι I z W hin hcov; let b := 2 * k + 1; let K2 := 2 ^ (2 * k); let n := I.card; let V := (Fin b → ZMod 2) × (Fin b → ZMod 2); have hcard : I.card = n := rfl
  change K2 + 3 ≤ n; by_contra hlt; push Not at hlt; let Ib : Finset ι := I.filter fun α => finrank (ZMod 2) (W α) = b; let r := Ib.card; let F0 : Finset V := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) b p = 0
  have hF0_card : F0.card = K2 * (2 * K2 + 1) := by
    have h := hyperbolic_fiber0_card_general (K := ZMod 2) (b := b) (by omega)
    rw [ZMod.card, show b - 1 = 2 * k by omega, show 2 ^ b = 2 * K2 by rw [show b = 2 * k + 1 by rfl, pow_succ'],
      show 2 * K2 + 2 - 1 = 2 * K2 + 1 by omega] at h
    rw [← h]; refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]
  let mb : V → ℕ := fun p => (Ib.filter fun α => p ∈ affineSheetSet (z α) (W α)).card; let Fcov : Finset V := F0.filter fun p => 1 ≤ mb p
  have huncov_le : (F0.filter fun p => mb p = 0).card ≤ (n - r) * K2 := by
    let Inotb := I.filter fun α => ¬ (finrank (ZMod 2) (W α) = b); have hpart : r + Inotb.card = n := by rw [← hcard]; exact card_filter_add_not I _
    have hsub : F0.filter (fun p => mb p = 0) ⊆
        Inotb.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α) := fun p hp => by
      have hp' := Finset.mem_filter.mp hp; obtain ⟨α, hαI, hpα⟩ := hcov p (Finset.mem_filter.mp hp'.1).2
      have hnotb : finrank (ZMod 2) (W α) ≠ b := fun hdb => by have : 1 ≤ mb p := Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hαI, hdb⟩, hpα⟩⟩; omega
      exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hαI, hnotb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpα⟩⟩
    calc (F0.filter fun p => mb p = 0).card
        ≤ (Inotb.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ Inotb, (Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ Inotb, K2 := Finset.sum_le_sum fun α hα => by
          rw [card_affineSheet, ZMod.card]
          have hα' := Finset.mem_filter.mp hα
          have hle := (hyperbolic_const_sheet_totally_isotropic (z α) (W α) 0 (hin α hα'.1)).2
          have hne : finrank (ZMod 2) (W α) ≠ 2 * k + 1 := hα'.2
          exact Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n - r) * K2 := by simp; omega
  have hsum_mb : ∑ p ∈ F0, mb p = r * (2 * K2) := by
    rw [sum_mult_eq]
    have heach : ∀ α ∈ Ib, (F0.filter fun p => p ∈ affineSheetSet (z α) (W α)).card = 2 * K2 := fun α hα => by
      have hα' := Finset.mem_filter.mp hα
      have heq : F0.filter (fun p => p ∈ affineSheetSet (z α) (W α)) =
          Finset.univ.filter (fun p => p ∈ affineSheetSet (z α) (W α)) := by
        ext p; simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun hp => ⟨by have := hin α hα'.1 (p - z α) hp; rwa [add_sub_cancel] at this, hp⟩⟩
      rw [heq, card_affineSheet, ZMod.card, hα'.2, show b = 2 * k + 1 by rfl, pow_succ']
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hFcov_part : Fcov.card + (F0.filter fun p => mb p = 0).card = F0.card := by
    have h1 : Fcov = F0.filter fun p => ¬ (mb p = 0) := by ext p; simp only [Fcov, Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
    rw [h1, add_comm]; exact card_filter_add_not F0 _
  have hK2_ge16 : 16 ≤ K2 := (by norm_num : 16 = 2 ^ (2 * 2)) ▸ Nat.pow_le_pow_right (by omega) (by omega); have hr_le_n : r ≤ n := by rw [← hcard]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsum_Fcov : ∑ p ∈ Fcov, mb p = r * (2 * K2) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not F0 (fun p => 1 ≤ mb p) mb).symm; have hzero : ∑ p ∈ F0.filter (fun p => ¬ (1 ≤ mb p)), mb p = 0 := Finset.sum_eq_zero fun p hp => by have := (Finset.mem_filter.mp hp).2; omega
    change ∑ p ∈ F0, mb p = ∑ p ∈ Fcov, mb p + _ at hsplit; omega
  have h21_le : 2 * K2 + 1 ≤ r + n := by
    have h1 : Fcov.card ≤ r * (2 * K2) := by rw [← hsum_Fcov, show Fcov.card = ∑ _p ∈ Fcov, 1 by simp]; exact Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
    have h2 : K2 * (2 * K2 + 1) ≤ r * (2 * K2) + (n - r) * K2 := by omega
    have h3 : (2 * K2 + 1) * K2 ≤ (r + n) * K2 := by
      have h2Z : ((K2 * (2 * K2 + 1) : ℕ) : ℤ) ≤ ((r * (2 * K2) + (n - r) * K2 : ℕ) : ℤ) := by exact_mod_cast h2
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr_le_n] at h2Z; have hZ : (((2 * K2 + 1) * K2 : ℕ) : ℤ) ≤ (((r + n) * K2 : ℕ) : ℤ) := by push_cast at h2Z ⊢; nlinarith
      exact_mod_cast hZ
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  have hr_ge : K2 - 1 ≤ r := by omega
  let D := ∑ p ∈ Fcov, (mb p - 1)
  have hD_le : D ≤ K2 * (r + n - (2 * K2 + 1)) := by
    have hadd : D + Fcov.card = r * (2 * K2) := by rw [← hsum_Fcov, show Fcov.card = ∑ _p ∈ Fcov, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => Nat.sub_add_cancel (Finset.mem_filter.mp hp).2
    have hZ : ((D : ℕ) : ℤ) ≤ ((K2 * (r + n - (2 * K2 + 1)) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub h21_le]; have h1Z : (D : ℤ) + (Fcov.card : ℤ) = (r : ℤ) * (2 * (K2 : ℤ)) := by exact_mod_cast hadd
      have h2Z : (Fcov.card : ℤ) + ((F0.filter fun p => mb p = 0).card : ℤ) = (K2 : ℤ) * (2 * (K2 : ℤ) + 1) := by
        exact_mod_cast (hF0_card ▸ hFcov_part)
      have h3Z : ((F0.filter fun p => mb p = 0).card : ℤ) ≤ ((n : ℤ) - (r : ℤ)) * (K2 : ℤ) := by have := Nat.cast_le (α := ℤ).mpr huncov_le; rwa [Nat.cast_mul, Nat.cast_sub hr_le_n] at this
      push_cast; nlinarith
    exact_mod_cast hZ
  -- Global `φ(m_b(p))` double counting: `2 * r * (r - 1) ≤ ∑_{p ∈ Fcov} phiWeight (mb p)`!
  have hphi_lb : 2 * r * (r - 1) ≤ ∑ p ∈ Fcov, phiWeight (mb p) := by
    let wt : ι → ι → ℕ := fun α β => if finrank (ZMod 2) ↥(W α ⊓ W β) % 2 = 1 then 1 else 2
    have hpair_ge2 : ∀ α ∈ Ib, ∀ β ∈ Ib.erase α,
        2 ≤ wt α β * (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card := fun α hα β hβ => by
      have hα' := Finset.mem_filter.mp hα; have hβ' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hβ)
      obtain ⟨p₀, hp₀α, hp₀β⟩ := hyperbolic_dim_b_sheets_nonempty_inter_general (z α) (z β) (W α) (W β)
        hα'.2 hβ'.2 (hin α hα'.1) (hin β hβ'.1)
      have hinter_card : (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card =
          2 ^ finrank (ZMod 2) ↥(W α ⊓ W β) := by
        have hbij : (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)) =
            Finset.univ.image (fun w : ↥(W α ⊓ W β) => p₀ + w.1) := by
          ext p; simp only [Fcov, F0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; constructor
          · rintro ⟨_, hpα, hpβ⟩
            refine ⟨⟨p - p₀, ?_, ?_⟩, add_sub_cancel p₀ p⟩
            · rw [show p - p₀ = (p - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem hpα hp₀α
            · rw [show p - p₀ = (p - z β) - (p₀ - z β) by abel]; exact (W β).sub_mem hpβ hp₀β
          · rintro ⟨w, rfl⟩
            have hpα : p₀ + w.1 ∈ affineSheetSet (z α) (W α) := by change (p₀ + w.1) - z α ∈ W α; rw [show (p₀ + w.1) - z α = (p₀ - z α) + w.1 by abel]; exact (W α).add_mem hp₀α w.2.1
            have hpβ : p₀ + w.1 ∈ affineSheetSet (z β) (W β) := by change (p₀ + w.1) - z β ∈ W β; rw [show (p₀ + w.1) - z β = (p₀ - z β) + w.1 by abel]; exact (W β).add_mem hp₀β w.2.2
            have hQ0 : hyperbolicQ (ZMod 2) b (p₀ + w.1) = 0 := by have h := hin α hα'.1 _ hpα; rwa [add_sub_cancel] at h
            exact ⟨⟨hQ0, Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hpα⟩⟩⟩, hpα, hpβ⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a c h => Subtype.ext (add_left_cancel h)),
          Finset.card_univ, Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(W α ⊓ W β)), ZMod.card]
      rw [hinter_card]; dsimp only [wt]; split_ifs with hodd
      · have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ finrank (ZMod 2) ↥(W α ⊓ W β)); omega
      · have := Nat.one_le_pow (finrank (ZMod 2) ↥(W α ⊓ W β)) 2 (by omega); omega
    have hpt_le : ∀ p ∈ Fcov,
        (∑ α ∈ Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
         ∑ β ∈ (Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β) ≤ phiWeight (mb p) := fun p hp => by
      let Ip := Ib.filter fun α => p ∈ affineSheetSet (z α) (W α); obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hp).2
      have hQ_p : ∀ α ∈ Ip, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (p + w) = 0 := fun α hα w hw => by
        have hα' := Finset.mem_filter.mp hα; have h1 : (p + w) - z α ∈ W α := by rw [show (p + w) - z α = (p - z α) + w by abel]; exact (W α).add_mem hα'.2 hw
        have h2 := hin α (Finset.mem_filter.mp hα'.1).1 _ h1; rwa [add_sub_cancel] at h2
      obtain ⟨fam, hfam⟩ := exists_shift_parity_f2 p (W α₀) (Finset.mem_filter.mp (Finset.mem_filter.mp hα₀).1).2 (hQ_p α₀ hα₀)
      let Gp := Ip.filter fun α => fam (W α) = 0; let Lp := Ip.filter fun α => ¬ (fam (W α) = 0); have hGLp : Gp.card + Lp.card = mb p := card_filter_add_not Ip _
      have hwt_fam : ∀ α ∈ Ip, ∀ β ∈ Ip.erase α, wt α β = if fam (W α) = fam (W β) then 1 else 2 := fun α hα β hβ => by
        have hβp := Finset.mem_of_mem_erase hβ
        have ⟨hpar, hl1, hl2⟩ := hfam (W α) (W β)
          (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hβp).1).2
          (hQ_p α hα) (hQ_p β hβp)
        dsimp only [wt, b] at hpar ⊢
        by_cases hfe : fam (W α) = fam (W β)
        · have h1 : finrank (ZMod 2) ↥(W α ⊓ W β) % 2 = 1 := by omega
          simp only [hfe, h1, ↓reduceIte]
        · have h0 : finrank (ZMod 2) ↥(W α ⊓ W β) % 2 ≠ 1 := by omega
          simp only [hfe, h0, ↓reduceIte]
      have hdisj : Disjoint Gp Lp := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1; have hun : Gp ∪ Lp = Ip := by ext α; simp only [Gp, Lp, Finset.mem_union, Finset.mem_filter]; tauto
      have hhalf : ∀ (A B : Finset ι), Disjoint A B → A ∪ B = Ip →
          (∀ α ∈ A, ∀ β ∈ A, fam (W α) = fam (W β)) → (∀ α ∈ A, ∀ β ∈ B, fam (W α) ≠ fam (W β)) →
          ∑ α ∈ A, ∑ β ∈ Ip.erase α, wt α β = A.card * (A.card - 1) + 2 * A.card * B.card := fun A B hAB hABu hAA hABne => by
        have ha : ∀ α ∈ A, ∑ β ∈ Ip.erase α, wt α β = (A.card - 1) + 2 * B.card := fun α hα => by
          have hαIp : α ∈ Ip := hABu ▸ Finset.mem_union_left B hα
          have h_er : Ip.erase α = A.erase α ∪ B := by
            rw [← hABu]; ext β; simp only [Finset.mem_erase, Finset.mem_union]
            exact ⟨fun ⟨hne, h⟩ => h.elim (fun h1 => Or.inl ⟨hne, h1⟩) Or.inr,
              fun h => h.elim (fun ⟨hne, h1⟩ => ⟨hne, Or.inl h1⟩)
                (fun h2 => ⟨fun hEq => Finset.disjoint_left.mp hAB hα (hEq ▸ h2), Or.inr h2⟩)⟩
          rw [h_er, Finset.sum_union (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hAB)]
          have h1 : ∑ β ∈ A.erase α, wt α β = A.card - 1 := by
            have hconst : ∀ β ∈ A.erase α, wt α β = 1 := fun β hβ => by
              rw [hwt_fam α hαIp β (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hβ, hABu ▸ Finset.mem_union_left B (Finset.mem_of_mem_erase hβ)⟩)]; simp [hAA α hα β (Finset.mem_of_mem_erase hβ)]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hα]
          have h2 : ∑ β ∈ B, wt α β = 2 * B.card := by
            have hconst : ∀ β ∈ B, wt α β = 2 := fun β hβ => by rw [hwt_fam α hαIp β (Finset.mem_erase.mpr ⟨fun hEq => Finset.disjoint_left.mp hAB hα (hEq ▸ hβ), hABu ▸ Finset.mem_union_right A hβ⟩)]; simp [hABne α hα β hβ]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
          rw [h1, h2]
        rw [Finset.sum_congr rfl ha, Finset.sum_const, smul_eq_mul]; ring
      have hfam_lt2 : ∀ α ∈ Ip, fam (W α) < 2 := fun α hα =>
        (hfam (W α) (W α) (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2 (hQ_p α hα) (hQ_p α hα)).2.1
      have hsum_val : ∑ α ∈ Ip, ∑ β ∈ Ip.erase α, wt α β =
          Gp.card * (Gp.card - 1) + Lp.card * (Lp.card - 1) + 4 * Gp.card * Lp.card := by
        rw [← hun, Finset.sum_union hdisj, hun]
        have h1 := hhalf Gp Lp hdisj hun
          (fun α hα β hβ => (Finset.mem_filter.mp hα).2.trans (Finset.mem_filter.mp hβ).2.symm)
          (fun α hα β hβ => by have := (Finset.mem_filter.mp hα).2; have := (Finset.mem_filter.mp hβ).2; omega)
        have h2 := hhalf Lp Gp hdisj.symm (by rw [Finset.union_comm, hun])
          (fun α hα β hβ => by
            have := (Finset.mem_filter.mp hα).2; have := (Finset.mem_filter.mp hβ).2
            have := hfam_lt2 α (Finset.mem_filter.mp hα).1; have := hfam_lt2 β (Finset.mem_filter.mp hβ).1; omega)
          (fun α hα β hβ => by have := (Finset.mem_filter.mp hα).2; have := (Finset.mem_filter.mp hβ).2; omega)
        rw [h1, h2]; ring
      rw [hsum_val, ← hGLp]; exact phiWeight_ge_same_opp Gp.card Lp.card
    have hdc : ∑ p ∈ Fcov,
        (∑ α ∈ Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
         ∑ β ∈ (Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β) =
        ∑ α ∈ Ib, ∑ β ∈ Ib.erase α,
          wt α β * (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card := by
      have hrew : ∀ p ∈ Fcov,
          (∑ α ∈ Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α)),
           ∑ β ∈ (Ib.filter (fun α => p ∈ affineSheetSet (z α) (W α))).erase α, wt α β) =
          ∑ α ∈ Ib, ∑ β ∈ Ib.erase α,
            if p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β) then wt α β else 0 := fun p _ => by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hα : p ∈ affineSheetSet (z α) (W α)
        · simp only [hα, ↓reduceIte, true_and]; rw [← Finset.sum_filter]; congr 1; ext β; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
        · simp [hα]
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    calc 2 * r * (r - 1) = ∑ α ∈ Ib, ∑ _β ∈ Ib.erase α, 2 := by
          rw [Finset.sum_congr rfl fun α hα => by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hα]]
          simp [r]; ring
      _ ≤ ∑ α ∈ Ib, ∑ β ∈ Ib.erase α,
            wt α β * (Fcov.filter fun p => p ∈ affineSheetSet (z α) (W α) ∧ p ∈ affineSheetSet (z β) (W β)).card :=
          Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ => hpair_ge2 α hα β hβ
      _ = ∑ p ∈ Fcov, _ := hdc.symm
      _ ≤ ∑ p ∈ Fcov, phiWeight (mb p) := Finset.sum_le_sum hpt_le
  -- Pick max-multiplicity point `p₀ ∈ Fcov` (`M := mb p₀ ≥ 2`) and construct `epMin M` distinct extra points!
  have hFcov_ne : Fcov.Nonempty := by
    have hpos : 0 < ∑ p ∈ Fcov, mb p := by rw [hsum_Fcov]; exact Nat.mul_pos (by omega) (by omega)
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h] at hpos; simp at hpos
  obtain ⟨p₀, hp₀F, hp₀max⟩ := Finset.exists_max_image Fcov mb hFcov_ne; let M := mb p₀; have hM_le_r : M ≤ r := Finset.card_le_card (Finset.filter_subset _ _)
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt2; push Not at hlt2; have hall1 : ∀ p ∈ Fcov, phiWeight (mb p) = 0 := fun p hp => by have := (Finset.mem_filter.mp hp).2; have := hp₀max p hp; rw [show mb p = 1 by omega]; decide
    rw [Finset.sum_eq_zero hall1] at hphi_lb; have : 2 * 2 * 1 ≤ 2 * r * (r - 1) := Nat.mul_le_mul (by omega) (by omega); omega
  have hc_le2 : ∀ v : V, v ≠ 0 → (Ib.filter fun α => v ∈ W α).card ≤ 2 := fun v hv0 => by
    have h := hyperbolic_f2_dir_mult_le (b := b) (by omega) I z W hin hcov v hv0; have hfilt : (Ib.filter fun α => v ∈ W α) = I.filter fun α => finrank (ZMod 2) (W α) = b ∧ v ∈ W α := by ext α; simp only [Ib, Finset.mem_filter]; tauto
    rw [show b - 1 = 2 * k by omega, ← hfilt, hcard] at h; omega
  have hmb_q_le : ∀ q ∈ Fcov, q ≠ p₀ → mb q ≤ r - M + 2 := fun q _ hqne => by
    let Ip0 := Ib.filter fun α => p₀ ∈ affineSheetSet (z α) (W α); let Iq := Ib.filter fun α => q ∈ affineSheetSet (z α) (W α)
    have hinter : (Iq ∩ Ip0).card ≤ 2 := by
      have hsub : Iq ∩ Ip0 ⊆ Ib.filter fun α => q - p₀ ∈ W α := fun α hα => by
        rcases Finset.mem_inter.mp hα with ⟨h1, h2⟩; refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, ?_⟩
        rw [show q - p₀ = (q - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      exact (Finset.card_le_card hsub).trans (hc_le2 (q - p₀) (sub_ne_zero.mpr hqne))
    have hunion : (Iq ∪ Ip0).card ≤ r := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hcard_u := Finset.card_union_add_card_inter Iq Ip0; have hIp0 : Ip0.card = M := rfl; change Iq.card ≤ r - M + 2; omega
  have hex_Sep : ∃ Sep : Finset V, Sep ⊆ Fcov.erase p₀ ∧ epMin M ≤ Sep.card ∧ ∀ q ∈ Sep, 2 ≤ mb q := by
    let Ip0 := Ib.filter fun α => p₀ ∈ affineSheetSet (z α) (W α); have hIp0_eq : Ip0.card = M := rfl; obtain ⟨α₀, hα₀⟩ := Finset.card_pos.mp (show 0 < Ip0.card by omega)
    have hQ_p0 : ∀ α ∈ Ip0, ∀ w ∈ W α, hyperbolicQ (ZMod 2) b (p₀ + w) = 0 := fun α hα w hw => by
      have hα' := Finset.mem_filter.mp hα; have h1 : (p₀ + w) - z α ∈ W α := by rw [show (p₀ + w) - z α = (p₀ - z α) + w by abel]; exact (W α).add_mem hα'.2 hw
      have h2 := hin α (Finset.mem_filter.mp hα'.1).1 _ h1; rwa [add_sub_cancel] at h2
    obtain ⟨fam, hfam⟩ := exists_shift_parity_f2 p₀ (W α₀)
      (Finset.mem_filter.mp (Finset.mem_filter.mp hα₀).1).2 (hQ_p0 α₀ hα₀)
    let G0 := Ip0.filter fun α => fam (W α) = 0; let L0 := Ip0.filter fun α => ¬ (fam (W α) = 0); have hGL0 : G0.card + L0.card = M := card_filter_add_not Ip0 _
    let P_unord : Finset (Finset ι) :=
      ((G0 ×ˢ G0).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι)) ∪
      ((L0 ×ˢ L0).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι))
    have hP_card : epMin M ≤ P_unord.card := by
      have hpair_img : ∀ S : Finset ι,
          (((S ×ˢ S).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι))).card =
          S.card * (S.card - 1) / 2 := fun S => by
        have h := card_sym_pair_even S (fun _ _ => True) (fun _ _ _ => trivial)
        have hsum : ∑ a ∈ S, ((S.erase a).filter fun _ => True).card = S.card * (S.card - 1) := by
          rw [Finset.sum_congr rfl fun a ha => by rw [Finset.filter_true, Finset.card_erase_of_mem ha],
            Finset.sum_const, smul_eq_mul]
        omega
      have hdisj : Disjoint (((G0 ×ˢ G0).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι)))
          (((L0 ×ˢ L0).filter fun x => x.1 ≠ x.2 ∧ True).image (fun x => ({x.1, x.2} : Finset ι))) := by
        rw [Finset.disjoint_left]; intro s h1 h2; rcases Finset.mem_image.mp h1 with ⟨⟨a, c⟩, hac, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨⟨u, v⟩, huv, hEq⟩
        have haG := (Finset.mem_product.mp (Finset.mem_filter.mp hac).1).1; have ha_in : a ∈ ({u, v} : Finset ι) := hEq ▸ Finset.mem_insert_self a {c}; rcases Finset.mem_insert.mp ha_in with rfl | ha'
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).1).2 (Finset.mem_filter.mp haG).2
        · rw [Finset.mem_singleton.mp ha'] at haG; exact (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2).2 (Finset.mem_filter.mp haG).2
      rw [Finset.card_union_of_disjoint hdisj, hpair_img G0, hpair_img L0, ← hGL0]; exact epMin_le_same_pairs G0.card L0.card
    have hcard2_sub : ∀ s ∈ P_unord, s.card = 2 ∧ s ⊆ Ip0 := fun s hs => by
      rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨α, β⟩, h, rfl⟩; have h' := Finset.mem_filter.mp h
        exact ⟨Finset.card_pair h'.2.1, fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ'
          · exact (Finset.mem_filter.mp (Finset.mem_product.mp h'.1).1).1
          · rw [Finset.mem_singleton.mp hγ']; exact (Finset.mem_filter.mp (Finset.mem_product.mp h'.1).2).1⟩
      · rcases Finset.mem_image.mp h2 with ⟨⟨α, β⟩, h, rfl⟩; have h' := Finset.mem_filter.mp h
        exact ⟨Finset.card_pair h'.2.1, fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ'
          · exact (Finset.mem_filter.mp (Finset.mem_product.mp h'.1).1).1
          · rw [Finset.mem_singleton.mp hγ']; exact (Finset.mem_filter.mp (Finset.mem_product.mp h'.1).2).1⟩
    have hpick_q : ∀ s : Finset ι, ∃ q : V, s ∈ P_unord → q ∈ Fcov.erase p₀ ∧ ∀ α ∈ s, q ∈ affineSheetSet (z α) (W α) := fun s => by
      by_cases hs : s ∈ P_unord
      · have hex_pair : ∃ α ∈ Ip0, ∃ β ∈ Ip0, fam (W α) = fam (W β) ∧ s = {α, β} := by
          rcases Finset.mem_union.mp hs with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨⟨α, β⟩, h, rfl⟩; have h' := Finset.mem_product.mp (Finset.mem_filter.mp h).1
            exact ⟨α, (Finset.mem_filter.mp h'.1).1, β, (Finset.mem_filter.mp h'.2).1,
              (Finset.mem_filter.mp h'.1).2.trans (Finset.mem_filter.mp h'.2).2.symm, rfl⟩
          · rcases Finset.mem_image.mp h2 with ⟨⟨α, β⟩, h, rfl⟩; have h' := Finset.mem_product.mp (Finset.mem_filter.mp h).1; have hα := Finset.mem_filter.mp h'.1; have hβ := Finset.mem_filter.mp h'.2; dsimp only at hα hβ
            have ⟨_, hl1, hl2⟩ := hfam (W α) (W β) (Finset.mem_filter.mp (Finset.mem_filter.mp hα.1).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hβ.1).1).2 (hQ_p0 α hα.1) (hQ_p0 β hβ.1)
            exact ⟨α, hα.1, β, hβ.1, by omega, rfl⟩
        obtain ⟨α, hα, β, hβ, hfeq, rfl⟩ := hex_pair
        have ⟨hpar, _, _⟩ := hfam (W α) (W β) (Finset.mem_filter.mp (Finset.mem_filter.mp hα).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hβ).1).2 (hQ_p0 α hα) (hQ_p0 β hβ)
        dsimp only [b] at hpar; have hpos : 0 < finrank (ZMod 2) ↥(W α ⊓ W β) := by omega
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W α ⊓ W β)
          (fun hbot => by rw [hbot, finrank_bot] at hpos; omega)
        let q : V := p₀ + v; have hqne : q ≠ p₀ := fun h => hv0 (by simpa [q] using h)
        have hqα : q ∈ affineSheetSet (z α) (W α) := by change (p₀ + v) - z α ∈ W α; rw [show (p₀ + v) - z α = (p₀ - z α) + v by abel]; exact (W α).add_mem (Finset.mem_filter.mp hα).2 hv.1
        have hqβ : q ∈ affineSheetSet (z β) (W β) := by change (p₀ + v) - z β ∈ W β; rw [show (p₀ + v) - z β = (p₀ - z β) + v by abel]; exact (W β).add_mem (Finset.mem_filter.mp hβ).2 hv.2
        have hqFcov : q ∈ Fcov := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ_p0 α hα v hv.1⟩,
          Finset.card_pos.mpr ⟨α, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hα).1, hqα⟩⟩⟩
        exact ⟨q, fun _ => ⟨Finset.mem_erase.mpr ⟨hqne, hqFcov⟩, fun γ hγ => by
          rcases Finset.mem_insert.mp hγ with rfl | hγ'; · exact hqα
          · rw [Finset.mem_singleton.mp hγ']; exact hqβ⟩⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose qOf hqOf using hpick_q
    have hinj : Set.InjOn qOf (P_unord : Set (Finset ι)) := fun s₁ hs₁ s₂ hs₂ hEq => by
      have hq1 := hqOf s₁ hs₁; have hq2 := hqOf s₂ hs₂
      have hsub : s₁ ∪ s₂ ⊆ Ib.filter fun α => qOf s₁ - p₀ ∈ W α := fun α hα => by
        rcases Finset.mem_union.mp hα with h1 | h2
        · have hαp0 := (hcard2_sub s₁ hs₁).2 h1; refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hαp0).1, ?_⟩
          rw [show qOf s₁ - p₀ = (qOf s₁ - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem (hq1.2 α h1) (Finset.mem_filter.mp hαp0).2
        · have hαp0 := (hcard2_sub s₂ hs₂).2 h2; refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hαp0).1, ?_⟩
          rw [hEq, show qOf s₂ - p₀ = (qOf s₂ - z α) - (p₀ - z α) by abel]; exact (W α).sub_mem (hq2.2 α h2) (Finset.mem_filter.mp hαp0).2
      have hun_le2 := (Finset.card_le_card hsub).trans (hc_le2 _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq1.1)))
      exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [(hcard2_sub s₁ hs₁).1]; exact hun_le2)).trans
        (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [(hcard2_sub s₂ hs₂).1]; exact hun_le2)).symm
    refine ⟨P_unord.image qOf, fun q hq => by rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩; exact (hqOf s hs).1,
      by rw [Finset.card_image_of_injOn hinj]; exact hP_card, fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
        have hsub : s ⊆ Ib.filter fun α => qOf s ∈ affineSheetSet (z α) (W α) := fun α hα =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ((hcard2_sub s hs).2 hα)).1, (hqOf s hs).2 α hα⟩
        calc 2 = s.card := (hcard2_sub s hs).1.symm
          _ ≤ mb (qOf s) := Finset.card_le_card hsub⟩
  obtain ⟨Sep, hSep_sub, hSep_card, hSep_ge2⟩ := hex_Sep
  have hD_ge_ep : (M - 1) + epMin M ≤ D := by
    have hsplit : D = (M - 1) + ∑ p ∈ Fcov.erase p₀, (mb p - 1) := (Finset.add_sum_erase Fcov (fun p => mb p - 1) hp₀F).symm
    have hsep_le : epMin M ≤ ∑ p ∈ Fcov.erase p₀, (mb p - 1) :=
      hSep_card.trans (by
        calc Sep.card = ∑ _p ∈ Sep, 1 := by simp
          _ ≤ ∑ p ∈ Sep, (mb p - 1) := Finset.sum_le_sum fun p hp => by have := hSep_ge2 p hp; omega
          _ ≤ _ := Finset.sum_le_sum_of_subset hSep_sub)
    omega
  by_cases hk2 : k = 2
  · have hK2_16 : K2 = 16 := by simp [K2, hk2]
    have hD_le16 : D ≤ 16 * (r + 18 - 33) := hD_le.trans (by rw [hK2_16]; exact Nat.mul_le_mul_left 16 (by omega)); let M2 := min M (r - M + 2); let R := D - (M - 1)
    have hsum_er_ex : ∑ p ∈ Fcov.erase p₀, (mb p - 1) = R := by have hsplit := (Finset.add_sum_erase Fcov (fun p => mb p - 1) hp₀F).symm; change D = M - 1 + _ at hsplit; omega
    have hM2_ge : ∀ p ∈ Fcov.erase p₀, mb p ≤ M2 := fun p hp =>
      le_min (hp₀max p (Finset.mem_of_mem_erase hp)) (hmb_q_le p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp))
    have hsplit_phi := (Finset.add_sum_erase Fcov (fun p => phiWeight (mb p)) hp₀F).symm; rw [hsplit_phi] at hphi_lb
    by_cases hM2_le2 : M2 ≤ 2
    · have hub_er : ∑ p ∈ Fcov.erase p₀, phiWeight (mb p) ≤ 4 * R := by
        rw [← hsum_er_ex, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
        have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2; have := hM2_ge p hp; have hle2 : mb p ≤ 2 := by omega
        interval_cases hmp : mb p <;> decide
      have hcontra : 2 * r * (r - 1) ≤ phiWeight M + 4 * (16 * (r + 18 - 33) - (M - 1)) := by change 2 * r * (r - 1) ≤ phiWeight M + _ at hphi_lb; dsimp only [R] at hub_er; omega
      exact q5_f2_affine_k2_smallM2_contra r M (by omega) (by omega) hM_ge2 hM_le_r hM2_le2 (by omega) hcontra
    · have hM2_ge3 : 3 ≤ M2 := by omega
      have hslope4 : (M2 - 2) * 4 ≤ phiWeight M2 - 4 := by
        have : M2 ≤ 18 := by omega
        interval_cases hM2 : M2 <;> decide
      have hub_er : (M2 - 2) * ∑ p ∈ Fcov.erase p₀, phiWeight (mb p) ≤
          (M2 - 2) * (4 * epMin M) + (phiWeight M2 - 4) * (R - epMin M) := by
        have hpart_phi := (Finset.sum_sdiff hSep_sub (f := fun p => phiWeight (mb p))).symm; have hpart_ex := (Finset.sum_sdiff hSep_sub (f := fun p => mb p - 1)).symm
        have hS_bd : (M2 - 2) * ∑ p ∈ Sep, phiWeight (mb p) ≤
            (M2 - 2) * (4 * Sep.card) + (phiWeight M2 - 4) * ∑ p ∈ Sep, (mb p - 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          calc ∑ p ∈ Sep, (M2 - 2) * phiWeight (mb p)
              ≤ ∑ p ∈ Sep, ((M2 - 2) * 4 + (phiWeight M2 - 4) * (mb p - 2)) := Finset.sum_le_sum fun p hp => by
                  have hge2 := hSep_ge2 p hp
                  simpa [hge2] using phiWeight_convex_slope (mb p) M2 (by omega) (hM2_ge p (hSep_sub hp)) hM2_ge3
            _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; ring
        have hR_bd : (M2 - 2) * ∑ p ∈ (Fcov.erase p₀) \ Sep, phiWeight (mb p) ≤
            (phiWeight M2 - 4) * ∑ p ∈ (Fcov.erase p₀) \ Sep, (mb p - 1) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
          have hp_er := (Finset.mem_sdiff.mp hp).1
          have hc := phiWeight_convex_slope (mb p) M2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp_er)).2
            (hM2_ge p hp_er) hM2_ge3
          by_cases hm2 : 2 ≤ mb p
          · simp only [hm2, ↓reduceIte] at hc; have h1 : (phiWeight M2 - 4) * (mb p - 1) = (phiWeight M2 - 4) + (phiWeight M2 - 4) * (mb p - 2) := by rw [show mb p - 1 = 1 + (mb p - 2) by omega, mul_add, mul_one]
            omega
          · simpa [hm2] using hc
        have hsum_sub2 : ∑ p ∈ Sep, (mb p - 2) + Sep.card = ∑ p ∈ Sep, (mb p - 1) := by rw [show Sep.card = ∑ _p ∈ Sep, 1 by simp, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => by have := hSep_ge2 p hp; omega
        have hcomb : (M2 - 2) * ∑ p ∈ Fcov.erase p₀, phiWeight (mb p) ≤
            (M2 - 2) * (4 * Sep.card) + (phiWeight M2 - 4) * (R - Sep.card) := by
          rw [hpart_phi, mul_add, add_comm ((M2 - 2) * ∑ x ∈ Fcov.erase p₀ \ Sep, phiWeight (mb x))]; have hrem : ∑ p ∈ Sep, (mb p - 2) + ∑ p ∈ (Fcov.erase p₀) \ Sep, (mb p - 1) = R - Sep.card := by omega
          have h1 := Nat.add_le_add hS_bd hR_bd; rw [add_assoc, ← mul_add (phiWeight M2 - 4), hrem] at h1; exact h1
        have hmono : (M2 - 2) * (4 * Sep.card) + (phiWeight M2 - 4) * (R - Sep.card) ≤
            (M2 - 2) * (4 * epMin M) + (phiWeight M2 - 4) * (R - epMin M) := by
          have hSep_le_R : Sep.card ≤ R := by omega
          have h1 : (M2 - 2) * (4 * (Sep.card - epMin M)) ≤ (phiWeight M2 - 4) * (Sep.card - epMin M) := by have := Nat.mul_le_mul_right (Sep.card - epMin M) hslope4; linarith
          have h2 : (M2 - 2) * (4 * Sep.card) = (M2 - 2) * (4 * epMin M) + (M2 - 2) * (4 * (Sep.card - epMin M)) := by
            have hs : Sep.card = epMin M + (Sep.card - epMin M) := by omega
            calc (M2 - 2) * (4 * Sep.card) = (M2 - 2) * (4 * (epMin M + (Sep.card - epMin M))) := by rw [← hs]
              _ = (M2 - 2) * (4 * epMin M) + (M2 - 2) * (4 * (Sep.card - epMin M)) := by ring
          have h3 : (phiWeight M2 - 4) * (R - epMin M) =
              (phiWeight M2 - 4) * (R - Sep.card) + (phiWeight M2 - 4) * (Sep.card - epMin M) := by
            rw [show R - epMin M = (R - Sep.card) + (Sep.card - epMin M) by omega, mul_add]
          omega
        exact hcomb.trans hmono
      have hcontra' : (M2 - 2) * (2 * r * (r - 1)) ≤
          (M2 - 2) * (phiWeight M + 4 * epMin M) + (phiWeight M2 - 4) * (16 * (r + 18 - 33) - (M - 1) - epMin M) := by
        have hmul := Nat.mul_le_mul_left (M2 - 2) hphi_lb; rw [mul_add] at hmul; have h1 := hmul.trans (Nat.add_le_add_left hub_er _)
        have h2 : (phiWeight M2 - 4) * (R - epMin M) ≤
            (phiWeight M2 - 4) * (16 * (r + 18 - 33) - (M - 1) - epMin M) := Nat.mul_le_mul_left _ (by omega)
        linarith
      exact q5_f2_affine_k2_largeM2_contra r M (by omega) (by omega) hM_ge2 hM_le_r hM2_ge3 (by omega) hcontra'
  · have hD_le3 : D ≤ 3 * K2 := hD_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right K2 (by omega)); have hM_sq : (M + 1) ^ 2 ≤ 12 * K2 + 5 := by have := epMin_sq_bound M hM_ge2; omega
    have hub_sum : 2 * ∑ p ∈ Fcov, phiWeight (mb p) ≤ (3 * M + 2) * D := by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun p hp => phiWeight_two_mul_le (mb p) M (Finset.mem_filter.mp hp).2 (hp₀max p hp) hM_ge2
    have hcontra : 4 * (K2 - 1) * (K2 - 2) ≤ (3 * M + 2) * (3 * K2) := by
      have h1 : (K2 - 1) * (K2 - 2) ≤ r * (r - 1) := Nat.mul_le_mul hr_ge (by omega); have h2 : (3 * M + 2) * D ≤ (3 * M + 2) * (3 * K2) := Nat.mul_le_mul_left _ hD_le3
      have h3 : 4 * (K2 - 1) * (K2 - 2) ≤ 2 * (2 * r * (r - 1)) := by
        calc 4 * (K2 - 1) * (K2 - 2) = 2 * (2 * ((K2 - 1) * (K2 - 2))) := by ring
          _ ≤ 2 * (2 * (r * (r - 1))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 h1)
          _ = 2 * (2 * r * (r - 1)) := by ring
      omega
    by_cases hk3 : k = 3
    · have hK2_64 : K2 = 64 := by simp [K2, hk3]
      rw [hK2_64] at hM_sq hcontra; have hM_le26 : M ≤ 26 := by by_contra hgt; have h1 : 28 * 28 ≤ (M + 1) * (M + 1) := Nat.mul_le_mul (by omega) (by omega); rw [sq] at hM_sq; omega
      omega
    · have hK2_256 : 256 ≤ K2 := (by norm_num : 256 = 2 ^ (2 * 4)) ▸ Nat.pow_le_pow_right (by omega) (by omega); exact ip_f2_kge4_arith_contra K2 M hK2_256 hM_sq hcontra

/-- **`[ADVANCE B1.5]` Upgraded `Q_5⁻¹(0)` All-Affine Bracket (`[19, 20]`, Beating Track 20's `18`):** -/
theorem ip_f2_b5_affine_cover_bracket_19_20 :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0) →
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
        hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      19 ≤ I.card) ∧
    (∃ (W : Fin 20 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, finrank (ZMod 2) (W i) = 5) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 5 w = 0) ∧
      (∀ z : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 z = 0 → ∃ i, z ∈ W i)) :=
  ⟨fun I z W hin hcov => by
    have h := ip_f2_odd_affine_cover_ge_2pow2k_add_3 (k := 2) (by omega) I z W hin hcov
    norm_num at h; exact h,
   ip_f2_b5_cover_le_20⟩

/-- **`[ADVANCE B1.6]` Upgraded Full-Cube `Q_5` Monochromatic Cover Bracket (`[50, 51]`, Beating Track 20's `49`):** -/
theorem ip_f2_b5_full_cube_cover_bracket_50_51 :
    (∀ {ι : Type*} (I : Finset ι)
      (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = val) →
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) →
      50 ≤ I.card) ∧
    (∃ (zOf : Fin 51 → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
      (WOf : Fin 51 → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))),
      (∀ i, ∃ val : ZMod 2, ∀ w ∈ WOf i, hyperbolicQ (ZMod 2) 5 (zOf i + w) = val) ∧
      (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), ∃ i, p ∈ affineSheetSet (zOf i) (WOf i))) := by
  refine ⟨?_, ip_f2_b5_full_cube_cover_le_51⟩
  intro ι I z W hmono hcov
  classical
  let V := (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2); let I0 := I.filter fun α => hyperbolicQ (ZMod 2) 5 (z α) = 0
  let I1 := I.filter fun α => ¬ (hyperbolicQ (ZMod 2) 5 (z α) = 0); have hpart := card_filter_add_not I (fun α => hyperbolicQ (ZMod 2) 5 (z α) = 0)
  have hconst_z : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = hyperbolicQ (ZMod 2) 5 (z α) := fun α hα w hw => by
    obtain ⟨val, hval⟩ := hmono α hα; have h0 : hyperbolicQ (ZMod 2) 5 (z α) = val := by simpa using hval 0 (W α).zero_mem
    rw [hval w hw, h0]
  have hI0_ge : 19 ≤ I0.card :=
    ip_f2_b5_affine_cover_bracket_19_20.1 I0 z W
      (fun α hα w hw => by have hα' := Finset.mem_filter.mp hα; rw [hconst_z α hα'.1 w hw, hα'.2])
      (fun p hp => by
        obtain ⟨α, hα, hpS⟩ := hcov p; have hQα : hyperbolicQ (ZMod 2) 5 (z α) = 0 := by have h := hconst_z α hα (p - z α) hpS; rw [add_sub_cancel] at h; rw [← h, hp]
        exact ⟨α, Finset.mem_filter.mpr ⟨hα, hQα⟩, hpS⟩)
  let F1 : Finset V := Finset.univ.filter fun p => hyperbolicQ (ZMod 2) 5 p = 1
  have hF1_card : F1.card = 496 := by
    have hF0 : (Finset.univ.filter fun p : V => hyperbolicQ (ZMod 2) 5 p = 0).card = 528 := by
      have h := hyperbolic_fiber0_card_general (K := ZMod 2) (b := 5) (by omega); rw [ZMod.card] at h; norm_num at h; rw [← h]; refine congrArg Finset.card (Finset.ext fun p => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htot := card_filter_add_not (Finset.univ : Finset V) (fun p => hyperbolicQ (ZMod 2) 5 p = 0)
    have hF1_eq : Finset.univ.filter (fun p : V => ¬ (hyperbolicQ (ZMod 2) 5 p = 0)) = F1 := by ext p; simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]; rcases zmod2_eq_zero_or_one (hyperbolicQ (ZMod 2) 5 p) with h | h <;> simp [h]
    have hV : (Finset.univ : Finset V).card = 1024 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card]; norm_num
    rw [hF1_eq, hV] at htot; omega
  have hF1_cov : F1 ⊆ I1.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α) := fun p hp => by
    obtain ⟨α, hα, hpS⟩ := hcov p; have hQα : hyperbolicQ (ZMod 2) 5 (z α) ≠ 0 := by have h := hconst_z α hα (p - z α) hpS; rw [add_sub_cancel] at h; rw [← h, (Finset.mem_filter.mp hp).2]; decide
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_filter.mpr ⟨hα, hQα⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpS⟩⟩
  have h496_le : 496 ≤ I1.card * 16 := by
    calc 496 = F1.card := hF1_card.symm
      _ ≤ (I1.biUnion fun α => Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_le_card hF1_cov
      _ ≤ ∑ α ∈ I1, (Finset.univ.filter fun p => p ∈ affineSheetSet (z α) (W α)).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ I1, 16 := Finset.sum_le_sum fun α hα => by
          have hα' := Finset.mem_filter.mp hα
          have hlt5 := hyperbolic_no_dim_b_sheet_in_nonzero_fiber (z α) (W α)
            (hyperbolicQ (ZMod 2) 5 (z α)) hα'.2 (hconst_z α hα'.1)
          rw [card_affineSheet, ZMod.card]
          exact (Nat.pow_le_pow_right (by omega) (by omega : finrank (ZMod 2) (W α) ≤ 4)).trans (by norm_num)
      _ = I1.card * 16 := by simp
  change I0.card + I1.card = I.card at hpart; omega

end Section3FrontB1OddCovers

/-!
================================================================================
SECTION 4: FRONT B2 — EXACT `minAvoidCodim(3, 4, K) = 4` OVER EVERY FIELD `K`
& UPGRADED `(3, 4)` `𝔽₄`-SOUND `Res(⊕)` LOWER BOUNDS
================================================================================
-/

section Section4FrontB2MinAvoid34

/-! ### 4.1 Compact Matrix / Linear-Algebra Primitives & `GL_3(K)` Surjectivity Lemmas -/

private def matDot31 {K : Type*} [Field K] {m b : ℕ} (A B : Matrix (Fin m) (Fin b) K) : K :=
  ∑ i : Fin m, ∑ j : Fin b, A i j * B i j

private lemma matDot31_add_right {K : Type*} [Field K] {m b : ℕ} (A B C : Matrix (Fin m) (Fin b) K) :
    matDot31 A (B + C) = matDot31 A B + matDot31 A C := by
  simp only [matDot31, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma matDot31_smul_right {K : Type*} [Field K] {m b : ℕ} (c : K) (A B : Matrix (Fin m) (Fin b) K) :
    matDot31 A (c • B) = c * matDot31 A B := by
  simp only [matDot31, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma matDot31_comm {K : Type*} [Field K] {m b : ℕ} (A B : Matrix (Fin m) (Fin b) K) :
    matDot31 A B = matDot31 B A := by simp only [matDot31, mul_comm]

private lemma matDot31_zero_left {K : Type*} [Field K] {m b : ℕ} (B : Matrix (Fin m) (Fin b) K) :
    matDot31 (0 : Matrix (Fin m) (Fin b) K) B = 0 := by simp [matDot31]

private lemma matDot31_single_right {K : Type*} [Field K] {m b : ℕ}
    (A : Matrix (Fin m) (Fin b) K) (r : Fin m) (s : Fin b) (v : K) :
    matDot31 A (Matrix.single r s v) = A r s * v := by
  unfold matDot31; rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp [Matrix.single]
    · intro j _ hjs; simp [Matrix.single, hjs.symm]
    · intro hm; exact absurd (Finset.mem_univ s) hm
  · intro i _ hir; exact Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, hir.symm]
  · intro hm; exact absurd (Finset.mem_univ r) hm

private lemma matDot31_mul_right {K : Type*} [Field K] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (X : Matrix (Fin m) (Fin k) K) (P : Matrix (Fin k) (Fin n) K) :
    matDot31 A (X * P) = matDot31 (A * Pᵀ) X := by
  simp only [matDot31, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma matDot31_mul_left {K : Type*} [Field K] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (P : Matrix (Fin m) (Fin k) K) (X : Matrix (Fin k) (Fin n) K) :
    matDot31 A (P * X) = matDot31 (Pᵀ * A) X := by
  simp only [matDot31, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : Fin m, ∑ j : Fin n, ∑ r : Fin k, A i j * (P i r * X r j)
      = ∑ i : Fin m, ∑ r : Fin k, ∑ j : Fin n, P i r * A i j * X r j :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin n, P i r * A i j * X r j := Finset.sum_comm
    _ = ∑ r : Fin k, ∑ j : Fin n, ∑ i : Fin m, P i r * A i j * X r j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma matDot31_transpose {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) :
    matDot31 A Bᵀ = matDot31 Aᵀ B := by simp only [matDot31, Matrix.transpose_apply]; rw [Finset.sum_comm]

private lemma matDot31_outer_right {K : Type*} [Field K] {m b : ℕ}
    (A : Matrix (Fin m) (Fin b) K) (u : Fin m → K) (v : Fin b → K) :
    matDot31 A (Matrix.of fun i j => u i * v j) = dotProduct u (A *ᵥ v) := by
  simp only [matDot31, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private def evalMatRight {K : Type*} [Field K] {b : ℕ} (n : Fin b → K) :
    Matrix (Fin 3) (Fin b) K →ₗ[K] (Fin 3 → K) where
  toFun M := M *ᵥ n
  map_add' A B := Matrix.add_mulVec A B n
  map_smul' c A := by simp [Matrix.smul_mulVec]

private def dotLin {K : Type*} [Field K] {k b : ℕ} (v : Fin k → (Fin b → K)) :
    (Fin b → K) →ₗ[K] (Fin k → K) where
  toFun w r := dotProduct (v r) w
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' _ _ := funext fun _ => by simp [dotProduct_smul]

private lemma dotLin_ker_finrank_ge {K : Type*} [Field K] {k b : ℕ} (v : Fin k → (Fin b → K)) :
    b - k ≤ finrank K (LinearMap.ker (dotLin v)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin v); have hr : finrank K (LinearMap.range (dotLin v)) ≤ k := (Submodule.finrank_le _).trans (by simp); have hb : finrank K (Fin b → K) = b := by simp
  omega

private lemma exists_ker_ne_zero {K : Type*} [Field K] {k b : ℕ} (hkb : k < b) (v : Fin k → (Fin b → K)) :
    ∃ w : Fin b → K, w ≠ 0 ∧ ∀ r, dotProduct (v r) w = 0 := by
  classical
  have hpos : 0 < finrank K (LinearMap.ker (dotLin v)) := by have := dotLin_ker_finrank_ge v; omega
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (dotLin v))
    (fun hbot => by rw [hbot, finrank_bot] at hpos; omega)
  exact ⟨w, hne, fun r => congrFun hw r⟩

private lemma li_singleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v : V} (hv : v ≠ 0) :
    LinearIndependent K ![v] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  fin_cases i; exact (smul_eq_zero.mp (by simpa [Fin.sum_univ_one] using hg)).resolve_right hv

private lemma li_two_of_not_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {v₁ v₂ : V}
    (hv₁ : v₁ ≠ 0) (hnot : ∀ c : K, v₂ ≠ c • v₁) : LinearIndependent K ![v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  by_cases hg1 : g 1 = 0
  · rw [hg1, zero_smul, add_zero] at hg; have hg0 := (smul_eq_zero.mp hg).resolve_right hv₁; intro i; fin_cases i <;> assumption
  · exfalso; refine hnot (-(g 1)⁻¹ * g 0) ?_
    have h := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
    rw [smul_smul, inv_mul_cancel₀ hg1, one_smul, smul_neg, smul_smul] at h; rw [h]; simp [neg_mul]

private lemma finrank_span_singleton_le1 {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (v : V) :
    finrank K (Submodule.span K {v}) ≤ 1 := by
  by_cases h : v = 0
  · subst h; rw [Submodule.span_zero_singleton, finrank_bot]; omega
  · rw [finrank_span_singleton h]

private lemma fin3_third {r₀ r₁ : Fin 3} (hr01 : r₀ ≠ r₁) :
    ∃ r₂ : Fin 3, r₂ ≠ r₀ ∧ r₂ ≠ r₁ ∧ ∀ r : Fin 3, r = r₀ ∨ r = r₁ ∨ r = r₂ := by
  fin_cases r₀ <;> fin_cases r₁
  · exact absurd rfl hr01
  · exact ⟨2, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨1, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨2, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact absurd rfl hr01
  · exact ⟨0, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨1, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨0, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact absurd rfl hr01

private lemma fin3_other2 (r₀ : Fin 3) :
    ∃ r₁ r₂ : Fin 3, r₁ ≠ r₀ ∧ r₂ ≠ r₀ ∧ r₁ ≠ r₂ ∧ ∀ r : Fin 3, r = r₀ ∨ r = r₁ ∨ r = r₂ := by
  fin_cases r₀
  · exact ⟨1, 2, by decide, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun r => by fin_cases r <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun r => by fin_cases r <;> simp⟩

private lemma fin3_sum_split {M : Type*} [AddCommMonoid M] {r₀ r₁ r₂ : Fin 3}
    (hr01 : r₀ ≠ r₁) (hr20 : r₂ ≠ r₀) (hr21 : r₂ ≠ r₁) (hcov : ∀ r : Fin 3, r = r₀ ∨ r = r₁ ∨ r = r₂)
    (f : Fin 3 → M) : ∑ r : Fin 3, f r = f r₀ + f r₁ + f r₂ := by
  have hfin : (Finset.univ : Finset (Fin 3)) = {r₀, r₁, r₂} := by ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hcov r
  rw [hfin, Finset.sum_insert (by simp [hr01, hr20.symm]), Finset.sum_insert (by simp [hr21.symm]),
    Finset.sum_singleton, add_assoc]

private lemma dot_surj_of_li {K : Type*} [Field K] {k b : ℕ}
    (v : Fin k → (Fin b → K)) (hv : LinearIndependent K v) (c : Fin k → K) :
    ∃ y : Fin b → K, ∀ r : Fin k, dotProduct (v r) y = c r := by
  classical
  let ψ : (Fin k → K) →ₗ[K] (Fin b → K) :=
    { toFun := fun g => ∑ r : Fin k, g r • v r
      map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hker : LinearMap.ker ψ = ⊥ := (Submodule.eq_bot_iff _).mpr fun g hg =>
    funext (Fintype.linearIndependent_iff.mp hv g hg)
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective ψ hker; refine ⟨fun j => dotProduct c (ret (Pi.single j 1)), fun r => ?_⟩
  have hvr : v r = ∑ j : Fin b, v r j • Pi.single j (1 : K) := by funext s; simp [Finset.sum_apply, Pi.single_apply]
  have hret_vr : ret (v r) = Pi.single r (1 : K) := by
    have hψe : ψ (Pi.single r (1 : K)) = v r := by simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]; rw [Finset.sum_eq_single r] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
    rw [← hψe]; exact LinearMap.congr_fun hret (Pi.single r 1)
  have hdot : dotProduct (v r) (fun j => dotProduct c (ret (Pi.single j 1))) = dotProduct c (ret (v r)) := by
    conv_rhs => rw [hvr, map_sum]
    simp only [dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hdot, hret_vr, dotProduct_single, mul_one]

private lemma exists_unit_row0 {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (u : Fin m → K) (hu : u ≠ 0) :
    ∃ P : Units (Matrix (Fin m) (Fin m) K), P.1 ⟨0, hm⟩ = u := by
  classical
  let L : Submodule K (Fin m → K) := Submodule.span K {u}; obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
  have hC : finrank K C = m - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L C; rw [hLC.sup_eq_top, hLC.inf_eq_bot, finrank_top, finrank_bot, add_zero, finrank_span_singleton hu] at h; have hV : finrank K (Fin m → K) = m := by simp
    omega
  let bC := (Module.finBasis K C).reindex (finCongr hC); let Pmat : Matrix (Fin m) (Fin m) K := Matrix.of fun i => if hi : i.1 = 0 then u else (bC ⟨i.1 - 1, by omega⟩).1; have hrow0 : Pmat ⟨0, hm⟩ = u := by funext j; simp [Pmat]
  have hlin : LinearIndependent K (fun i : Fin m => Pmat i) := by
    rw [Fintype.linearIndependent_iff]; intro g hg; let i0 : Fin m := ⟨0, hm⟩; have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin m => g i • Pmat i) (Finset.mem_univ i0); rw [hg] at hsplit
    have hmemL : g i0 • Pmat i0 ∈ L := hrow0 ▸ L.smul_mem _ (Submodule.subset_span rfl)
    have hmemC : ∑ i ∈ Finset.univ.erase i0, g i • Pmat i ∈ C := C.sum_mem fun i hi => by
      have hne0 : i.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hi (Fin.ext h0); have hPi : Pmat i = (bC ⟨i.1 - 1, by omega⟩).1 := by funext j; simp [Pmat, hne0]
      rw [hPi]; exact C.smul_mem _ (bC ⟨i.1 - 1, by omega⟩).2
    have h0L : g i0 • Pmat i0 = 0 := by have hinf : g i0 • Pmat i0 ∈ L ⊓ C := ⟨hmemL, (eq_neg_of_add_eq_zero_left hsplit) ▸ C.neg_mem hmemC⟩; rwa [hLC.inf_eq_bot, Submodule.mem_bot] at hinf
    have hg0 : g i0 = 0 := (smul_eq_zero.mp (by rwa [hrow0] at h0L)).resolve_right hu
    have hsumC0 : ∑ j : Fin (m - 1), g ⟨j.1 + 1, by omega⟩ • bC j = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; have hser : ∑ i ∈ Finset.univ.erase i0, g i • Pmat i = 0 := by rwa [h0L, zero_add] at hsplit
      rw [← hser]
      refine Finset.sum_nbij (fun j : Fin (m - 1) => (⟨j.1 + 1, by omega⟩ : Fin m))
        (fun j _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun i hi => by
          have hne0 : i.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hi (Fin.ext h0)
          exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ => by
          have hP : Pmat ⟨j.1 + 1, by omega⟩ = (bC j).1 := by funext t; simp [Pmat]
          change (g ⟨j.1 + 1, by omega⟩ • bC j).1 = _; rw [SetLike.val_smul, hP])
    have hg_rest := Fintype.linearIndependent_iff.mp bC.linearIndependent _ hsumC0; intro i; by_cases hi0 : i.1 = 0
    · exact (Fin.ext hi0 : i = i0) ▸ hg0
    · rw [show i = ⟨(i.1 - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hg_rest ⟨i.1 - 1, by omega⟩
  have hdet_ne : Pmat.det ≠ 0 := fun hd => by
    have hdT : Pmatᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdT; have h0 : ∑ i : Fin m, v i • Pmat i = 0 := funext fun j => by simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hv0 j
    exact hv_ne (funext (Fintype.linearIndependent_iff.mp hlin v h0))
  exact ⟨((Matrix.isUnit_iff_isUnit_det Pmat).mpr (isUnit_iff_ne_zero.mpr hdet_ne)).unit, hrow0⟩

private lemma row0_inv_mulVec {K : Type*} [Field K] {m : ℕ} (hm : 0 < m)
    (P : Units (Matrix (Fin m) (Fin m) K)) (u : Fin m → K) (hP : P.1 ⟨0, hm⟩ = u) :
    ((P⁻¹).1)ᵀ *ᵥ u = Pi.single ⟨0, hm⟩ 1 := by
  have h1 : P.1ᵀ *ᵥ Pi.single ⟨0, hm⟩ (1 : K) = u := funext fun k => by simp [Matrix.mulVec_single, hP]
  rw [← h1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one, Matrix.one_mulVec]

private lemma row0_outer_dot {K : Type*} [Field K] {b : ℕ}
    (P : Units (Matrix (Fin 3) (Fin 3) K)) (u : Fin 3 → K) (hP : P.1 0 = u)
    (a : Fin b → K) (X : Matrix (Fin 3) (Fin b) K) :
    matDot31 (Matrix.of fun i j => u i * a j) ((P⁻¹).1 * X) = dotProduct a (X 0) := by
  have hPu : ((P⁻¹).1)ᵀ *ᵥ u = (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) := row0_inv_mulVec (by omega : 0 < 3) P u hP; rw [matDot31_mul_left]
  have hM : ((P⁻¹).1)ᵀ * (Matrix.of fun i j => u i * a j) =
      Matrix.of fun i j => (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) i * a j :=
    Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, Matrix.of_apply]; have hi : ∑ k : Fin 3, ((P⁻¹).1)ᵀ i k * u k = (Pi.single (0 : Fin 3) (1 : K) : Fin 3 → K) i := congrFun hPu i; rw [← hi, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hM]; simp only [matDot31, Matrix.of_apply, dotProduct]; rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0; exact Finset.sum_eq_zero fun _ _ => by simp [Pi.single_eq_of_ne hi0]
  · intro hm; exact absurd (Finset.mem_univ 0) hm

private def transv3 {K : Type*} [Field K] (i j : Fin 3) (hij : i ≠ j) (t : K) :
    Units (Matrix (Fin 3) (Fin 3) K) where
  val := 1 + t • Matrix.single i j 1
  inv := 1 + (-t) • Matrix.single i j 1
  val_inv := by
    have hsq : Matrix.single i j (1 : K) * Matrix.single i j (1 : K) = 0 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ => by
        split_ifs with h1 h2
        · exact absurd (h1.2.trans h2.1.symm) hij.symm
        · simp
        · simp
        · simp
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hsq,
      smul_zero, add_zero, add_assoc, ← add_smul]
    rw [add_neg_cancel, zero_smul, add_zero]
  inv_val := by
    have hsq : Matrix.single i j (1 : K) * Matrix.single i j (1 : K) = 0 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ => by
        split_ifs with h1 h2
        · exact absurd (h1.2.trans h2.1.symm) hij.symm
        · simp
        · simp
        · simp
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hsq,
      smul_zero, add_zero, add_assoc, ← add_smul]
    rw [neg_add_cancel, zero_smul, add_zero]

private lemma gl3_hits_codim1 {K : Type*} [Field K]
    (A : Matrix (Fin 3) (Fin 3) K) (hA : A ≠ 0) (c : K) :
    ∃ P : Units (Matrix (Fin 3) (Fin 3) K), matDot31 A P.1 = c := by
  have ⟨i, j, hij⟩ : ∃ i j : Fin 3, A i j ≠ 0 := by by_contra h; push Not at h; exact hA (Matrix.ext fun i j => h i j)
  by_cases hne : i ≠ j
  · refine ⟨transv3 i j hne ((c - matDot31 A 1) * (A i j)⁻¹), ?_⟩
    simp only [transv3, matDot31_add_right, matDot31_smul_right, matDot31_single_right, mul_one]; field_simp [hij]; ring
  · push Not at hne; subst hne; let k : Fin 3 := if i = 0 then 1 else 0; have hik : i ≠ k := by fin_cases i <;> decide
    let Smat : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r s => if Equiv.swap i k r = s then 1 else 0
    have hSS : Smat * Smat = 1 := by
      ext r s; simp only [Smat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]; rw [Finset.sum_eq_single (Equiv.swap i k r)]
      · simp
      · intro m _ hm; simp [Ne.symm hm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    let S : Units (Matrix (Fin 3) (Fin 3) K) := ⟨Smat, Smat, hSS, hSS⟩
    have hES : Matrix.single i k (1 : K) * Smat = Matrix.single i i 1 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.single, Smat, Matrix.of_apply]; rw [Finset.sum_eq_single k]
      · by_cases hri : i = r <;> by_cases hsi : i = s <;> simp [hri, hsi, Equiv.swap_apply_right]
      · intro m _ hmk; simp [Ne.symm hmk]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    let t := (c - matDot31 A Smat) * (A i i)⁻¹; refine ⟨transv3 i k hik t * S, ?_⟩
    change matDot31 A ((1 + t • Matrix.single i k 1) * Smat) = c
    rw [add_mul, one_mul, Matrix.smul_mul, hES, matDot31_add_right, matDot31_smul_right,
      matDot31_single_right, mul_one]
    dsimp only [t]; field_simp [hij]; ring

private lemma trace_inv_add_trace_surjective_gl3 {K : Type*} [Field K]
    (A B : Matrix (Fin 3) (Fin 3) K) (hAB : A ≠ 0 ∨ B ≠ 0) (c : K) :
    ∃ P : Units (Matrix (Fin 3) (Fin 3) K), matDot31 A P.1 + matDot31 B (P⁻¹).1 = c := by
  let slope : Units (Matrix (Fin 3) (Fin 3) K) → Fin 3 → Fin 3 → K := fun P₀ i j => matDot31 A (P₀.1 * Matrix.single i j 1) - matDot31 B (Matrix.single i j 1 * (P₀⁻¹).1)
  have hslope_eq : ∀ P₀ i j, slope P₀ i j = (Aᵀ * P₀.1 - (P₀⁻¹).1 * Bᵀ) j i := fun P₀ i j => by
    simp only [slope, Matrix.sub_apply]
    rw [matDot31_mul_left A P₀.1 (Matrix.single i j 1), matDot31_single_right, mul_one,
      matDot31_mul_right B (Matrix.single i j 1) (P₀⁻¹).1, matDot31_single_right, mul_one]
    have h1 : (P₀.1ᵀ * A) i j = (Aᵀ * P₀.1) j i := by simp only [Matrix.mul_apply, Matrix.transpose_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h2 : (B * ((P₀⁻¹).1)ᵀ) i j = ((P₀⁻¹).1 * Bᵀ) j i := by simp only [Matrix.mul_apply, Matrix.transpose_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1, h2]
  by_cases hex : ∃ (P₀ : Units (Matrix (Fin 3) (Fin 3) K)) (i j : Fin 3), i ≠ j ∧ slope P₀ i j ≠ 0
  · obtain ⟨P₀, i, j, hij, hne⟩ := hex; let t := (c - (matDot31 A P₀.1 + matDot31 B (P₀⁻¹).1)) * (slope P₀ i j)⁻¹; refine ⟨P₀ * transv3 i j hij t, ?_⟩
    have h1 : (P₀ * transv3 i j hij t).1 = P₀.1 + t • (P₀.1 * Matrix.single i j 1) := by change P₀.1 * (1 + t • Matrix.single i j 1) = _; rw [mul_add, mul_one, Matrix.mul_smul]
    have h2 : ((P₀ * transv3 i j hij t)⁻¹).1 = (P₀⁻¹).1 + (-t) • (Matrix.single i j 1 * (P₀⁻¹).1) := by rw [mul_inv_rev]; change (1 + (-t) • Matrix.single i j 1) * (P₀⁻¹).1 = _; rw [add_mul, one_mul, Matrix.smul_mul]
    rw [h1, h2, matDot31_add_right, matDot31_smul_right, matDot31_add_right, matDot31_smul_right]
    have hrew : matDot31 A P₀.1 + t * matDot31 A (P₀.1 * Matrix.single i j 1) +
        (matDot31 B (P₀⁻¹).1 + -t * matDot31 B (Matrix.single i j 1 * (P₀⁻¹).1)) =
        (matDot31 A P₀.1 + matDot31 B (P₀⁻¹).1) + t * slope P₀ i j := by simp only [slope]; ring
    rw [hrew]; dsimp only [t]; field_simp [hne]; ring
  · exfalso; push Not at hex
    have hD0 : ∀ (P₀ : Units (Matrix (Fin 3) (Fin 3) K)) (i j : Fin 3), i ≠ j →
        (Aᵀ * P₀.1 - (P₀⁻¹).1 * Bᵀ) j i = 0 := fun P₀ i j hij => by rw [← hslope_eq]; exact hex P₀ i j hij
    have h1_off : ∀ i j : Fin 3, i ≠ j → A i j = B i j := fun i j hij => by have h := hD0 1 i j hij; simp only [Units.val_one, inv_one, mul_one, one_mul, Matrix.sub_apply, Matrix.transpose_apply] at h; exact sub_eq_zero.mp h
    have htr : ∀ a b i j : Fin 3, a ≠ b → i ≠ j →
        (if i = b then A a j else 0) + (if j = a then B i b else 0) = 0 := fun a b i j hab hij => by
      have h1 := hD0 (transv3 a b hab 1) i j hij; have h0 : (Aᵀ * (1 : Matrix (Fin 3) (Fin 3) K) - (1 : Matrix (Fin 3) (Fin 3) K) * Bᵀ) j i = 0 := by simpa using hD0 1 i j hij
      have hdiff : ((Aᵀ * (transv3 a b hab 1).1 - ((transv3 a b hab 1)⁻¹).1 * Bᵀ) -
          (Aᵀ * (1 : Matrix (Fin 3) (Fin 3) K) - (1 : Matrix (Fin 3) (Fin 3) K) * Bᵀ) : Matrix (Fin 3) (Fin 3) K) j i = 0 := by
        simp only [Matrix.sub_apply] at h1 h0 ⊢; rw [h1, h0, sub_self]
      have hsimp : (Aᵀ * (transv3 a b hab 1).1 - ((transv3 a b hab 1)⁻¹).1 * Bᵀ) -
          (Aᵀ * (1 : Matrix (Fin 3) (Fin 3) K) - (1 : Matrix (Fin 3) (Fin 3) K) * Bᵀ) =
          Aᵀ * Matrix.single a b 1 + Matrix.single a b 1 * Bᵀ := by
        change (Aᵀ * (1 + (1 : K) • Matrix.single a b 1) - (1 + (-1 : K) • Matrix.single a b 1) * Bᵀ) -
          (Aᵀ * 1 - 1 * Bᵀ) = _
        simp only [one_smul, neg_smul, mul_add, add_mul, mul_one, one_mul, Matrix.neg_mul]; abel
      rw [hsimp, Matrix.add_apply] at hdiff
      have hL : (Aᵀ * Matrix.single a b (1 : K)) j i = if i = b then A a j else 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply]; rw [Finset.sum_eq_single a]
        · by_cases hib : i = b
          · subst hib; simp
          · simp [hib, Ne.symm hib]
        · intro k _ hka; simp [Ne.symm hka]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      have hR : (Matrix.single a b (1 : K) * Bᵀ) j i = if j = a then B i b else 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply]; rw [Finset.sum_eq_single b]
        · by_cases hja : j = a
          · subst hja; simp
          · simp [hja, Ne.symm hja]
        · intro k _ hkb; simp [Ne.symm hkb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      rwa [hL, hR] at hdiff
    have hdiag_sum : ∀ a b : Fin 3, a ≠ b → A a a + B b b = 0 := fun a b hab => by simpa using htr a b b a hab hab.symm
    have hA_off : ∀ a d : Fin 3, a ≠ d → A a d = 0 := fun a d had => by
      have ⟨b, hba, hbd⟩ : ∃ b : Fin 3, a ≠ b ∧ b ≠ d := by fin_cases a <;> fin_cases d <;> decide
      have h := htr a b b d hba hbd; simp [had.symm] at h; exact h
    have hA_diag : ∀ a : Fin 3, A a a = A 0 0 := fun a => by
      fin_cases a
      · rfl
      · change A 1 1 = A 0 0; have h1 := hdiag_sum 1 2 (by decide); have h0 := hdiag_sum 0 2 (by decide); linear_combination h1 - h0
      · change A 2 2 = A 0 0; have h2 := hdiag_sum 2 1 (by decide); have h0 := hdiag_sum 0 1 (by decide); linear_combination h2 - h0
    have hB_diag : ∀ b : Fin 3, B b b = -A 0 0 := fun b => by
      fin_cases b
      · change B 0 0 = -A 0 0; have h := hdiag_sum 1 0 (by decide); rw [hA_diag 1] at h; linear_combination h
      · change B 1 1 = -A 0 0; have h := hdiag_sum 0 1 (by decide); linear_combination h
      · change B 2 2 = -A 0 0; have h := hdiag_sum 0 2 (by decide); linear_combination h
    let lam := A 0 0
    have hA_eq : A = lam • (1 : Matrix (Fin 3) (Fin 3) K) := Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp [lam, hA_diag i]
      · simp [hij, hA_off i j hij]
    have hB_eq : B = (-lam) • (1 : Matrix (Fin 3) (Fin 3) K) := Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; simp [lam, hB_diag i]
      · simp [hij, ← h1_off i j hij, hA_off i j hij]
    let C0 : Matrix (Fin 3) (Fin 3) K := ![![0, 1, 0], ![0, 0, 1], ![1, 1, 0]]; let C0i : Matrix (Fin 3) (Fin 3) K := ![![-1, 0, 1], ![1, 0, 0], ![0, 1, 0]]
    have hC1 : C0 * C0i = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [C0, C0i]
    have hC2 : C0i * C0 = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp [C0, C0i]
    let P₀ : Units (Matrix (Fin 3) (Fin 3) K) := ⟨C0, C0i, hC1, hC2⟩; have hlam0 := hD0 P₀ 1 0 (by decide); rw [hA_eq, hB_eq] at hlam0
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, one_mul, Matrix.mul_smul,
      mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, neg_mul, sub_neg_eq_add] at hlam0
    have h01 : P₀.1 0 1 = 1 ∧ (P₀⁻¹).1 0 1 = 0 := ⟨by change C0 0 1 = 1; simp [C0], by change C0i 0 1 = 0; simp [C0i]⟩; rw [h01.1, h01.2, mul_one, mul_zero, add_zero] at hlam0; rcases hAB with hA0 | hB0
    · exact hA0 (by rw [hA_eq, hlam0, zero_smul])
    · exact hB0 (by rw [hB_eq, hlam0, neg_zero, zero_smul])

private lemma matmul_33_codim1_surjective {K : Type*} [Field K]
    (A B T : Matrix (Fin 3) (Fin 3) K) (hAB : A ≠ 0 ∨ B ≠ 0) (c : K) :
    ∃ X Y : Matrix (Fin 3) (Fin 3) K, X * Yᵀ = T ∧ matDot31 A X + matDot31 B Y = c := by
  by_cases h1 : A ≠ 0 ∨ (T * B)ᵀ ≠ 0
  · obtain ⟨P, hP⟩ := trace_inv_add_trace_surjective_gl3 A (T * B)ᵀ h1 c; refine ⟨P.1, ((P⁻¹).1 * T)ᵀ, ?_, ?_⟩
    · rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, P.mul_inv, one_mul]
    · have hBY : matDot31 B ((P⁻¹).1 * T)ᵀ = matDot31 (T * B)ᵀ (P⁻¹).1 := by
        rw [matDot31_transpose, matDot31_mul_right Bᵀ (P⁻¹).1 T, Matrix.transpose_mul]
      rw [hBY]; exact hP
  · push Not at h1; obtain ⟨P, hP⟩ := gl3_hits_codim1 B (hAB.resolve_left (not_not.mpr h1.1)) c; refine ⟨T * ((P⁻¹).1)ᵀ, P.1, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one, mul_one]
    · rw [h1.1, matDot31_zero_left, zero_add]; exact hP

/-! ### 4.2 Rank-1 Rigidity & Avoiding-`n` Lemma for `3 × 4` Pencils -/

private lemma rank_one_rigidity_general {K : Type*} [Field K] {b : ℕ}
    (S : Submodule K (Matrix (Fin 3) (Fin b) K)) (hdim : 2 ≤ finrank K S)
    (hle1 : ∀ n : Fin b → K, finrank K (S.map (evalMatRight n)) ≤ 1) :
    ∃ u : Fin 3 → K, u ≠ 0 ∧ ∀ M ∈ S, ∃ w : Fin b → K, M = Matrix.of fun i j => u i * w j := by
  classical
  have hcollin : ∀ (n : Fin b → K) (M₁ M₂ : Matrix (Fin 3) (Fin b) K),
      M₁ ∈ S → M₂ ∈ S → M₁ *ᵥ n ≠ 0 → ∃ c : K, M₂ *ᵥ n = c • (M₁ *ᵥ n) := fun n M₁ M₂ h₁ h₂ hne => by
    have hle : Submodule.span K {M₁ *ᵥ n} ≤ S.map (evalMatRight n) := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_map.mpr ⟨M₁, h₁, rfl⟩))
    have hEq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hne]; exact hle1 n); rcases Submodule.mem_span_singleton.mp (hEq ▸ Submodule.mem_map.mpr ⟨M₂, h₂, rfl⟩) with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  have hrank1 : ∀ M ∈ S, ∀ n₁ n₂ : Fin b → K, M *ᵥ n₁ ≠ 0 → ∃ c : K, M *ᵥ n₂ = c • (M *ᵥ n₁) := by
    intro M hM n₁ n₂ hne1; by_contra hnot; push Not at hnot; have hind : LinearIndependent K ![M *ᵥ n₁, M *ᵥ n₂] := li_two_of_not_smul hne1 hnot
    have hne2 : M *ᵥ n₂ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hind ![0, 1] (by simp [h0]) 1)
    have hS_le : S ≤ Submodule.span K {M} := fun M₂ hM₂ => by
      obtain ⟨c₁, hc₁⟩ := hcollin n₁ M M₂ hM hM₂ hne1; obtain ⟨c₂, hc₂⟩ := hcollin n₂ M M₂ hM hM₂ hne2
      have hne12 : M *ᵥ (n₁ + n₂) ≠ 0 := fun h0 => by rw [Matrix.mulVec_add] at h0; exact one_ne_zero (Fintype.linearIndependent_iff.mp hind ![1, 1] (by simp [h0]) 0)
      obtain ⟨c₃, hc₃⟩ := hcollin (n₁ + n₂) M M₂ hM hM₂ hne12; rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, hc₁, hc₂] at hc₃
      have hsub12 : (c₁ - c₃) • (M *ᵥ n₁) + (c₂ - c₃) • (M *ᵥ n₂) = 0 := by
        have h : (c₁ - c₃) • (M *ᵥ n₁) + (c₂ - c₃) • (M *ᵥ n₂) = (c₁ • (M *ᵥ n₁) + c₂ • (M *ᵥ n₂)) - (c₃ • (M *ᵥ n₁) + c₃ • (M *ᵥ n₂)) := by simp only [sub_smul]; abel
        rw [h, hc₃, sub_self]
      have hcoef := Fintype.linearIndependent_iff.mp hind ![c₁ - c₃, c₂ - c₃] (by simpa using hsub12); have hc12 : c₁ = c₂ := (sub_eq_zero.mp (by simpa using hcoef 0)).trans (sub_eq_zero.mp (by simpa using hcoef 1)).symm
      rw [Submodule.mem_span_singleton]; refine ⟨c₁, Matrix.ext fun i j => ?_⟩
      suffices hmv : ∀ n : Fin b → K, M₂ *ᵥ n = c₁ • (M *ᵥ n) by
        simpa [Matrix.mulVec_single, mul_one, Matrix.smul_apply] using (congrFun (hmv (Pi.single j 1)) i).symm
      intro n
      by_cases hMn : M *ᵥ n = 0
      · obtain ⟨d₁, hd₁⟩ := hcollin (n₁ + n) M M₂ hM hM₂ (by rw [Matrix.mulVec_add, hMn, add_zero]; exact hne1); obtain ⟨d₂, hd₂⟩ := hcollin (n₂ + n) M M₂ hM hM₂ (by rw [Matrix.mulVec_add, hMn, add_zero]; exact hne2)
        rw [Matrix.mulVec_add, Matrix.mulVec_add, hMn, add_zero, hc₁] at hd₁; rw [Matrix.mulVec_add, Matrix.mulVec_add, hMn, add_zero, hc₂] at hd₂; have hm1 : M₂ *ᵥ n = (d₁ - c₁) • (M *ᵥ n₁) := by rw [sub_smul]; exact eq_sub_of_add_eq' hd₁
        have hm2 : M₂ *ᵥ n = (d₂ - c₂) • (M *ᵥ n₂) := by rw [sub_smul]; exact eq_sub_of_add_eq' hd₂
        have h0 : (d₁ - c₁) • (M *ᵥ n₁) + (-(d₂ - c₂)) • (M *ᵥ n₂) = 0 := by rw [← hm1, neg_smul, ← hm2, add_neg_cancel]
        have hdc := Fintype.linearIndependent_iff.mp hind ![d₁ - c₁, -(d₂ - c₂)] (by simpa using h0); rw [hm1, show d₁ - c₁ = 0 by simpa using hdc 0, zero_smul, hMn, smul_zero]
      · obtain ⟨cn, hcn⟩ := hcollin n M M₂ hM hM₂ hMn
        by_cases hdep1 : ∃ t : K, M *ᵥ n = t • (M *ᵥ n₁)
        · rcases hdep1 with ⟨t, ht⟩; have ht0 : t ≠ 0 := fun h0 => hMn (by rw [ht, h0, zero_smul])
          have hne_n2 : M *ᵥ (n + n₂) ≠ 0 := fun h0 => by rw [Matrix.mulVec_add, ht] at h0; exact one_ne_zero (Fintype.linearIndependent_iff.mp hind ![t, 1] (by simp [h0]) 1)
          obtain ⟨d, hd⟩ := hcollin (n + n₂) M M₂ hM hM₂ hne_n2; rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, hcn, hc₂, ht, smul_smul, smul_smul] at hd
          have hsub_n : (cn * t - d * t) • (M *ᵥ n₁) + (c₂ - d) • (M *ᵥ n₂) = 0 := by
            have h : (cn * t - d * t) • (M *ᵥ n₁) + (c₂ - d) • (M *ᵥ n₂) =
                ((cn * t) • (M *ᵥ n₁) + c₂ • (M *ᵥ n₂)) - ((d * t) • (M *ᵥ n₁) + d • (M *ᵥ n₂)) := by simp only [sub_smul]; abel
            rw [h, hd, sub_self]
          have hc' := Fintype.linearIndependent_iff.mp hind ![cn * t - d * t, c₂ - d] (by simpa using hsub_n); have hd_eq : c₂ = d := sub_eq_zero.mp (by simpa using hc' 1)
          have hcn_eq : cn = d := mul_right_cancel₀ ht0 (sub_eq_zero.mp (by simpa using hc' 0)); rw [hcn, hcn_eq, ← hd_eq, hc12]
        · have hne_n1 : M *ᵥ (n + n₁) ≠ 0 := fun h0 => hdep1 ⟨-1, by rw [Matrix.mulVec_add] at h0; rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h0⟩
          obtain ⟨d, hd⟩ := hcollin (n + n₁) M M₂ hM hM₂ hne_n1; rw [Matrix.mulVec_add, Matrix.mulVec_add, smul_add, hcn, hc₁] at hd
          have h0 : (cn - d) • (M *ᵥ n) = (d - c₁) • (M *ᵥ n₁) := by
            have h : (cn - d) • (M *ᵥ n) - (d - c₁) • (M *ᵥ n₁) = (cn • (M *ᵥ n) + c₁ • (M *ᵥ n₁)) - (d • (M *ᵥ n) + d • (M *ᵥ n₁)) := by simp only [sub_smul]; abel
            exact sub_eq_zero.mp (by rw [h, hd, sub_self])
          have hcd : cn = d := by
            by_contra hne_cd; refine hdep1 ⟨(cn - d)⁻¹ * (d - c₁), ?_⟩
            have h := congrArg ((cn - d)⁻¹ • ·) h0
            rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_cd), one_smul, smul_smul] at h
          have hdc : d = c₁ := by rw [hcd, sub_self, zero_smul] at h0; exact sub_eq_zero.mp ((smul_eq_zero.mp h0.symm).resolve_right hne1)
          rw [hcn, hcd, hdc]
    have hle : finrank K S ≤ 1 := (Submodule.finrank_mono hS_le).trans (finrank_span_singleton_le1 M); omega
  obtain ⟨M₀, hM₀S, hM₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := S)
    (fun hbot => by rw [hbot, finrank_bot] at hdim; omega)
  have hfactor : ∀ M ∈ S, M ≠ 0 → ∃ u : Fin 3 → K, ∃ w : Fin b → K,
      u ≠ 0 ∧ w ≠ 0 ∧ M = Matrix.of fun i j => u i * w j := fun M hMS hMne => by
    have ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀, M i₀ j₀ ≠ 0 := by by_contra h; push Not at h; exact hMne (Matrix.ext fun i j => h i j)
    let u : Fin 3 → K := fun i => M i j₀; have hu_ne : u ≠ 0 := fun h0 => hij₀ (congrFun h0 i₀); have hM_e : M *ᵥ Pi.single j₀ 1 ≠ 0 := fun h0 => hu_ne (funext fun i => by simpa [u, Matrix.mulVec_single] using congrFun h0 i)
    choose w hw using fun j : Fin b => hrank1 M hMS (Pi.single j₀ 1) (Pi.single j 1) hM_e; have hEq : M = Matrix.of fun i j => u i * w j := Matrix.ext fun i j => by simpa [u, Matrix.mulVec_single, mul_comm] using congrFun (hw j) i
    exact ⟨u, w, hu_ne, fun h0 => hMne (by rw [hEq]; ext i j; simp [h0]), hEq⟩
  obtain ⟨u₀, w₀, hu₀, hw₀, hM₀_eq⟩ := hfactor M₀ hM₀S hM₀_ne; refine ⟨u₀, hu₀, fun M hMS => ?_⟩
  by_cases hM0 : M = 0
  · exact ⟨0, by rw [hM0]; ext i j; simp⟩
  · obtain ⟨u, w, _, hw, hMeq⟩ := hfactor M hMS hM0
    have ⟨n, hn₀, hn⟩ : ∃ n : Fin b → K, dotProduct w₀ n ≠ 0 ∧ dotProduct w n ≠ 0 := by
      by_cases hdep : ∃ a : K, w = a • w₀
      · rcases hdep with ⟨a, rfl⟩; have ha0 : a ≠ 0 := fun h0 => hw (by rw [h0, zero_smul]); have ⟨j, hj⟩ : ∃ j, w₀ j ≠ 0 := by by_contra h; push Not at h; exact hw₀ (funext h)
        exact ⟨Pi.single j 1, by simpa [dotProduct_single] using hj, by simpa [dotProduct_single, Pi.smul_apply, smul_eq_mul] using mul_ne_zero ha0 hj⟩
      · push Not at hdep; obtain ⟨n, hn⟩ := dot_surj_of_li ![w₀, w] (li_two_of_not_smul hw₀ hdep) ![1, 1]; exact ⟨n, by simpa using hn 0 ▸ one_ne_zero, by simpa using hn 1 ▸ one_ne_zero⟩
    have hM₀n : M₀ *ᵥ n = dotProduct w₀ n • u₀ := funext fun i => by simp only [hM₀_eq, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hMn : M *ᵥ n = dotProduct w n • u := funext fun i => by simp only [hMeq, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨c, hc⟩ := hcollin n M₀ M hM₀S hMS (by rw [hM₀n]; exact smul_ne_zero hn₀ hu₀); rw [hMn, hM₀n] at hc
    have hu_eq : u = ((dotProduct w n)⁻¹ * c * dotProduct w₀ n) • u₀ := by
      have h := congrArg ((dotProduct w n)⁻¹ • ·) hc
      rwa [smul_smul, inv_mul_cancel₀ hn, one_smul, smul_smul, smul_smul] at h
    refine ⟨((dotProduct w n)⁻¹ * c * dotProduct w₀ n) • w, ?_⟩
    rw [hMeq, hu_eq]; ext i j; simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma exists_two_avoiding_n_of_dim2 {K : Type*} [Field K]
    (U₀ U₁ : Matrix (Fin 3) (Fin 4) K) (n₁ : Fin 4 → K) (hli1 : LinearIndependent K ![U₀ *ᵥ n₁, U₁ *ᵥ n₁]) :
    ∃ n₂ : Fin 4 → K, (∀ a : K, n₂ ≠ a • n₁) ∧ LinearIndependent K ![U₀ *ᵥ n₂, U₁ *ᵥ n₂] := by
  classical
  have hn1_ne : n₁ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli1 ![1, 0] (by simp [h0]) 0); by_contra hbad; push Not at hbad
  obtain ⟨P, hP0⟩ := exists_unit_row0 (by omega : 0 < 4) n₁ hn1_ne; let hvec : Fin 3 → (Fin 4 → K) := fun k => P.1 k.succ
  have hP_li : LinearIndependent K (fun i : Fin 4 => P.1 i) := by
    rw [Fintype.linearIndependent_iff]; intro g hg; have hmul : P.1ᵀ *ᵥ g = 0 := funext fun j => by simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hg j
    have hg0 : g = 0 := by
      have := congrArg (((P⁻¹).1)ᵀ *ᵥ ·) hmul
      rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    intro i; exact congrFun hg0 i
  have hnot_col : ∀ x : Fin 3 → K, x ≠ 0 → ∀ a : K, ∑ k : Fin 3, x k • hvec k ≠ a • n₁ := fun x hx a heq => by
    let g : Fin 4 → K := Fin.cons (-a) x
    have hg0 : ∑ i : Fin 4, g i • P.1 i = 0 := by rw [Fin.sum_univ_succ]; simp only [g, Fin.cons_zero, Fin.cons_succ]; change (-a) • P.1 ⟨0, by omega⟩ + ∑ k : Fin 3, x k • hvec k = 0; rw [hP0, neg_smul, heq, neg_add_cancel]
    exact hx (funext fun k => by simpa [g] using Fintype.linearIndependent_iff.mp hP_li g hg0 k.succ)
  have hnot_col_add : ∀ x : Fin 3 → K, x ≠ 0 → ∀ a : K, n₁ + ∑ k : Fin 3, x k • hvec k ≠ a • n₁ := fun x hx a heq =>
    hnot_col x hx (a - 1) (by rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' heq)
  let A₀ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i k => (U₀ *ᵥ hvec k) i; let A₁ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i k => (U₁ *ᵥ hvec k) i
  have hAmul : ∀ (U : Matrix (Fin 3) (Fin 4) K) (x : Fin 3 → K),
      (Matrix.of fun i k => (U *ᵥ hvec k) i) *ᵥ x = U *ᵥ (∑ k : Fin 3, x k • hvec k) := fun U x => by
    ext i; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdep_all : ∀ x : Fin 3 → K, finrank K ((Submodule.span K {A₀, A₁}).map (evalMatRight x)) ≤ 1 := fun x => by
    have hsp : (Submodule.span K {A₀, A₁}).map (evalMatRight x) = Submodule.span K {A₀ *ᵥ x, A₁ *ᵥ x} := by rw [Submodule.map_span, Set.image_pair]; rfl
    rw [hsp]
    by_cases hx0 : x = 0
    · subst hx0; have hbot : Submodule.span K {A₀ *ᵥ (0 : Fin 3 → K), A₁ *ᵥ 0} = ⊥ := by simp
      rw [hbot, finrank_bot]; omega
    · by_cases h0 : A₀ *ᵥ x = 0
      · rw [h0, show ({(0 : Fin 3 → K), A₁ *ᵥ x} : Set (Fin 3 → K)) = insert 0 {A₁ *ᵥ x} from rfl, Submodule.span_insert_zero]; exact finrank_span_singleton_le1 _
      · have hex : ∃ c : K, A₁ *ᵥ x = c • (A₀ *ᵥ x) := by
          by_contra hc; push Not at hc
          exact hbad (∑ k : Fin 3, x k • hvec k) (hnot_col x hx0)
            (by rw [← hAmul U₀ x, ← hAmul U₁ x]; exact li_two_of_not_smul h0 hc)
        rcases hex with ⟨c, hc⟩
        have hle : Submodule.span K {A₀ *ᵥ x, A₁ *ᵥ x} ≤ Submodule.span K {A₀ *ᵥ x} :=
          Submodule.span_le.mpr (Set.pair_subset (Submodule.subset_span rfl)
            (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl)))
        exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le1 _)
  by_cases hdim2 : 2 ≤ finrank K (Submodule.span K {A₀, A₁})
  · obtain ⟨u, _, hfact⟩ := rank_one_rigidity_general (Submodule.span K {A₀, A₁}) hdim2 hdep_all; obtain ⟨w₀, hw₀⟩ := hfact A₀ (Submodule.subset_span (Or.inl rfl))
    obtain ⟨w₁, hw₁⟩ := hfact A₁ (Submodule.subset_span (Or.inr rfl)); obtain ⟨x, hxne, hwx⟩ := exists_ker_ne_zero (by omega : 2 < 3) ![w₀, w₁]
    have hU0x : U₀ *ᵥ (∑ k : Fin 3, x k • hvec k) = 0 := by
      rw [← hAmul U₀ x]; change A₀ *ᵥ x = 0; rw [hw₀]; ext i; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
      rw [show ∑ j : Fin 3, u i * w₀ j * x j = u i * dotProduct w₀ x by simp [dotProduct, Finset.mul_sum, mul_assoc],
        show dotProduct w₀ x = 0 from hwx 0, mul_zero]
    have hU1x : U₁ *ᵥ (∑ k : Fin 3, x k • hvec k) = 0 := by
      rw [← hAmul U₁ x]; change A₁ *ᵥ x = 0; rw [hw₁]; ext i; simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.zero_apply]
      rw [show ∑ j : Fin 3, u i * w₁ j * x j = u i * dotProduct w₁ x by simp [dotProduct, Finset.mul_sum, mul_assoc],
        show dotProduct w₁ x = 0 from hwx 1, mul_zero]
    exact hbad (n₁ + ∑ k : Fin 3, x k • hvec k) (hnot_col_add x hxne)
      (by simpa [Matrix.mulVec_add, hU0x, hU1x] using hli1)
  · have hdepA : ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧ c₀ • A₀ + c₁ • A₁ = 0 := by
      by_contra hliA; push Not at hliA
      have hli : LinearIndependent K ![A₀, A₁] := by
        rw [Fintype.linearIndependent_iff]; intro g hg; by_contra hne; push Not at hne; rcases hne with ⟨i, hi⟩; exact hliA (g 0) (g 1) (by fin_cases i; exact Or.inl hi; exact Or.inr hi) (by simpa [Fin.sum_univ_two] using hg)
      have hfr := finrank_span_eq_card hli
      have hrg : Set.range ![A₀, A₁] = {A₀, A₁} := by
        ext M; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm),
               fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
      rw [hrg] at hfr; simp at hfr; omega
    obtain ⟨c₀, c₁, hcne, hcA⟩ := hdepA; let M' : Matrix (Fin 3) (Fin 4) K := c₀ • U₀ + c₁ • U₁; let M'' : Matrix (Fin 3) (Fin 4) K := if c₀ ≠ 0 then U₁ else U₀
    have hM'_H : ∀ x : Fin 3 → K, M' *ᵥ (∑ k : Fin 3, x k • hvec k) = 0 := fun x => by
      simp only [M', Matrix.add_mulVec, Matrix.smul_mulVec, ← hAmul U₀ x, ← hAmul U₁ x]; change c₀ • (A₀ *ᵥ x) + c₁ • (A₁ *ᵥ x) = 0; rw [← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← Matrix.add_mulVec, hcA, Matrix.zero_mulVec]
    have hliM : LinearIndependent K ![M' *ᵥ n₁, M'' *ᵥ n₁] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      by_cases hc0 : c₀ ≠ 0
      · have hEq : (g 0 * c₀) • (U₀ *ᵥ n₁) + (g 0 * c₁ + g 1) • (U₁ *ᵥ n₁) = 0 := by
          dsimp only [M', M''] at hg; split_ifs at hg; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul] at hg; rw [add_smul]; convert hg using 1; abel
        have hcoef := Fintype.linearIndependent_iff.mp hli1 ![g 0 * c₀, g 0 * c₁ + g 1] (by simpa using hEq)
        have hg0 : g 0 = 0 := (mul_eq_zero.mp (by simpa using hcoef 0)).resolve_right hc0; have hg1 : g 1 = 0 := by have h := hcoef 1; simp [hg0] at h; exact h
        intro i; fin_cases i <;> assumption
      · push Not at hc0; have hc1 : c₁ ≠ 0 := hcne.resolve_left (not_not.mpr hc0)
        have hEq : g 1 • (U₀ *ᵥ n₁) + (g 0 * c₁) • (U₁ *ᵥ n₁) = 0 := by simp only [M', M'', hc0, ne_eq, not_true_eq_false, ↓reduceIte] at hg; simp only [zero_smul, zero_add, Matrix.smul_mulVec, smul_smul] at hg; rw [add_comm]; exact hg
        have hcoef := Fintype.linearIndependent_iff.mp hli1 ![g 1, g 0 * c₁] (by simpa using hEq); have hg1 : g 1 = 0 := by simpa using hcoef 0
        have hg0 : g 0 = 0 := (mul_eq_zero.mp (by simpa using hcoef 1)).resolve_right hc1; intro i; fin_cases i <;> assumption
    have hM'n1_ne : M' *ᵥ n₁ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hliM ![1, 0] (by simp [h0]) 0)
    have hcomb_bad : ∀ x : Fin 3 → K, x ≠ 0 → ∃ t : K, M'' *ᵥ (n₁ + ∑ k : Fin 3, x k • hvec k) = t • (M' *ᵥ n₁) := fun x hx => by
      let v := n₁ + ∑ k : Fin 3, x k • hvec k; have hM'v : M' *ᵥ v = M' *ᵥ n₁ := by simp only [v, Matrix.mulVec_add, hM'_H x, add_zero]
      by_contra hnot; push Not at hnot; apply hbad v (hnot_col_add x hx); have hliMv : LinearIndependent K ![M' *ᵥ v, M'' *ᵥ v] := hM'v ▸ li_two_of_not_smul hM'n1_ne hnot
      rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      by_cases hc0 : c₀ ≠ 0
      · have hab : (c₀⁻¹ * g 0) • (M' *ᵥ v) + (g 1 - c₀⁻¹ * g 0 * c₁) • (M'' *ᵥ v) = 0 := by
          dsimp only [M', M'']; split_ifs; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul, sub_smul]; have h1 : c₀⁻¹ * g 0 * c₀ = g 0 := by field_simp [hc0]
          have h2 : (c₀⁻¹ * g 0 * c₀) • (U₀ *ᵥ v) + (c₀⁻¹ * g 0 * c₁) • (U₁ *ᵥ v) + (g 1 • (U₁ *ᵥ v) - (c₀⁻¹ * g 0 * c₁) • (U₁ *ᵥ v)) = g 0 • (U₀ *ᵥ v) + g 1 • (U₁ *ᵥ v) := by rw [h1]; abel
          rw [h2, hg]
        have hcf := Fintype.linearIndependent_iff.mp hliMv ![c₀⁻¹ * g 0, g 1 - c₀⁻¹ * g 0 * c₁] (by simpa using hab)
        have hg0 : g 0 = 0 := (mul_eq_zero.mp (by simpa using hcf 0)).resolve_left (inv_ne_zero hc0); have hg1 : g 1 = 0 := by have h := hcf 1; simp [hg0] at h; exact h
        intro i; fin_cases i <;> assumption
      · push Not at hc0; have hc1 : c₁ ≠ 0 := hcne.resolve_left (not_not.mpr hc0)
        have hab : (c₁⁻¹ * g 1) • (M' *ᵥ v) + g 0 • (M'' *ᵥ v) = 0 := by
          simp only [M', M'', hc0, ne_eq, not_true_eq_false, ↓reduceIte]; simp only [zero_smul, zero_add, Matrix.smul_mulVec, smul_smul]; rw [show c₁⁻¹ * g 1 * c₁ = g 1 by field_simp [hc1], add_comm]; exact hg
        have hcf := Fintype.linearIndependent_iff.mp hliMv ![c₁⁻¹ * g 1, g 0] (by simpa using hab); have hg1 : g 1 = 0 := (mul_eq_zero.mp (by simpa using hcf 0)).resolve_left (inv_ne_zero hc1); have hg0 : g 0 = 0 := by simpa using hcf 1
        intro i; fin_cases i <;> assumption
    obtain ⟨t₁, ht₁⟩ := hcomb_bad ![1, 0, 0] (fun h => one_ne_zero (congrFun h 0)); obtain ⟨t₂, ht₂⟩ := hcomb_bad ![0, 1, 0] (fun h => one_ne_zero (congrFun h 1)); obtain ⟨t₃, ht₃⟩ := hcomb_bad ![1, 1, 0] (fun h => one_ne_zero (congrFun h 0))
    have hsum_v : M'' *ᵥ n₁ = (t₁ + t₂ - t₃) • (M' *ᵥ n₁) := by
      have hs : (∑ k : Fin 3, (![1, 1, 0] : Fin 3 → K) k • hvec k) =
          (∑ k : Fin 3, (![1, 0, 0] : Fin 3 → K) k • hvec k) + (∑ k : Fin 3, (![0, 1, 0] : Fin 3 → K) k • hvec k) := by
        simp [Fin.sum_univ_three]
      rw [Matrix.mulVec_add] at ht₁ ht₂ ht₃; rw [hs, Matrix.mulVec_add] at ht₃
      have hsub := congrArg₂ (· - ·) (congrArg₂ (· + ·) ht₁ ht₂) ht₃
      have hL : (M'' *ᵥ n₁ + M'' *ᵥ ∑ k : Fin 3, (![1, 0, 0] : Fin 3 → K) k • hvec k) +
          (M'' *ᵥ n₁ + M'' *ᵥ ∑ k : Fin 3, (![0, 1, 0] : Fin 3 → K) k • hvec k) -
          (M'' *ᵥ n₁ + (M'' *ᵥ ∑ k : Fin 3, (![1, 0, 0] : Fin 3 → K) k • hvec k +
            M'' *ᵥ ∑ k : Fin 3, (![0, 1, 0] : Fin 3 → K) k • hvec k)) = M'' *ᵥ n₁ := by abel
      rw [hL, show t₁ • (M' *ᵥ n₁) + t₂ • (M' *ᵥ n₁) - t₃ • (M' *ᵥ n₁) = (t₁ + t₂ - t₃) • (M' *ᵥ n₁) by rw [sub_smul, add_smul]] at hsub; exact hsub
    exact neg_ne_zero.mpr one_ne_zero (Fintype.linearIndependent_iff.mp hliM ![t₁ + t₂ - t₃, -1] (by simp [hsum_v]) 1)

/-! ### 4.3 One-Row Codim-3 Surjectivity (`K^4 × K^4` + `3 × 4` Schur Extension) -/

private lemma nondeg_realize_22 {K : Type*} [Field K]
    (A₁ A₂ : Submodule K (Fin 4 → K)) (hdim₁ : 2 ≤ finrank K A₁)
    (hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0) (M : Matrix (Fin 2) (Fin 2) K) :
    ∃ (x y : Fin 2 → (Fin 4 → K)), (∀ i, x i ∈ A₁) ∧ (∀ j, y j ∈ A₂) ∧ ∀ i j, dotProduct (x i) (y j) = M i j := by
  classical
  let b₁ := Module.finBasis K A₁; let x : Fin 2 → (Fin 4 → K) := fun i => (b₁ ⟨i.1, by omega⟩).1; have hx_mem : ∀ i, x i ∈ A₁ := fun i => (b₁ ⟨i.1, by omega⟩).2
  have hx_li : LinearIndependent K x := by
    have hsub := b₁.linearIndependent.comp (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin (finrank K A₁)))
      (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
    rw [Fintype.linearIndependent_iff] at hsub ⊢; intro g hg; exact hsub g (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg))
  let φ : A₂ →ₗ[K] (Fin 2 → K) := (dotLin x).comp A₂.subtype
  have hφ_surj : Function.Surjective φ := by
    by_contra hns
    have hlt : finrank K (LinearMap.range φ) < 2 := by
      have hle : finrank K (LinearMap.range φ) ≤ 2 := (Submodule.finrank_le _).trans (by simp); by_contra hge; exact hns (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)))
    have ⟨c, hcne, hcorth⟩ : ∃ c : Fin 2 → K, c ≠ 0 ∧ ∀ w ∈ A₂, c 0 * dotProduct (x 0) w + c 1 * dotProduct (x 1) w = 0 := by
      by_cases hbot : LinearMap.range φ = ⊥
      · refine ⟨![1, 0], fun h0 => one_ne_zero (congrFun h0 0), fun w hw => ?_⟩
        have h0 : φ ⟨w, hw⟩ = 0 := (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self φ ⟨w, hw⟩); have h00 : dotProduct (x 0) w = 0 := congrFun h0 0; simp [h00]
      · obtain ⟨u, huR, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hEq := (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huR))
          (by rw [finrank_span_singleton hune]; omega)).symm
        refine ⟨![-u 1, u 0], fun h0 => hune (funext fun i => by
            fin_cases i
            · exact congrFun h0 1
            · exact neg_eq_zero.mp (congrFun h0 0)), fun w hw => ?_⟩
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hEq ▸ LinearMap.mem_range_self φ ⟨w, hw⟩); have h0 : a * u 0 = dotProduct (x 0) w := congrFun ha 0
        have h1 : a * u 1 = dotProduct (x 1) w := congrFun ha 1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← h0, ← h1]; ring
    have hv0 : c 0 • x 0 + c 1 • x 1 = 0 := hnd _ (A₁.add_mem (A₁.smul_mem _ (hx_mem 0)) (A₁.smul_mem _ (hx_mem 1))) fun w hw => by rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; exact hcorth w hw
    exact hcne (funext (Fintype.linearIndependent_iff.mp hx_li c (by simpa [Fin.sum_univ_two] using hv0)))
  choose y hy using fun j : Fin 2 => hφ_surj (fun i => M i j); exact ⟨x, fun j => (y j).1, hx_mem, fun j => (y j).2, fun i j => congrFun (hy j) i⟩

private lemma schur_extend_34 {K : Type*} [Field K]
    (x₀ y₀ : Fin 4 → K) (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0)
    (T : Matrix (Fin 3) (Fin 3) K) (h00 : dotProduct x₀ y₀ = T 0 0) :
    ∃ X Y : Matrix (Fin 3) (Fin 4) K, X 0 = x₀ ∧ Y 0 = y₀ ∧ X * Yᵀ = T := by
  classical
  have hperp_orth : ∀ (v : Fin 4 → K) (S : Submodule K (Fin 4 → K)),
      (∀ w : Fin 4 → K, (∀ s ∈ S, dotProduct s w = 0) → dotProduct v w = 0) → v ∈ S := fun v S hv => by
    by_contra hnot; let bS := Module.finBasis K S
    have hli : LinearIndependent K (Fin.cons v (fun i => (bS i).1)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_succ] at hg; simp only [Fin.cons_zero, Fin.cons_succ] at hg
      have hg0 : g 0 = 0 := by
        by_contra hne; apply hnot
        have h := congrArg ((g 0)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hg)
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]; exact S.smul_mem _ (S.neg_mem (S.sum_mem fun i _ => S.smul_mem _ (bS i).2))
      rw [hg0, zero_smul, zero_add] at hg
      exact Fin.cases hg0 (Fintype.linearIndependent_iff.mp bS.linearIndependent (fun i => g i.succ)
        (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact hg)))
    obtain ⟨w, hw⟩ := dot_surj_of_li _ hli (Pi.single 0 1)
    have hSw : ∀ s ∈ S, dotProduct s w = 0 := fun s hs => by
      have hs_eq : s = ∑ i, bS.repr ⟨s, hs⟩ i • (bS i).1 := by have h := congrArg Subtype.val (bS.sum_repr ⟨s, hs⟩); rw [Submodule.coe_sum] at h; exact h.symm
      rw [hs_eq, sum_dotProduct]; exact Finset.sum_eq_zero fun i _ => by rw [smul_dotProduct, smul_eq_mul]; have hi := hw i.succ; simp at hi; rw [hi, mul_zero]
    exact one_ne_zero ((show dotProduct v w = 1 by simpa using hw 0).symm.trans (hv w hSw))
  by_cases ht : T 0 0 ≠ 0
  · let A₁ := LinearMap.ker (dotLin ![y₀]); let A₂ := LinearMap.ker (dotLin ![x₀])
    have hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0 := fun v hv1 hv2 => by
      have hv_span := hperp_orth v (Submodule.span K {x₀}) fun w hw =>
        hv2 w (funext fun i => by fin_cases i; exact hw x₀ (Submodule.subset_span rfl))
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv_span; have hcy : c * T 0 0 = 0 := by have h : dotProduct y₀ (c • x₀) = 0 := congrFun hv1 0; rwa [dotProduct_comm, smul_dotProduct, smul_eq_mul, h00] at h
      rw [(mul_eq_zero.mp hcy).resolve_right ht, zero_smul]
    let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => T i.succ j.succ - T i.succ 0 * T 0 j.succ * (T 0 0)⁻¹
    obtain ⟨u, v, hu, hv, huv⟩ := nondeg_realize_22 A₁ A₂
      (by change 2 ≤ finrank K (LinearMap.ker (dotLin ![y₀])); have h := dotLin_ker_finrank_ge ![y₀]; simp at h; omega) hnd M
    refine ⟨Matrix.of (Fin.cases x₀ fun i => (T i.succ 0 * (T 0 0)⁻¹) • x₀ + u i),
      Matrix.of (Fin.cases y₀ fun j => (T 0 j.succ * (T 0 0)⁻¹) • y₀ + v j), rfl, rfl, Matrix.ext fun i j => ?_⟩
    change dotProduct _ _ = T i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · exact h00
    · change dotProduct x₀ ((T 0 j'.succ * (T 0 0)⁻¹) • y₀ + v j') = T 0 j'.succ; have hvj : dotProduct x₀ (v j') = 0 := congrFun (hv j') 0; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, h00, hvj, add_zero]; field_simp [ht]
    · change dotProduct ((T i'.succ 0 * (T 0 0)⁻¹) • x₀ + u i') y₀ = T i'.succ 0; have hui : dotProduct (u i') y₀ = 0 := by rw [dotProduct_comm]; exact congrFun (hu i') 0
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, h00, hui, add_zero]; field_simp [ht]
    · change dotProduct ((T i'.succ 0 * (T 0 0)⁻¹) • x₀ + u i') ((T 0 j'.succ * (T 0 0)⁻¹) • y₀ + v j') = T i'.succ j'.succ; have hui : dotProduct (u i') y₀ = 0 := by rw [dotProduct_comm]; exact congrFun (hu i') 0
      have hvj : dotProduct x₀ (v j') = 0 := congrFun (hv j') 0
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        h00, hui, hvj, huv i' j']
      simp only [M, Matrix.of_apply, mul_zero, zero_add, add_zero]; field_simp [ht]; ring
  · push Not at ht; have hxy0 : dotProduct x₀ y₀ = 0 := h00.trans ht; obtain ⟨ex0, hex0⟩ := dot_surj_of_li ![y₀] (li_singleton hy₀) ![1]
    obtain ⟨ey, hey⟩ := dot_surj_of_li ![x₀] (li_singleton hx₀) ![1]; have hex0' : dotProduct ex0 y₀ = 1 := by rw [dotProduct_comm]; simpa using hex0 0
    have hey' : dotProduct x₀ ey = 1 := by simpa using hey 0
    let ex : Fin 4 → K := ex0 - dotProduct ex0 ey • x₀; have hex_y0 : dotProduct ex y₀ = 1 := by simp only [ex, sub_dotProduct, smul_dotProduct, smul_eq_mul, hex0', hxy0, mul_zero, sub_zero]
    have hex_ey : dotProduct ex ey = 0 := by simp only [ex, sub_dotProduct, smul_dotProduct, smul_eq_mul, hey', mul_one, sub_self]
    let A₁ := LinearMap.ker (dotLin ![y₀, ey]); let A₂ := LinearMap.ker (dotLin ![x₀, ex])
    have hnd : ∀ v ∈ A₁, (∀ w ∈ A₂, dotProduct v w = 0) → v = 0 := fun v hv1 hv2 => by
      have hv_span := hperp_orth v (Submodule.span K {x₀, ex}) fun w hw =>
        hv2 w (funext fun i => by fin_cases i; exact hw x₀ (Submodule.subset_span (Or.inl rfl)); exact hw ex (Submodule.subset_span (Or.inr rfl)))
      rcases Submodule.mem_span_pair.mp hv_span with ⟨c₁, c₂, rfl⟩; have h1 : dotProduct (c₁ • x₀ + c₂ • ex) y₀ = 0 := by rw [dotProduct_comm]; exact congrFun hv1 0
      have h2 : dotProduct (c₁ • x₀ + c₂ • ex) ey = 0 := by rw [dotProduct_comm]; exact congrFun hv1 1
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hxy0, hex_y0, mul_zero, zero_add, mul_one] at h1
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hey', hex_ey, mul_one, mul_zero, add_zero] at h2; rw [h1, h2, zero_smul, zero_smul, add_zero]
    obtain ⟨u, v, hu, hv, huv⟩ := nondeg_realize_22 A₁ A₂
      (by change 2 ≤ finrank K (LinearMap.ker (dotLin ![y₀, ey])); have h := dotLin_ker_finrank_ge ![y₀, ey]; simp at h; omega) hnd
      (Matrix.of fun i j => T i.succ j.succ)
    refine ⟨Matrix.of (Fin.cases x₀ fun i => T i.succ 0 • ex + u i),
      Matrix.of (Fin.cases y₀ fun j => T 0 j.succ • ey + v j), rfl, rfl, Matrix.ext fun i j => ?_⟩
    change dotProduct _ _ = T i j; refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · exact h00
    · change dotProduct x₀ (T 0 j'.succ • ey + v j') = T 0 j'.succ; rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hey', mul_one, show dotProduct x₀ (v j') = 0 from congrFun (hv j') 0, add_zero]
    · change dotProduct (T i'.succ 0 • ex + u i') y₀ = T i'.succ 0
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hex_y0, mul_one,
        show dotProduct (u i') y₀ = 0 by rw [dotProduct_comm]; exact congrFun (hu i') 0, add_zero]
    · change dotProduct (T i'.succ 0 • ex + u i') (T 0 j'.succ • ey + v j') = T i'.succ j'.succ
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hex_ey,
        show dotProduct (u i') ey = 0 by rw [dotProduct_comm]; exact congrFun (hu i') 1,
        show dotProduct ex (v j') = 0 from congrFun (hv j') 1, huv i' j']; simp

/-- Every codim-3 affine sheet in `K^4 × K^4` hits every `t ∈ K` with nonzero `(x, y)` (for EVERY field `K`). -/
private lemma codim3_k4_hits_nonzero {K : Type*} [Field K]
    (a b : Fin 3 → (Fin 4 → K)) (c : Fin 3 → K)
    (hli : LinearIndependent K (fun r : Fin 3 => (a r, b r))) (t : K) :
    ∃ x y : Fin 4 → K, x ≠ 0 ∧ y ≠ 0 ∧ dotProduct x y = t ∧
      ∀ r : Fin 3, dotProduct (a r) x + dotProduct (b r) y = c r := by
  classical
  have hshift_nz : ∀ {k : ℕ} (_ : k < 4) (v : Fin k → (Fin 4 → K)) (y₀ : Fin 4 → K),
      ∃ y : Fin 4 → K, y ≠ 0 ∧ ∀ r, dotProduct (v r) y = dotProduct (v r) y₀ := fun {k} hk v y₀ => by
    obtain ⟨w, hne, hker⟩ := exists_ker_ne_zero hk v
    by_cases h0 : y₀ = 0
    · exact ⟨w, hne, fun r => by rw [h0, dotProduct_zero, hker r]⟩
    · exact ⟨y₀, h0, fun _ => rfl⟩
  have hle2 : ∀ (a b : Fin 3 → (Fin 4 → K)) (c : Fin 3 → K),
      LinearIndependent K (fun r : Fin 3 => (a r, b r)) → ¬ LinearIndependent K b →
      ∃ x y : Fin 4 → K, x ≠ 0 ∧ y ≠ 0 ∧ dotProduct x y = t ∧
        ∀ r : Fin 3, dotProduct (a r) x + dotProduct (b r) y = c r := by
    intro a b c hli hnd
    by_cases hb0 : ∀ r : Fin 3, b r = 0
    · have ha_li : LinearIndependent K a := by
        rw [Fintype.linearIndependent_iff]; intro g hg; exact Fintype.linearIndependent_iff.mp hli g (Prod.ext hg (by simp [Prod.snd_sum, hb0]))
      obtain ⟨x₀, hx₀⟩ := dot_surj_of_li a ha_li c; obtain ⟨x, hx_ne, hax⟩ := hshift_nz (by omega) a x₀; obtain ⟨y₀, hy₀⟩ := dot_surj_of_li ![x] (li_singleton hx_ne) ![t]; obtain ⟨y, hy_ne, hyx⟩ := hshift_nz (by omega) ![x] y₀
      have hxy : dotProduct x y = t := (by simpa using hyx 0 : dotProduct x y = dotProduct x y₀).trans (by simpa using hy₀ 0); exact ⟨x, y, hx_ne, hy_ne, hxy, fun r => by rw [hax r, hx₀ r, hb0 r, zero_dotProduct, add_zero]⟩
    · push Not at hb0
      by_cases hex2 : ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![b r₀, b r₁]
      · obtain ⟨r₀, r₁, hr01, hbr01⟩ := hex2; obtain ⟨r₂, hr20, hr21, hcov3⟩ := fin3_third hr01
        have ⟨α₀, α₁, hbr2⟩ : ∃ α₀ α₁ : K, b r₂ = α₀ • b r₀ + α₁ • b r₁ := by
          by_contra hnot; apply hnd; rw [Fintype.linearIndependent_iff]; intro g hg; have h3 : g r₀ • b r₀ + g r₁ • b r₁ + g r₂ • b r₂ = 0 := by rw [← fin3_sum_split hr01 hr20 hr21 hcov3 (fun r => g r • b r)]; exact hg
          by_cases hg2 : g r₂ = 0
          · rw [hg2, zero_smul, add_zero] at h3; have hc := Fintype.linearIndependent_iff.mp hbr01 ![g r₀, g r₁] (by simpa using h3); intro r; rcases hcov3 r with h | h | h
            · rw [h]; simpa using hc 0
            · rw [h]; simpa using hc 1
            · rw [h]; exact hg2
          · exfalso; refine hnot ⟨-(g r₂)⁻¹ * g r₀, -(g r₂)⁻¹ * g r₁, ?_⟩
            have h := congrArg ((g r₂)⁻¹ • ·) (eq_neg_of_add_eq_zero_right h3)
            rw [smul_smul, inv_mul_cancel₀ hg2, one_smul, smul_neg, smul_add, smul_smul, smul_smul] at h; rw [h]; simp [neg_mul]; abel
        let a'2 := a r₂ - α₀ • a r₀ - α₁ • a r₁; let c'2 := c r₂ - α₀ * c r₀ - α₁ * c r₁
        have ha'2_ne : a'2 ≠ 0 := fun h0 => by
          let g : Fin 3 → K := fun r => if r = r₂ then 1 else if r = r₀ then -α₀ else -α₁
          have hg0 : ∑ r : Fin 3, g r • (a r, b r) = 0 := by
            rw [fin3_sum_split hr01 hr20 hr21 hcov3]; simp only [g, hr20.symm, hr21.symm, hr01.symm, ↓reduceIte, one_smul, neg_smul]; apply Prod.ext
            · change -(α₀ • a r₀) + -(α₁ • a r₁) + a r₂ = 0; rw [← h0]; simp only [a'2]; abel
            · change -(α₀ • b r₀) + -(α₁ • b r₁) + b r₂ = 0; rw [hbr2]; abel
          have := Fintype.linearIndependent_iff.mp hli g hg0 r₂; simp [g] at this
        obtain ⟨x₀, hx₀⟩ := dot_surj_of_li ![a'2] (li_singleton ha'2_ne) ![c'2]
        have hS_dim : finrank K (Submodule.span K {b r₀, b r₁}) ≤ 2 := by
          rw [show Submodule.span K {b r₀, b r₁} = Submodule.span K (Set.range ![b r₀, b r₁]) by
            congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
              Matrix.cons_val_zero, Matrix.cons_val_one]; tauto,
            finrank_span_eq_card hbr01]; simp
        have ⟨v, hvH, hv_not⟩ : ∃ v ∈ LinearMap.ker (dotLin ![a'2]), v ∉ Submodule.span K {b r₀, b r₁} := by
          by_contra hsub; push Not at hsub; have h1 := dotLin_ker_finrank_ge ![a'2]; simp at h1; have h2 := Submodule.finrank_mono (show LinearMap.ker (dotLin ![a'2]) ≤ _ from hsub); omega
        let x := if x₀ ∈ Submodule.span K {b r₀, b r₁} then x₀ + v else x₀
        have hx_not : x ∉ Submodule.span K {b r₀, b r₁} := by
          dsimp only [x]; split_ifs with h
          · exact fun ha => hv_not (by simpa using Submodule.sub_mem _ ha h)
          · exact h
        have hx_eq : dotProduct a'2 x = c'2 := by
          dsimp only [x]; split_ifs
          · rw [dotProduct_add, show dotProduct a'2 x₀ = c'2 by simpa using hx₀ 0, show dotProduct a'2 v = 0 from congrFun hvH 0, add_zero]
          · simpa using hx₀ 0
        have hli3 : LinearIndependent K ![b r₀, b r₁, x] := by
          rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
          have hg2 : g 2 = 0 := by
            by_contra hne; apply hx_not
            have h := congrArg ((g 2)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]
            exact (Submodule.span K _).smul_mem _ ((Submodule.span K _).neg_mem ((Submodule.span K _).add_mem
              ((Submodule.span K _).smul_mem _ (Submodule.subset_span (Or.inl rfl)))
              ((Submodule.span K _).smul_mem _ (Submodule.subset_span (Or.inr rfl)))))
          rw [hg2, zero_smul, add_zero] at hg; have hc := Fintype.linearIndependent_iff.mp hbr01 ![g 0, g 1] (by simpa using hg); intro i; fin_cases i
          · simpa using hc 0
          · simpa using hc 1
          · exact hg2
        obtain ⟨y₀, hy₀⟩ := dot_surj_of_li ![b r₀, b r₁, x] hli3 ![c r₀ - dotProduct (a r₀) x, c r₁ - dotProduct (a r₁) x, t]; obtain ⟨y, hy_ne, hy_eq⟩ := hshift_nz (by omega) ![b r₀, b r₁, x] y₀
        have hy_r0 : dotProduct (b r₀) y = c r₀ - dotProduct (a r₀) x := (by simpa using hy_eq 0 : dotProduct (b r₀) y = dotProduct (b r₀) y₀).trans (by simpa using hy₀ 0)
        have hy_r1 : dotProduct (b r₁) y = c r₁ - dotProduct (a r₁) x := (by simpa using hy_eq 1 : dotProduct (b r₁) y = dotProduct (b r₁) y₀).trans (by simpa using hy₀ 1)
        have hxy : dotProduct x y = t := (by simpa using hy_eq 2 : dotProduct x y = dotProduct x y₀).trans (by simpa using hy₀ 2); refine ⟨x, y, fun h0 => hx_not (h0 ▸ Submodule.zero_mem _), hy_ne, hxy, fun r => ?_⟩
        rcases hcov3 r with h | h | h
        · rw [h, hy_r0]; ring
        · rw [h, hy_r1]; ring
        · rw [h, hbr2, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hy_r0, hy_r1]
          have h2 : dotProduct (a r₂) x = c'2 + α₀ * dotProduct (a r₀) x + α₁ * dotProduct (a r₁) x := by simp only [a'2, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hx_eq; linear_combination hx_eq
          rw [h2]; simp only [c'2]; ring
      · obtain ⟨r₀, hbr0⟩ := hb0; obtain ⟨r₁, r₂, hr10, hr20, hr12, hcov3⟩ := fin3_other2 r₀
        have hmult : ∀ r : Fin 3, r ≠ r₀ → ∃ α : K, b r = α • b r₀ := fun r hrr0 => by by_contra hnot; push Not at hnot; exact hex2 ⟨r₀, r, hrr0.symm, li_two_of_not_smul hbr0 hnot⟩
        obtain ⟨α₁, hbr1⟩ := hmult r₁ hr10; obtain ⟨α₂, hbr2⟩ := hmult r₂ hr20; let a'1 := a r₁ - α₁ • a r₀; let c'1 := c r₁ - α₁ * c r₀; let a'2 := a r₂ - α₂ • a r₀; let c'2 := c r₂ - α₂ * c r₀
        have ha12_li : LinearIndependent K ![a'1, a'2] := by
          rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg; let h : Fin 3 → K := fun r => if r = r₁ then g 0 else if r = r₂ then g 1 else -(g 0 * α₁ + g 1 * α₂)
          have hh0 : ∑ r : Fin 3, h r • (a r, b r) = 0 := by
            rw [fin3_sum_split hr10.symm hr20 hr12.symm hcov3]; simp only [h, hr10.symm, hr20.symm, hr12.symm, ↓reduceIte]; apply Prod.ext
            · change (-(g 0 * α₁ + g 1 * α₂)) • a r₀ + g 0 • a r₁ + g 1 • a r₂ = 0; simp only [a'1, a'2, smul_sub, smul_smul] at hg; rw [neg_smul, add_smul, neg_add, ← hg]; abel
            · change (-(g 0 * α₁ + g 1 * α₂)) • b r₀ + g 0 • b r₁ + g 1 • b r₂ = 0; rw [hbr1, hbr2, smul_smul, smul_smul, neg_smul, add_smul, neg_add]; abel
          have hhi := Fintype.linearIndependent_iff.mp hli h hh0; intro i; fin_cases i
          · simpa [h] using hhi r₁
          · simpa [h, hr12.symm] using hhi r₂
        obtain ⟨x₀, hx₀⟩ := dot_surj_of_li ![a'1, a'2] ha12_li ![c'1, c'2]
        have ⟨v, hvH, hv_not⟩ : ∃ v ∈ LinearMap.ker (dotLin ![a'1, a'2]), v ∉ Submodule.span K {b r₀} := by
          by_contra hsub; push Not at hsub; have h1 := dotLin_ker_finrank_ge ![a'1, a'2]; simp at h1; have h2 := (Submodule.finrank_mono (show LinearMap.ker (dotLin ![a'1, a'2]) ≤ _ from hsub)).trans (finrank_span_singleton_le1 _); omega
        let x := if x₀ ∈ Submodule.span K {b r₀} then x₀ + v else x₀
        have hx_not : x ∉ Submodule.span K {b r₀} := by
          dsimp only [x]; split_ifs with h
          · exact fun ha => hv_not (by simpa using Submodule.sub_mem _ ha h)
          · exact h
        have hx1 : dotProduct a'1 x = c'1 := by
          dsimp only [x]; split_ifs
          · rw [dotProduct_add, show dotProduct a'1 x₀ = c'1 by simpa using hx₀ 0, show dotProduct a'1 v = 0 from congrFun hvH 0, add_zero]
          · simpa using hx₀ 0
        have hx2 : dotProduct a'2 x = c'2 := by
          dsimp only [x]; split_ifs
          · rw [dotProduct_add, show dotProduct a'2 x₀ = c'2 by simpa using hx₀ 1, show dotProduct a'2 v = 0 from congrFun hvH 1, add_zero]
          · simpa using hx₀ 1
        have hli2 : LinearIndependent K ![b r₀, x] := li_two_of_not_smul hbr0 (fun α h => hx_not (h ▸ Submodule.smul_mem _ α (Submodule.subset_span rfl)))
        obtain ⟨y₀, hy₀⟩ := dot_surj_of_li ![b r₀, x] hli2 ![c r₀ - dotProduct (a r₀) x, t]; obtain ⟨y, hy_ne, hy_eq⟩ := hshift_nz (by omega) ![b r₀, x] y₀
        have hy_r0 : dotProduct (b r₀) y = c r₀ - dotProduct (a r₀) x := (by simpa using hy_eq 0 : dotProduct (b r₀) y = dotProduct (b r₀) y₀).trans (by simpa using hy₀ 0)
        have hxy : dotProduct x y = t := (by simpa using hy_eq 1 : dotProduct x y = dotProduct x y₀).trans (by simpa using hy₀ 1); refine ⟨x, y, fun h0 => hx_not (h0 ▸ Submodule.zero_mem _), hy_ne, hxy, fun r => ?_⟩
        rcases hcov3 r with h | h | h
        · rw [h, hy_r0]; ring
        · rw [h, hbr1, smul_dotProduct, smul_eq_mul, hy_r0]; have h1 : dotProduct (a r₁) x = c'1 + α₁ * dotProduct (a r₀) x := by simp only [a'1, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hx1; linear_combination hx1
          rw [h1]; simp only [c'1]; ring
        · rw [h, hbr2, smul_dotProduct, smul_eq_mul, hy_r0]; have h2 : dotProduct (a r₂) x = c'2 + α₂ * dotProduct (a r₀) x := by simp only [a'2, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hx2; linear_combination hx2
          rw [h2]; simp only [c'2]; ring
  by_cases hbli : LinearIndependent K b
  · by_cases hali : LinearIndependent K a
    · obtain ⟨u, hu⟩ : ∃ u : Fin 4 → K, u ∉ Submodule.span K (Set.range b) := by
        by_contra h; push Not at h; have h1 := finrank_span_eq_card hbli; rw [Submodule.eq_top_iff'.mpr h, finrank_top] at h1; simp at h1
      have ⟨x, hx_not, hx_good⟩ : ∃ x : Fin 4 → K, x ∉ Submodule.span K (Set.range b) ∧
          (t ≠ 0 ∨ ∃ r : Fin 3, dotProduct (a r) x ≠ c r) := by
        by_cases ht0 : t ≠ 0
        · exact ⟨u, hu, Or.inl ht0⟩
        · push Not at ht0; by_contra hall; push Not at hall; have hnm : ∀ w ∈ Submodule.span K (Set.range b), u + w ∉ Submodule.span K (Set.range b) := fun w hw ha => hu (by simpa using Submodule.sub_mem _ ha hw)
          have hker_le1 : finrank K (LinearMap.ker (dotLin a)) ≤ 1 := by
            have hrn := LinearMap.finrank_range_add_finrank_ker (dotLin a); have hsurj : Function.Surjective (dotLin a) := fun d => by obtain ⟨y, hy⟩ := dot_surj_of_li a hali d; exact ⟨y, funext hy⟩
            rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrn; simp only [Module.finrank_fin_fun] at hrn; omega
          have hbk : ∀ i : Fin 2, b ⟨i.1, by omega⟩ ∈ LinearMap.ker (dotLin a) := fun i => funext fun r => by
            have h1 := (hall (u + b ⟨i.1, by omega⟩) (hnm _ (Submodule.subset_span ⟨_, rfl⟩))).2 r; rw [dotProduct_add, (hall u hu).2 r] at h1; change dotProduct (a r) (b ⟨i.1, by omega⟩) = 0; linear_combination h1
          have hli01 : LinearIndependent K (fun i : Fin 2 => b ⟨i.1, by omega⟩) := hbli.comp _ (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
          have h2le := finrank_span_eq_card hli01 ▸ Submodule.finrank_mono
            (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hbk i) : _ ≤ LinearMap.ker (dotLin a))
          simp only [Fintype.card_fin] at h2le; omega
      have hli4 : LinearIndependent K ![b 0, b 1, b 2, x] := by
        rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg
        have hg3 : g 3 = 0 := by
          by_contra hne; apply hx_not
          have h := congrArg ((g 3)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]
          exact (Submodule.span K _).smul_mem _ ((Submodule.span K _).neg_mem ((Submodule.span K _).add_mem
            ((Submodule.span K _).add_mem ((Submodule.span K _).smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
              ((Submodule.span K _).smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
            ((Submodule.span K _).smul_mem _ (Submodule.subset_span ⟨2, rfl⟩))))
        rw [hg3, zero_smul, add_zero] at hg; have hc := Fintype.linearIndependent_iff.mp hbli ![g 0, g 1, g 2] (by simpa [Fin.sum_univ_three] using hg); intro i; fin_cases i
        · simpa using hc 0
        · simpa using hc 1
        · simpa using hc 2
        · exact hg3
      obtain ⟨y, hy⟩ := dot_surj_of_li ![b 0, b 1, b 2, x] hli4
        ![c 0 - dotProduct (a 0) x, c 1 - dotProduct (a 1) x, c 2 - dotProduct (a 2) x, t]
      have hy_r : ∀ r : Fin 3, dotProduct (b r) y = c r - dotProduct (a r) x := fun r => by
        fin_cases r <;> [simpa using hy 0; simpa using hy 1; simpa using hy 2]
      have hxy : dotProduct x y = t := by simpa using hy 3
      refine ⟨x, y, fun h0 => hx_not (h0 ▸ Submodule.zero_mem _), fun h0 => ?_, hxy, fun r => by rw [hy_r r]; ring⟩
      rcases hx_good with ht0 | ⟨r, hr⟩
      · rw [h0, dotProduct_zero] at hxy; exact ht0 hxy.symm
      · have h := hy_r r; rw [h0, dotProduct_zero] at h; exact hr (sub_eq_zero.mp h.symm).symm
    · have hli_sw : LinearIndependent K (fun r : Fin 3 => (b r, a r)) :=
        Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hli g (Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg))
      obtain ⟨y, x, hy, hx, hyx, heq⟩ := hle2 b a c hli_sw hali; exact ⟨x, y, hx, hy, by rw [dotProduct_comm]; exact hyx, fun r => by rw [add_comm]; exact heq r⟩
  · exact hle2 a b c hli hbli

/-! ### 4.4 Master Theorem `matmul_34_surjective_of_codim_le_3` & Exact `minAvoidCodim(3, 4, K) = 4` -/

private lemma matmul_34_case2_alpha {K : Type*} [Field K]
    (U V : Fin 3 → Matrix (Fin 3) (Fin 4) K) (c : Fin 3 → K) (T : Matrix (Fin 3) (Fin 3) K)
    (n : Fin 4 → K) (hli : LinearIndependent K ![U 0 *ᵥ n, U 1 *ᵥ n]) (hU2n : U 2 *ᵥ n = 0)
    (hnot_bad : ¬ (U 2 = 0 ∧ ∃ v₂ : Fin 3 → K, V 2 = Matrix.of fun i j => v₂ i * n j)) :
    ∃ X Y : Matrix (Fin 3) (Fin 4) K, X * Yᵀ = T ∧ ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r := by
  have hn_ne : n ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli ![1, 0] (by simp [h0]) 0); obtain ⟨P, hP0⟩ := exists_unit_row0 (by omega : 0 < 4) n hn_ne
  let Utilde : Fin 3 → Matrix (Fin 3) (Fin 4) K := fun r => U r * P.1ᵀ; let Vtilde : Fin 3 → Matrix (Fin 3) (Fin 4) K := fun r => V r * (P⁻¹).1
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => Utilde 2 i j.succ; let B : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => Vtilde 2 i j.succ
  have hUcol0 : ∀ r i, Utilde r i 0 = (U r *ᵥ n) i := fun r i => by simp only [Utilde, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun k _ => by rw [show P.1 0 k = n k from congrFun hP0 k]
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h0; push Not at h0; apply hnot_bad
    have hUt2 : Utilde 2 = 0 := Matrix.ext fun i j => Fin.cases (by rw [hUcol0 2 i, hU2n]; rfl)
      (fun j' => by simpa [A] using congrFun (congrFun h0.1 i) j') j
    have hU2_0 : U 2 = 0 := by
      have h := congrArg (· * ((P⁻¹).1)ᵀ) hUt2; rw [Matrix.zero_mul] at h
      dsimp only [Utilde] at h; rwa [Matrix.mul_assoc, ← Matrix.transpose_mul, P.inv_mul, Matrix.transpose_one, Matrix.mul_one] at h
    refine ⟨hU2_0, fun i => Vtilde 2 i 0, Matrix.ext fun i j => ?_⟩
    have hV2 : V 2 = Vtilde 2 * P.1 := by dsimp only [Vtilde]; rw [Matrix.mul_assoc, P.inv_mul, Matrix.mul_one]
    rw [hV2, Matrix.mul_apply, Fin.sum_univ_succ]; have htail : ∑ k : Fin 3, Vtilde 2 i k.succ * P.1 k.succ j = 0 := Finset.sum_eq_zero fun k _ => by rw [show Vtilde 2 i k.succ = 0 by simpa [B] using congrFun (congrFun h0.2 i) k, zero_mul]
    rw [htail, add_zero, show P.1 0 j = n j from congrFun hP0 j]; rfl
  obtain ⟨X3, Y3, hXY3, hdot2⟩ := matmul_33_codim1_surjective A B T hAB (c 2); let Xbase : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases 0 (fun j => X3 i j)
  let Ytilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases 0 (fun j => Y3 i j); let rhs0 := c 0 - (matDot31 (Utilde 0) Xbase + matDot31 (Vtilde 0) Ytilde)
  let rhs1 := c 1 - (matDot31 (Utilde 1) Xbase + matDot31 (Vtilde 1) Ytilde); obtain ⟨x0, hx0⟩ := dot_surj_of_li ![U 0 *ᵥ n, U 1 *ᵥ n] hli ![rhs0, rhs1]
  let Xtilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (x0 i) (fun j => X3 i j); refine ⟨Xtilde * P.1, Ytilde * ((P⁻¹).1)ᵀ, ?_, fun r => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc P.1 (P⁻¹).1, P.mul_inv, Matrix.one_mul]
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Xtilde, Ytilde,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
    exact congrFun (congrFun hXY3 i) j
  · rw [matDot31_mul_right (U r) Xtilde P.1, matDot31_mul_right (V r) Ytilde ((P⁻¹).1)ᵀ, Matrix.transpose_transpose]; change matDot31 (Utilde r) Xtilde + matDot31 (Vtilde r) Ytilde = c r
    have hsplit : matDot31 (Utilde r) Xtilde = dotProduct (U r *ᵥ n) x0 + matDot31 (Utilde r) Xbase := by
      simp only [matDot31, dotProduct, Fin.sum_univ_succ, Xtilde, Xbase, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add, hUcol0 r, Finset.sum_add_distrib]
    rw [hsplit]; fin_cases r
    · change dotProduct (U 0 *ᵥ n) x0 + matDot31 (Utilde 0) Xbase + matDot31 (Vtilde 0) Ytilde = c 0; rw [show dotProduct (U 0 *ᵥ n) x0 = rhs0 by simpa using hx0 0]; simp only [rhs0]; ring
    · change dotProduct (U 1 *ᵥ n) x0 + matDot31 (Utilde 1) Xbase + matDot31 (Vtilde 1) Ytilde = c 1; rw [show dotProduct (U 1 *ᵥ n) x0 = rhs1 by simpa using hx0 1]; simp only [rhs1]; ring
    · change dotProduct (U 2 *ᵥ n) x0 + matDot31 (Utilde 2) Xbase + matDot31 (Vtilde 2) Ytilde = c 2; rw [hU2n, zero_dotProduct, zero_add]
      have hU2_eq : matDot31 (Utilde 2) Xbase = matDot31 A X3 := by simp only [matDot31, Fin.sum_univ_succ, Xbase, A, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
      have hV2_eq : matDot31 (Vtilde 2) Ytilde = matDot31 B Y3 := by simp only [matDot31, Fin.sum_univ_succ, Ytilde, B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
      rw [hU2_eq, hV2_eq]; exact hdot2

private lemma matmul_34_case_ge2_U {K : Type*} [Field K]
    (U V : Fin 3 → Matrix (Fin 3) (Fin 4) K) (c : Fin 3 → K) (T : Matrix (Fin 3) (Fin 3) K)
    (hli : LinearIndependent K (fun r : Fin 3 => (U r, V r)))
    (hU2 : ∃ n : Fin 4 → K, ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![U r₀ *ᵥ n, U r₁ *ᵥ n]) :
    ∃ X Y : Matrix (Fin 3) (Fin 4) K, X * Yᵀ = T ∧ ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r := by
  classical
  rcases hU2 with ⟨n, r₀, r₁, hr01, hli2⟩
  by_cases h3 : LinearIndependent K (fun r : Fin 3 => U r *ᵥ n)
  · have hn_ne : n ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp h3 ![1, 0, 0] (by simp [h0]) 0)
    obtain ⟨P, hP0⟩ := exists_unit_row0 (by omega : 0 < 4) n hn_ne; let Ytilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases 0 (fun j => if i = j then 1 else 0)
    let Xbase : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases 0 (fun j => T i j); let Y := Ytilde * ((P⁻¹).1)ᵀ; let X0 := Xbase * P.1
    obtain ⟨x0, hx0⟩ := dot_surj_of_li (fun r => U r *ᵥ n) h3 (fun r => c r - (matDot31 (U r) X0 + matDot31 (V r) Y))
    refine ⟨X0 + Matrix.of fun i j => x0 i * n j, Y, ?_, fun r => by rw [matDot31_add_right, matDot31_outer_right, dotProduct_comm, hx0 r]; ring⟩
    have hX0Y : X0 * Yᵀ = T := by
      simp only [X0, Y, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc P.1 (P⁻¹).1, P.mul_inv]; rw [Matrix.one_mul]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp only [Matrix.transpose_apply, Xbase, Ytilde, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]; rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    have hYn : Y *ᵥ n = 0 := by
      rw [show Y *ᵥ n = Ytilde *ᵥ (((P⁻¹).1)ᵀ *ᵥ n) from (Matrix.mulVec_mulVec _ _ _).symm,
        row0_inv_mulVec (by omega : 0 < 4) P n hP0]
      ext i; simp [Matrix.mulVec_single, Ytilde, Function.swap]
    rw [Matrix.add_mul, hX0Y]
    have h0 : (Matrix.of fun i j => x0 i * n j) * Yᵀ = 0 := Matrix.ext fun i j => by
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply]
      rw [show ∑ k : Fin 4, x0 i * n k * Y j k = x0 i * (Y *ᵥ n) j by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc], hYn]; simp
    rw [h0, add_zero]
  · obtain ⟨r₂, hr20, hr21, hcov3⟩ := fin3_third hr01
    have ⟨α₀, α₁, hUr2⟩ : ∃ α₀ α₁ : K, U r₂ *ᵥ n = α₀ • (U r₀ *ᵥ n) + α₁ • (U r₁ *ᵥ n) := by
      by_contra hnot; apply h3; rw [Fintype.linearIndependent_iff]; intro g hg; have hsum : g r₀ • (U r₀ *ᵥ n) + g r₁ • (U r₁ *ᵥ n) + g r₂ • (U r₂ *ᵥ n) = 0 := by rw [← fin3_sum_split hr01 hr20 hr21 hcov3 (fun r => g r • (U r *ᵥ n))]; exact hg
      by_cases hg2 : g r₂ = 0
      · rw [hg2, zero_smul, add_zero] at hsum; have hc := Fintype.linearIndependent_iff.mp hli2 ![g r₀, g r₁] (by simpa using hsum); intro r; rcases hcov3 r with h | h | h
        · rw [h]; simpa using hc 0
        · rw [h]; simpa using hc 1
        · rw [h]; exact hg2
      · exfalso; refine hnot ⟨-(g r₂)⁻¹ * g r₀, -(g r₂)⁻¹ * g r₁, ?_⟩
        have h := congrArg ((g r₂)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hsum)
        rw [smul_smul, inv_mul_cancel₀ hg2, one_smul, smul_neg, smul_add, smul_smul, smul_smul] at h; rw [h]; simp [neg_mul]; abel
    let U' : Fin 3 → Matrix (Fin 3) (Fin 4) K := ![U r₀, U r₁, U r₂ - α₀ • U r₀ - α₁ • U r₁]; let V' : Fin 3 → Matrix (Fin 3) (Fin 4) K := ![V r₀, V r₁, V r₂ - α₀ • V r₀ - α₁ • V r₁]; let c' : Fin 3 → K := ![c r₀, c r₁, c r₂ - α₀ * c r₀ - α₁ * c r₁]
    have hU'2n : U' 2 *ᵥ n = 0 := by simp only [U', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.sub_mulVec, Matrix.smul_mulVec, hUr2]; abel
    have hback : ∀ X Y, (∀ r : Fin 3, matDot31 (U' r) X + matDot31 (V' r) Y = c' r) →
        ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r := fun X Y h r => by
      have h0 : matDot31 (U r₀) X + matDot31 (V r₀) Y = c r₀ := by simpa [U', V', c'] using h 0
      have h1 : matDot31 (U r₁) X + matDot31 (V r₁) Y = c r₁ := by simpa [U', V', c'] using h 1
      have h2 := h 2; simp only [U', V', c', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
      have hlin_sub : ∀ (M₀ M₁ M₂ Z : Matrix (Fin 3) (Fin 4) K),
          matDot31 (M₂ - α₀ • M₀ - α₁ • M₁) Z = matDot31 M₂ Z - α₀ * matDot31 M₀ Z - α₁ * matDot31 M₁ Z := fun M₀ M₁ M₂ Z => by
        rw [matDot31_comm, sub_eq_add_neg, sub_eq_add_neg, matDot31_add_right, matDot31_add_right,
          ← neg_one_smul K (α₀ • M₀), ← neg_one_smul K (α₁ • M₁), matDot31_smul_right, matDot31_smul_right,
          matDot31_smul_right, matDot31_smul_right, matDot31_comm Z, matDot31_comm Z, matDot31_comm Z]; ring
      rw [hlin_sub, hlin_sub] at h2; rcases hcov3 r with h | h | h
      · rw [h]; exact h0
      · rw [h]; exact h1
      · rw [h]; linear_combination h2 + α₀ * h0 + α₁ * h1
    by_cases hbad : U' 2 = 0 ∧ ∃ v₂ : Fin 3 → K, V' 2 = Matrix.of fun i j => v₂ i * n j
    · rcases hbad with ⟨hU'2_0, v₂, hV'2_eq⟩
      have hv₂_ne : v₂ ≠ 0 := fun h0 => by
        have hV'2_0 : V' 2 = 0 := by rw [hV'2_eq, h0]; ext i j; simp
        let g : Fin 3 → K := fun r => if r = r₂ then 1 else if r = r₀ then -α₀ else -α₁
        have hg0 : ∑ r : Fin 3, g r • (U r, V r) = 0 := by
          rw [fin3_sum_split hr01 hr20 hr21 hcov3]; simp only [g, hr20.symm, hr21.symm, hr01.symm, ↓reduceIte, one_smul, neg_smul]; apply Prod.ext
          · change -(α₀ • U r₀) + -(α₁ • U r₁) + U r₂ = 0; have h : U r₂ - α₀ • U r₀ - α₁ • U r₁ = 0 := hU'2_0; rw [← h]; abel
          · change -(α₀ • V r₀) + -(α₁ • V r₁) + V r₂ = 0; have h : V r₂ - α₀ • V r₀ - α₁ • V r₁ = 0 := hV'2_0; rw [← h]; abel
        have := Fintype.linearIndependent_iff.mp hli g hg0 r₂; simp [g] at this
      obtain ⟨n', hn'_not, hli2'⟩ := exists_two_avoiding_n_of_dim2 (U r₀) (U r₁) n hli2
      have hnot_bad' : ¬ (U' 2 = 0 ∧ ∃ v₂' : Fin 3 → K, V' 2 = Matrix.of fun i j => v₂' i * n' j) := fun ⟨_, v₂', hEq'⟩ => by
        have ⟨i, hi⟩ : ∃ i, v₂ i ≠ 0 := by by_contra h; push Not at h; exact hv₂_ne (funext h)
        have hrow : ∀ j, v₂ i * n j = v₂' i * n' j := fun j => by simpa using congrFun (congrFun (hV'2_eq.symm.trans hEq') i) j
        have hv'i : v₂' i ≠ 0 := fun h0 => by have hn0 : n = 0 := funext fun j => (mul_eq_zero.mp (by rw [hrow j, h0, zero_mul])).resolve_left hi; exact one_ne_zero (Fintype.linearIndependent_iff.mp hli2 ![1, 0] (by simp [hn0]) 0)
        exact hn'_not ((v₂' i)⁻¹ * v₂ i) (funext fun j => by simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_assoc, hrow j, inv_mul_cancel_left₀ hv'i])
      obtain ⟨X, Y, hXY, heq'⟩ := matmul_34_case2_alpha U' V' c' T n' (by simpa [U'] using hli2') (by rw [hU'2_0, Matrix.zero_mulVec]) hnot_bad'; exact ⟨X, Y, hXY, hback X Y heq'⟩
    · obtain ⟨X, Y, hXY, heq'⟩ := matmul_34_case2_alpha U' V' c' T n (by simpa [U'] using hli2) hU'2n hbad; exact ⟨X, Y, hXY, hback X Y heq'⟩

private lemma matmul_34_case4b {K : Type*} [Field K]
    (U V : Fin 3 → Matrix (Fin 3) (Fin 4) K) (c : Fin 3 → K) (T : Matrix (Fin 3) (Fin 3) K)
    (hli : LinearIndependent K (fun r : Fin 3 => (U r, V r)))
    (hVrow : ∃ uY : Fin 3 → K, uY ≠ 0 ∧ ∀ r : Fin 3, ∃ b : Fin 4 → K, V r = Matrix.of fun i j => uY i * b j)
    (hUdim : finrank K (Submodule.span K (Set.range U)) ≤ 1) :
    ∃ X Y : Matrix (Fin 3) (Fin 4) K, X * Yᵀ = T ∧ ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r := by
  classical
  rcases hVrow with ⟨uY, huY, hV1⟩; choose b hbV using hV1; obtain ⟨P₂, hP₂0⟩ := exists_unit_row0 (by omega : 0 < 3) uY huY; let T' := T * P₂.1ᵀ
  suffices h' : ∃ X Y' : Matrix (Fin 3) (Fin 4) K, X * Y'ᵀ = T' ∧ ∀ r : Fin 3, matDot31 (U r) X + dotProduct (b r) (Y' 0) = c r by
    obtain ⟨X, Y', hXY', heq'⟩ := h'; refine ⟨X, (P₂⁻¹).1 * Y', ?_, fun r => by rw [hbV r, row0_outer_dot P₂ uY hP₂0 (b r) Y']; exact heq' r⟩
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, hXY']; dsimp only [T']; rw [Matrix.mul_assoc, ← Matrix.transpose_mul, P₂.inv_mul, Matrix.transpose_one, mul_one]
  by_cases hU0 : ∀ r : Fin 3, U r = 0
  · have hb_li : LinearIndependent K b := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      exact Fintype.linearIndependent_iff.mp hli g (Prod.ext (by simp [Prod.fst_sum, hU0]) (Matrix.ext fun i j => by
        have hj := congrFun hg j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj; simp only [Prod.snd_sum, Prod.smul_snd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hbV, Matrix.of_apply, Prod.snd_zero]
        change ∑ r : Fin 3, g r * (uY i * b r j) = 0
        rw [show ∑ r : Fin 3, g r * (uY i * b r j) = uY i * ∑ r : Fin 3, g r * b r j by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hj, mul_zero]))
    obtain ⟨y₀, hy₀⟩ := dot_surj_of_li b hb_li c; obtain ⟨w₀, hw₀ne, hw₀k⟩ := exists_ker_ne_zero (by omega : 3 < 4) b; let y := if y₀ = 0 then w₀ else y₀
    have hy_ne : y ≠ 0 := by
      dsimp only [y]; split_ifs with h
      · exact hw₀ne
      · exact h
    have hby : ∀ r, dotProduct (b r) y = c r := fun r => by
      dsimp only [y]; split_ifs with h
      · rw [hw₀k r, ← hy₀ r, h, dotProduct_zero]
      · exact hy₀ r
    obtain ⟨Q, hQ0⟩ := exists_unit_row0 (by omega : 0 < 4) y hy_ne; let Xtilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (T' i 0) (fun j => if i = j then 1 else 0)
    let Ytilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (if i = 0 then 1 else 0) (fun j => if i = 0 then 0 else T' j i); refine ⟨Xtilde * ((Q⁻¹).1)ᵀ, Ytilde * Q.1, ?_, fun r => ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((Q⁻¹).1)ᵀ Q.1ᵀ, ← Matrix.transpose_mul, Q.mul_inv, Matrix.transpose_one, Matrix.one_mul]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp only [Matrix.transpose_apply, Xtilde, Ytilde, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      by_cases hj : j = 0
      · subst hj; simp
      · simp only [hj, ↓reduceIte, mul_zero, zero_add]; rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hm; exact absurd (Finset.mem_univ i) hm
    · have hY0 : (Ytilde * Q.1) 0 = y := funext fun j => by
        have h0 : Q.1 0 j = y j := congrFun hQ0 j; simp [Matrix.mul_apply, Fin.sum_univ_succ, Ytilde, h0]
      rw [hU0 r, matDot31_zero_left, zero_add, hY0, hby r]
  · push Not at hU0; obtain ⟨r₀, hUr0⟩ := hU0; obtain ⟨r₁, r₂, hr10, hr20, hr12, hcov3⟩ := fin3_other2 r₀
    have hUmult : ∀ r : Fin 3, ∃ α : K, U r = α • U r₀ := fun r => by
      have hle : Submodule.span K {U r₀} ≤ Submodule.span K (Set.range U) := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨r₀, rfl⟩))
      have hEq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hUr0]; exact hUdim)
      have hmem : U r ∈ Submodule.span K (Set.range U) := Submodule.subset_span ⟨r, rfl⟩; rw [← hEq] at hmem; rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩; exact ⟨α, hα.symm⟩
    obtain ⟨α₁, hUr1⟩ := hUmult r₁; obtain ⟨α₂, hUr2⟩ := hUmult r₂; let b'1 := b r₁ - α₁ • b r₀; let c'1 := c r₁ - α₁ * c r₀; let b'2 := b r₂ - α₂ • b r₀; let c'2 := c r₂ - α₂ * c r₀
    have hb12_li : LinearIndependent K ![b'1, b'2] := by
      rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg; let h : Fin 3 → K := fun r => if r = r₁ then g 0 else if r = r₂ then g 1 else -(g 0 * α₁ + g 1 * α₂)
      have hh0 : ∑ r : Fin 3, h r • (U r, V r) = 0 := by
        rw [fin3_sum_split hr10.symm hr20 hr12.symm hcov3]; simp only [h, hr10.symm, hr20.symm, hr12.symm, ↓reduceIte]; apply Prod.ext
        · change (-(g 0 * α₁ + g 1 * α₂)) • U r₀ + g 0 • U r₁ + g 1 • U r₂ = 0; rw [hUr1, hUr2, smul_smul, smul_smul, neg_smul, add_smul, neg_add]; abel
        · change (-(g 0 * α₁ + g 1 * α₂)) • V r₀ + g 0 • V r₁ + g 1 • V r₂ = 0; ext i j; simp only [hbV, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.zero_apply]
          have hj := congrFun hg j; simp only [b'1, b'2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at hj; linear_combination uY i * hj
      have hhi := Fintype.linearIndependent_iff.mp hli h hh0; intro i; fin_cases i
      · simpa [h] using hhi r₁
      · simpa [h, hr12.symm] using hhi r₂
    obtain ⟨y₀, hy₀⟩ := dot_surj_of_li ![b'1, b'2] hb12_li ![c'1, c'2]; let Hy := LinearMap.ker (dotLin ![b'1, b'2]); have hHy_dim : 2 ≤ finrank K Hy := by have h := dotLin_ker_finrank_ge ![b'1, b'2]; simp at h; omega
    let bHy := Module.finBasis K Hy
    have hli_hy : LinearIndependent K ![(bHy ⟨0, by omega⟩).1, (bHy ⟨1, by omega⟩).1] := by
      have hsub := bHy.linearIndependent.comp (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin (finrank K Hy)))
        (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
      rw [Fintype.linearIndependent_iff] at hsub ⊢; intro g hg; exact hsub g (Subtype.ext (by rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; convert hg using 1; simp [Fin.sum_univ_two]))
    have ⟨y₁, y₂, hli12, hy1_ok, hy2_ok⟩ : ∃ y₁ y₂ : Fin 4 → K, LinearIndependent K ![y₁, y₂] ∧
        (dotProduct b'1 y₁ = c'1 ∧ dotProduct b'2 y₁ = c'2) ∧ (dotProduct b'1 y₂ = c'1 ∧ dotProduct b'2 y₂ = c'2) := by
      by_cases hy0H : y₀ ∈ Hy
      · have hc10 : c'1 = 0 := by simpa [show dotProduct b'1 y₀ = 0 from congrFun hy0H 0] using (hy₀ 0).symm
        have hc20 : c'2 = 0 := by simpa [show dotProduct b'2 y₀ = 0 from congrFun hy0H 1] using (hy₀ 1).symm
        exact ⟨(bHy ⟨0, by omega⟩).1, (bHy ⟨1, by omega⟩).1, hli_hy,
          ⟨by rw [hc10]; exact congrFun (bHy ⟨0, by omega⟩).2 0, by rw [hc20]; exact congrFun (bHy ⟨0, by omega⟩).2 1⟩,
          ⟨by rw [hc10]; exact congrFun (bHy ⟨1, by omega⟩).2 0, by rw [hc20]; exact congrFun (bHy ⟨1, by omega⟩).2 1⟩⟩
      · let v₁ := (bHy ⟨0, by omega⟩).1; have hv₁_ne : v₁ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli_hy ![1, 0] (by simp [v₁, h0]) 0)
        refine ⟨y₀, y₀ + v₁, ?_, ⟨by simpa using hy₀ 0, by simpa using hy₀ 1⟩,
          ⟨by rw [dotProduct_add, show dotProduct b'1 y₀ = c'1 by simpa using hy₀ 0, show dotProduct b'1 v₁ = 0 from congrFun (bHy ⟨0, by omega⟩).2 0, add_zero],
           by rw [dotProduct_add, show dotProduct b'2 y₀ = c'2 by simpa using hy₀ 1, show dotProduct b'2 v₁ = 0 from congrFun (bHy ⟨0, by omega⟩).2 1, add_zero]⟩⟩
        rw [Fintype.linearIndependent_iff]; intro g hg; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add] at hg; have hadd : (g 0 + g 1) • y₀ + g 1 • v₁ = 0 := by rw [add_smul]; rw [← hg]; abel
        have hg01 : g 0 + g 1 = 0 := by
          by_contra hne; apply hy0H
          have h := congrArg ((g 0 + g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hadd)
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h; rw [h]; exact Hy.smul_mem _ (Hy.neg_mem (Hy.smul_mem _ (bHy ⟨0, by omega⟩).2))
        rw [hg01, zero_smul, zero_add] at hadd; have hg1 := (smul_eq_zero.mp hadd).resolve_right hv₁_ne; have hg0 : g 0 = 0 := by rw [hg1, add_zero] at hg01; exact hg01
        intro i; fin_cases i <;> assumption
    have ⟨y, hy_ne, hy1, hy2, hnot_outer⟩ : ∃ y : Fin 4 → K, y ≠ 0 ∧
        dotProduct b'1 y = c'1 ∧ dotProduct b'2 y = c'2 ∧ ¬ ∃ u : Fin 3 → K, U r₀ = Matrix.of fun i j => u i * y j := by
      have hy1_ne : y₁ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli12 ![1, 0] (by simp [h0]) 0); have hy2_ne : y₂ ≠ 0 := fun h0 => one_ne_zero (Fintype.linearIndependent_iff.mp hli12 ![0, 1] (by simp [h0]) 1)
      by_cases h1 : ∃ u : Fin 3 → K, U r₀ = Matrix.of fun i j => u i * y₁ j
      · rcases h1 with ⟨u₁, h1⟩; refine ⟨y₂, hy2_ne, hy2_ok.1, hy2_ok.2, fun ⟨u₂, h2⟩ => ?_⟩
        have ⟨i, hi⟩ : ∃ i, u₁ i ≠ 0 := by by_contra h; push Not at h; exact hUr0 (by rw [h1]; ext i j; simp [h i])
        have hrow : u₁ i • y₁ + (-u₂ i) • y₂ = 0 := funext fun j => by have h := congrFun (congrFun (h1.symm.trans h2) i) j; simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Pi.zero_apply] at h ⊢; linear_combination h
        exact hi (by simpa using Fintype.linearIndependent_iff.mp hli12 ![u₁ i, -u₂ i] (by simpa using hrow) 0)
      · exact ⟨y₁, hy1_ne, hy1_ok.1, hy1_ok.2, h1⟩
    obtain ⟨Q, hQ0⟩ := exists_unit_row0 (by omega : 0 < 4) y hy_ne; let Mtilde : Matrix (Fin 3) (Fin 4) K := U r₀ * (Q⁻¹).1; let A3 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => Mtilde i j.succ
    have hA3_ne : A3 ≠ 0 := fun h0 => hnot_outer ⟨fun i => Mtilde i 0, Matrix.ext fun i j => by
      have hM : U r₀ = Mtilde * Q.1 := by dsimp only [Mtilde]; rw [Matrix.mul_assoc, Q.inv_mul, Matrix.mul_one]
      rw [hM, Matrix.mul_apply, Fin.sum_univ_succ]; have htail : ∑ k : Fin 3, Mtilde i k.succ * Q.1 k.succ j = 0 := Finset.sum_eq_zero fun k _ => by rw [show Mtilde i k.succ = 0 by simpa [A3] using congrFun (congrFun h0 i) k, zero_mul]
      rw [htail, add_zero, show Q.1 0 j = y j from congrFun hQ0 j]; rfl⟩
    let rhs := c r₀ - dotProduct (b r₀) y - ∑ i : Fin 3, Mtilde i 0 * T' i 0; obtain ⟨P3, hP3⟩ := gl3_hits_codim1 A3 hA3_ne rhs; let Xtilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (T' i 0) (fun j => P3.1 i j)
    let Ytilde : Matrix (Fin 3) (Fin 4) K := Matrix.of fun i => Fin.cases (if i = 0 then 1 else 0) (fun j => if i = 0 then 0 else ((P3⁻¹).1 * T') j i); refine ⟨Xtilde * ((Q⁻¹).1)ᵀ, Ytilde * Q.1, ?_, fun r => ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((Q⁻¹).1)ᵀ Q.1ᵀ, ← Matrix.transpose_mul, Q.mul_inv, Matrix.transpose_one, Matrix.one_mul]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp only [Matrix.transpose_apply, Xtilde, Ytilde, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
      by_cases hj : j = 0
      · subst hj; simp
      · simp only [hj, ↓reduceIte, mul_zero, zero_add]; change (P3.1 * ((P3⁻¹).1 * T')) i j = T' i j; rw [← Matrix.mul_assoc, P3.mul_inv, one_mul]
    · have hY0 : (Ytilde * Q.1) 0 = y := funext fun j => by
        have h0 : Q.1 0 j = y j := congrFun hQ0 j; simp [Matrix.mul_apply, Fin.sum_univ_succ, Ytilde, h0]
      have hr0_eq : matDot31 (U r₀) (Xtilde * ((Q⁻¹).1)ᵀ) + dotProduct (b r₀) y = c r₀ := by
        rw [matDot31_mul_right (U r₀) Xtilde ((Q⁻¹).1)ᵀ, Matrix.transpose_transpose]; change matDot31 Mtilde Xtilde + dotProduct (b r₀) y = c r₀
        have hsp : matDot31 Mtilde Xtilde = (∑ i : Fin 3, Mtilde i 0 * T' i 0) + matDot31 A3 P3.1 := by simp only [matDot31, Fin.sum_univ_succ, Xtilde, A3, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib]
        rw [hsp, hP3]; simp only [rhs]; ring
      rw [hY0]; rcases hcov3 r with h | h | h
      · rw [h]; exact hr0_eq
      · rw [h, hUr1, matDot31_comm, matDot31_smul_right, matDot31_comm]; have hb1 : dotProduct (b r₁) y = c'1 + α₁ * dotProduct (b r₀) y := by simp only [b'1, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hy1; linear_combination hy1
        rw [hb1]; simp only [c'1]; linear_combination α₁ * hr0_eq
      · rw [h, hUr2, matDot31_comm, matDot31_smul_right, matDot31_comm]; have hb2 : dotProduct (b r₂) y = c'2 + α₂ * dotProduct (b r₀) y := by simp only [b'2, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hy2; linear_combination hy2
        rw [hb2]; simp only [c'2]; linear_combination α₂ * hr0_eq

/-- **`[ADVANCE B2.1 — HEADLINE CODIM-3 SURJECTIVITY FOR (3, 4) OVER EVERY FIELD K]`:**
Over **EVERY** field `K` (finite or infinite, any characteristic, including `𝔽₂` and `𝔽₄`),
**EVERY** affine sheet `z₀ + W ⊆ (K^{3 × 4})²` of codimension `≤ 3` (`21 ≤ finrank K W`) maps
**surjectively** onto `K^{3 × 3}` under `(X, Y) ↦ X * Yᵀ`! -/
theorem matmul_34_surjective_of_codim_le_3 {K : Type*} [Field K]
    (z₀ : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
    (W : Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K))
    (hdim : 21 ≤ finrank K W) (T : Matrix (Fin 3) (Fin 3) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  classical
  by_cases h22 : 22 ≤ finrank K W
  · exact matmul_surjective_of_codim_le_b_sub_m_add_one (m := 3) (b := 4) (by omega) (by omega) z₀ W h22 T
  have hq3 : finrank K ((Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) ⧸ W) = 3 := by
    have h := Submodule.finrank_quotient_add_finrank W; have hV : finrank K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) = 24 := by rw [Module.finrank_prod, Module.finrank_matrix]; simp
    omega
  let Bq := Module.finBasisOfFinrankEq K _ hq3; let φ : Fin 3 → (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) →ₗ[K] K := fun r => (Bq.coord r).comp W.mkQ
  let U : Fin 3 → Matrix (Fin 3) (Fin 4) K := fun r => Matrix.of fun i j => φ r (Matrix.single i j 1, 0); let V : Fin 3 → Matrix (Fin 3) (Fin 4) K := fun r => Matrix.of fun i j => φ r (0, Matrix.single i j 1); let c : Fin 3 → K := fun r => φ r z₀
  have hmat_decomp : ∀ M : Matrix (Fin 3) (Fin 4) K, M = ∑ i : Fin 3, ∑ j : Fin 4, M i j • Matrix.single i j (1 : K) := fun M => by
    ext i j; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]; rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hsj; simp [hsj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    · intro r _ hri; exact Finset.sum_eq_zero fun _ _ => by simp [hri]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hφ_eq : ∀ r (p : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K),
      φ r p = matDot31 (U r) p.1 + matDot31 (V r) p.2 := fun r ⟨X, Y⟩ => by
    have hXY : (X, Y) = (∑ i : Fin 3, ∑ j : Fin 4, X i j • (Matrix.single i j (1 : K), (0 : Matrix (Fin 3) (Fin 4) K))) +
        (∑ i : Fin 3, ∑ j : Fin 4, Y i j • ((0 : Matrix (Fin 3) (Fin 4) K), Matrix.single i j (1 : K))) :=
      Prod.ext (by simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]; exact hmat_decomp X)
               (by simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]; exact hmat_decomp Y)
    conv_lhs => rw [hXY]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, matDot31, U, V, Matrix.of_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hmemW : ∀ X Y : Matrix (Fin 3) (Fin 4) K, (∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r) → (X, Y) - z₀ ∈ W := fun X Y heq => by
    rw [← Submodule.Quotient.mk_eq_zero]; change W.mkQ ((X, Y) - z₀) = 0; rw [← Bq.sum_repr (W.mkQ ((X, Y) - z₀))]
    exact Finset.sum_eq_zero fun r _ => by
      have hr : Bq.repr (W.mkQ ((X, Y) - z₀)) r = 0 := by change φ r ((X, Y) - z₀) = 0; rw [map_sub, hφ_eq r (X, Y)]; exact sub_eq_zero.mpr (heq r)
      rw [hr, zero_smul]
  have hUV_li : LinearIndependent K (fun r : Fin 3 => (U r, V r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg r; obtain ⟨p, hp⟩ := Submodule.mkQ_surjective W (Bq r)
    have hsum0 : ∑ s : Fin 3, g s * φ s p = 0 := by
      have h1 : matDot31 (∑ s : Fin 3, g s • U s) p.1 + matDot31 (∑ s : Fin 3, g s • V s) p.2 = 0 := by
        rw [show ∑ s : Fin 3, g s • U s = 0 by simpa [Prod.fst_sum] using congrArg Prod.fst hg,
          show ∑ s : Fin 3, g s • V s = 0 by simpa [Prod.snd_sum] using congrArg Prod.snd hg,
          matDot31_zero_left, matDot31_zero_left, add_zero]
      rw [← h1]; simp only [hφ_eq, mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        (simp only [matDot31, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
         rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
         rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have hφp : ∀ s : Fin 3, φ s p = if s = r then 1 else 0 := fun s => by
      change Bq.coord s (W.mkQ p) = _; rw [hp, Module.Basis.coord_apply, Bq.repr_self, Finsupp.single_apply]
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr, Ne.symm hsr]
    simpa [hφp] using hsum0
  suffices hsolve : ∃ X Y : Matrix (Fin 3) (Fin 4) K, X * Yᵀ = T ∧ ∀ r : Fin 3, matDot31 (U r) X + matDot31 (V r) Y = c r by
    obtain ⟨X, Y, hXY, heq⟩ := hsolve; exact ⟨(X, Y) - z₀, hmemW X Y heq, by simpa [add_sub_cancel] using hXY⟩
  by_cases hU2 : ∃ n : Fin 4 → K, ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![U r₀ *ᵥ n, U r₁ *ᵥ n]
  · exact matmul_34_case_ge2_U U V c T hUV_li hU2
  by_cases hV2 : ∃ n : Fin 4 → K, ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![V r₀ *ᵥ n, V r₁ *ᵥ n]
  · have hli_sw : LinearIndependent K (fun r : Fin 3 => (V r, U r)) :=
      Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hUV_li g (Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg))
    obtain ⟨Y, X, hYX, heq⟩ := matmul_34_case_ge2_U V U c Tᵀ hli_sw hV2; exact ⟨X, Y, by rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, hYX, Matrix.transpose_transpose], fun r => by rw [add_comm]; exact heq r⟩
  have hle1_of : ∀ (M : Fin 3 → Matrix (Fin 3) (Fin 4) K),
      (¬ ∃ n : Fin 4 → K, ∃ r₀ r₁ : Fin 3, r₀ ≠ r₁ ∧ LinearIndependent K ![M r₀ *ᵥ n, M r₁ *ᵥ n]) →
      ∀ n : Fin 4 → K, finrank K ((Submodule.span K (Set.range M)).map (evalMatRight n)) ≤ 1 := fun M hnot n => by
    rw [show (Submodule.span K (Set.range M)).map (evalMatRight n) = Submodule.span K (Set.range fun r => M r *ᵥ n) by rw [Submodule.map_span]; congr 1; ext v; simp [evalMatRight]]
    by_cases hall0 : ∀ r : Fin 3, M r *ᵥ n = 0
    · rw [Submodule.span_eq_bot.mpr (by rintro _ ⟨r, rfl⟩; exact hall0 r), finrank_bot]; omega
    · push Not at hall0; obtain ⟨r₀, hr0⟩ := hall0; refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans (finrank_span_singleton_le1 (M r₀ *ᵥ n))
      rintro _ ⟨r, rfl⟩; change M r *ᵥ n ∈ Submodule.span K {M r₀ *ᵥ n}; rw [Submodule.mem_span_singleton]
      by_cases hrr0 : r = r₀
      · exact ⟨1, by rw [hrr0, one_smul]⟩
      · by_contra hno; push Not at hno; exact hnot ⟨n, r₀, r, Ne.symm hrr0, li_two_of_not_smul hr0 (fun a h => hno a h.symm)⟩
  have hsum_ge3 : 3 ≤ finrank K (Submodule.span K (Set.range U)) + finrank K (Submodule.span K (Set.range V)) := by
    let SU := Submodule.span K (Set.range U); let SV := Submodule.span K (Set.range V); have hfr : finrank K (Submodule.span K (Set.range fun r : Fin 3 => (U r, V r))) = 3 := by simpa using finrank_span_eq_card hUV_li
    have hle : Submodule.span K (Set.range fun r : Fin 3 => (U r, V r)) ≤ SU.prod SV := Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact ⟨Submodule.subset_span ⟨r, rfl⟩, Submodule.subset_span ⟨r, rfl⟩⟩)
    have h3 : 3 ≤ finrank K (SU.prod SV) := le_of_eq_of_le hfr.symm (Submodule.finrank_mono hle)
    have hprod : finrank K (SU.prod SV) = finrank K (Submodule.span K (Set.range U)) + finrank K (Submodule.span K (Set.range V)) := by rw [← Module.finrank_prod]; exact LinearEquiv.finrank_eq (Submodule.prodEquiv SU SV)
    omega
  by_cases hUdim2 : 2 ≤ finrank K (Submodule.span K (Set.range U))
  · by_cases hVdim2 : 2 ≤ finrank K (Submodule.span K (Set.range V))
    · obtain ⟨uX, huX, hU1⟩ := rank_one_rigidity_general _ hUdim2 (hle1_of U hU2); obtain ⟨uY, huY, hV1⟩ := rank_one_rigidity_general _ hVdim2 (hle1_of V hV2)
      choose a haU using fun r => hU1 (U r) (Submodule.subset_span ⟨r, rfl⟩); choose b hbV using fun r => hV1 (V r) (Submodule.subset_span ⟨r, rfl⟩)
      have hab_li : LinearIndependent K (fun r : Fin 3 => (a r, b r)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        exact Fintype.linearIndependent_iff.mp hUV_li g (Prod.ext
          (Matrix.ext fun i j => by
            have hj := congrFun (congrArg Prod.fst hg) j; simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Pi.zero_apply] at hj
            simp only [Prod.fst_sum, Prod.smul_fst, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, haU, Matrix.of_apply, Prod.fst_zero]; change ∑ r : Fin 3, g r * (uX i * a r j) = 0
            rw [show ∑ r : Fin 3, g r * (uX i * a r j) = uX i * ∑ r : Fin 3, g r * a r j by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hj, mul_zero])
          (Matrix.ext fun i j => by
            have hj := congrFun (congrArg Prod.snd hg) j; simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply] at hj
            simp only [Prod.snd_sum, Prod.smul_snd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hbV, Matrix.of_apply, Prod.snd_zero]; change ∑ r : Fin 3, g r * (uY i * b r j) = 0
            rw [show ∑ r : Fin 3, g r * (uY i * b r j) = uY i * ∑ r : Fin 3, g r * b r j by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hj, mul_zero]))
      obtain ⟨P₁, hP₁0⟩ := exists_unit_row0 (by omega : 0 < 3) uX huX; obtain ⟨P₂, hP₂0⟩ := exists_unit_row0 (by omega : 0 < 3) uY huY; let T' := P₁.1 * T * P₂.1ᵀ
      obtain ⟨x₀, y₀, hx₀, hy₀, hxy, heq0⟩ := codim3_k4_hits_nonzero a b c hab_li (T' 0 0); obtain ⟨X', Y', hX'0, hY'0, hXY'⟩ := schur_extend_34 x₀ y₀ hx₀ hy₀ T' hxy; refine ⟨(P₁⁻¹).1 * X', (P₂⁻¹).1 * Y', ?_, fun r => ?_⟩
      · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X', hXY']
        dsimp only [T']; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc (P₁⁻¹).1 P₁.1 T, P₁.inv_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, P₂.inv_mul, Matrix.transpose_one, Matrix.mul_one]
      · rw [haU r, hbV r, row0_outer_dot P₁ uX hP₁0 (a r) X', row0_outer_dot P₂ uY hP₂0 (b r) Y', hX'0, hY'0]; exact heq0 r
    · obtain ⟨uX, huX, hU1⟩ := rank_one_rigidity_general _ hUdim2 (hle1_of U hU2)
      have hli_sw : LinearIndependent K (fun r : Fin 3 => (V r, U r)) := Fintype.linearIndependent_iff.mpr fun g hg => Fintype.linearIndependent_iff.mp hUV_li g (Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg))
      obtain ⟨Y, X, hYX, heq⟩ := matmul_34_case4b V U c Tᵀ hli_sw ⟨uX, huX, fun r => hU1 (U r) (Submodule.subset_span ⟨r, rfl⟩)⟩ (by omega)
      exact ⟨X, Y, by rw [← Matrix.transpose_transpose X, ← Matrix.transpose_mul, hYX, Matrix.transpose_transpose], fun r => by rw [add_comm]; exact heq r⟩
  · obtain ⟨uY, huY, hV1⟩ := rank_one_rigidity_general _ (by omega) (hle1_of V hV2); exact matmul_34_case4b U V c T hUV_li ⟨uY, huY, fun r => hV1 (V r) (Submodule.subset_span ⟨r, rfl⟩)⟩ (by omega)

/-- **`[ADVANCE B2.2 — EXACT CLASSIFICATION `minAvoidCodim(3, 4, K) = 4` OVER EVERY FIELD K]`:**
Closes Track 20's open `(3, 4)` rectangular fence (`[3, 4]`) to an **EXACT** equality over **EVERY** field `K`. -/
theorem matmul_34_exact_min_avoid_codim {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)),
       21 ≤ finrank K W →
       ∀ T : Matrix (Fin 3) (Fin 3) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K))
       (T : Matrix (Fin 3) (Fin 3) K),
       finrank K W + 4 = 24 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) :=
  ⟨fun z₀ W hW T => matmul_34_surjective_of_codim_le_3 z₀ W hW T,
   matmul_rect_zero_row_avoiding_witness (m := 3) (b := 4) (by omega) (by omega)⟩

/-- **`[ADVANCE B2.3 — UPGRADED `(3, 4)` FINITE-FIELD SHEET-COVER LOWER BOUND `≥ |K|^4`]`:** -/
theorem matmul_34_sheet_cover_lb {K : Type*} [Field K] [Fintype K]
    {ι : Type*} (I : Finset ι)
    (z : ι → Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K)
    (W : ι → Submodule K (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) K, ∀ w ∈ W α, (z α + w).1 * (z α + w).2ᵀ ≠ T)
    (hcover : ∀ p : Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K, ∃ α ∈ I, p - z α ∈ W α) :
    Fintype.card K ^ 4 ≤ I.card := by
  classical
  set q := Fintype.card K
  have hq_pos : 0 < q := Fintype.card_pos
  have hcard_amb : Fintype.card (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) = q ^ 24 := by
    rw [Fintype.card_prod]; have hm : Fintype.card (Matrix (Fin 3) (Fin 4) K) = q ^ 12 := by change Fintype.card (Fin 3 → Fin 4 → K) = q ^ 12; simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, q]; ring
    rw [hm]; ring
  have hsheet_le : ∀ α ∈ I, Fintype.card (W α) * q ^ 4 ≤ q ^ 24 := fun α hα => by
    have hdim : finrank K (W α) ≤ 20 := by by_contra hgt; push Not at hgt; obtain ⟨T, hT⟩ := havoid α hα; obtain ⟨w, hw, hEq⟩ := matmul_34_surjective_of_codim_le_3 (z α) (W α) (by omega) T; exact hT w hw hEq
    rw [Module.card_eq_pow_finrank (K := K) (V := W α), ← pow_add]; exact Nat.pow_le_pow_right hq_pos (by omega)
  let S : ι → Finset (Matrix (Fin 3) (Fin 4) K × Matrix (Fin 3) (Fin 4) K) := fun α => Finset.univ.filter fun p => p - z α ∈ W α
  have hunion : q ^ 24 ≤ ∑ α ∈ I, Fintype.card (W α) := by
    have hsub : Finset.univ ⊆ I.biUnion S := fun p _ => by obtain ⟨α, hα, hp⟩ := hcover p; exact Finset.mem_biUnion.mpr ⟨α, hα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    have hcardS : ∀ α, (S α).card = Fintype.card (W α) := fun α => by
      have heq : S α = Finset.univ.image (fun w : W α => z α + w.1) := by
        ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; exact ⟨fun hp => ⟨⟨p - z α, hp⟩, add_sub_cancel (z α) p⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h))]; simp
    calc q ^ 24 = Finset.univ.card := by rw [Finset.card_univ, hcard_amb]
      _ ≤ (I.biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ α ∈ I, (S α).card := Finset.card_biUnion_le
      _ = ∑ α ∈ I, Fintype.card (W α) := Finset.sum_congr rfl fun α _ => hcardS α
  have hmul : q ^ 24 * q ^ 4 ≤ I.card * q ^ 24 := calc
    q ^ 24 * q ^ 4 ≤ (∑ α ∈ I, Fintype.card (W α)) * q ^ 4 := Nat.mul_le_mul_right _ hunion
    _ = ∑ α ∈ I, Fintype.card (W α) * q ^ 4 := Finset.sum_mul _ _ _
    _ ≤ ∑ _α ∈ I, q ^ 24 := Finset.sum_le_sum hsheet_le
    _ = I.card * q ^ 24 := by simp
  rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (pow_pos hq_pos _)

open Classical in
/-- **`[ADVANCE B2.4 — UPGRADED `(3, 4)` `𝔽₄`-SOUND `Res(⊕)` LOWER BOUNDS (NONEMPTY-SHEET WIDTH ≥ 4, ≥ 16 INPUT LINE INDICES, ≥ 256 `𝔽₄` SHEETS)]`:**
*(Note: width `≥ 4` holds for every input clause with nonempty falsifier sheet `(sheet F4 C).Nonempty`,
derived purely from `minAvoidCodim(3, 4, F4) = 4`; on `rectMatmulUnsatPoly`, Track 14's monochromatic
cube-cover bound gives the stronger `≥ 24` Boolean input bound, while part 2 allows clause-dependent `T_α`.)* -/
theorem res_xor_f4_matmul_34_upgraded_lb :
    (∀ (Clauses : Set (List (LinLit 24))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := 4) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 24 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 4 ≤ 24 - finrank F4 (clauseDir F4 C) ∧ 4 ≤ C.length) ∧
        16 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 24)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 4 z).1 * (vecToMatPairEquiv F4 3 4 z).2ᵀ ≠ T) →
      (∀ z : Fin 24 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      256 ≤ I.card) := by
  classical
  let e := vecToMatPairEquiv F4 3 4; refine ⟨fun Clauses hsound pf => ?_, fun I C havoid hcover => ?_⟩
  · let T₀ : Matrix (Fin 3) (Fin 3) F4 := Matrix.single 0 0 F4.omega; have hT00 : T₀ 0 0 = F4.omega := by simp [T₀, Matrix.single]
    have hcod4 : ∀ C ∈ Clauses, (sheet F4 C).Nonempty → 4 ≤ 24 - finrank F4 (clauseDir F4 C) ∧ 4 ≤ C.length := fun C hC ⟨z₀, hz₀⟩ => by
      have hcod_ub : 24 - finrank F4 (clauseDir F4 C) ≤ C.length := (sheet_eq_affine_and_codim_invariance F4 C).2.1
      have hdim_le : finrank F4 (clauseDir F4 C) ≤ 20 := by
        by_contra hgt; push Not at hgt
        obtain ⟨w, hw, hEq⟩ := matmul_34_surjective_of_codim_le_3 (e z₀) ((clauseDir F4 C).map e.toLinearMap)
          (by rw [LinearEquiv.finrank_map_eq]; exact hgt) T₀
        rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩; have hz_mem : z₀ + v ∈ sheet F4 C := by rw [(sheet_eq_affine_and_codim_invariance F4 C).1 z₀ hz₀]; simpa using hv
        have hz_var : z₀ + v ∈ variety F4 {rectMatmulUnsatPoly (m := 3) (b := 4) (by omega)} := rectMatmulUnsatPoly_f4_contains_fiber (m := 3) (b := 4) (by omega) T₀ hT00 (z₀ + v) (by simpa [e, map_add] using hEq)
        have hdisj := hsound C hC; have : z₀ + v ∈ sheet F4 C ∩ variety F4 {rectMatmulUnsatPoly (m := 3) (b := 4) (by omega)} := ⟨hz_mem, hz_var⟩; rw [hdisj] at this; exact this
      have h4 : 4 ≤ 24 - finrank F4 (clauseDir F4 C) := by omega
      exact ⟨h4, h4.trans hcod_ub⟩
    refine ⟨hcod4, ?_⟩
    let I : Finset (Fin pf.lines.length) := Finset.univ.filter fun u => pf.lines[u.1] ∈ Clauses; let S : Fin pf.lines.length → Finset (Fin 24 → ZMod 2) := fun u => Finset.univ.filter fun x => x ∈ sheet (ZMod 2) pf.lines[u.1]
    have hcov : (Finset.univ : Finset (Fin 24 → ZMod 2)) ⊆ I.biUnion S := fun x _ => by
      obtain ⟨u, huC, hxu⟩ := refutation_inputClauses_cover_bool pf x; exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩⟩
    have hcard_le : ∀ u ∈ I, (S u).card * 16 ≤ 2 ^ 24 := fun u hu => by
      have huC : pf.lines[u.1] ∈ Clauses := (Finset.mem_filter.mp hu).2
      by_cases hne2 : (S u).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne2; have hx₀S : x₀ ∈ sheet (ZMod 2) pf.lines[u.1] := (Finset.mem_filter.mp hx₀).2
        have hne4 : (sheet F4 pf.lines[u.1]).Nonempty := ⟨fun i => algebraMap (ZMod 2) F4 (x₀ i), fun l hl => by
          have h0 : ∑ i, l.coeff i * x₀ i = l.rhs + 1 := by simpa [isFalsified, evalLin] using hx₀S l hl
          change ∑ i, algebraMap (ZMod 2) F4 (l.coeff i) * algebraMap (ZMod 2) F4 (x₀ i) = algebraMap (ZMod 2) F4 (l.rhs + 1)
          rw [← h0, map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm⟩
        have hcod := (hcod4 _ huC hne4).1; have hinv := (sheet_eq_affine_and_codim_invariance F4 pf.lines[u.1]).2.2
        have hcardS : (S u).card = 2 ^ finrank (ZMod 2) (clauseDir (ZMod 2) pf.lines[u.1]) := by
          have hbij : S u = Finset.univ.image (fun w : clauseDir (ZMod 2) pf.lines[u.1] => x₀ + w.1) := by
            ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]; rw [(sheet_eq_affine_and_codim_invariance (ZMod 2) pf.lines[u.1]).1 x₀ hx₀S]
            exact ⟨fun h => ⟨⟨x - x₀, h⟩, add_sub_cancel x₀ x⟩, fun ⟨w, hw⟩ => by rw [← hw]; simp [w.2]⟩
          rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (add_left_cancel h)), Finset.card_univ]; simpa [Nat.card_eq_fintype_card, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := clauseDir (ZMod 2) pf.lines[u.1])
        have hle : finrank F4 (clauseDir F4 pf.lines[u.1]) ≤ 24 := (Submodule.finrank_le _).trans (by simp); rw [hcardS, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne2]; simp
    have hunion : 2 ^ 24 ≤ ∑ u ∈ I, (S u).card := by
      have htot : (Finset.univ : Finset (Fin 24 → ZMod 2)).card = 2 ^ 24 := by rw [Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
      rw [← htot]; exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hmul : 2 ^ 24 * 16 ≤ I.card * 2 ^ 24 := calc
      2 ^ 24 * 16 ≤ (∑ u ∈ I, (S u).card) * 16 := Nat.mul_le_mul_right _ hunion
      _ = ∑ u ∈ I, (S u).card * 16 := Finset.sum_mul _ _ _
      _ ≤ ∑ _u ∈ I, 2 ^ 24 := Finset.sum_le_sum hcard_le
      _ = I.card * 2 ^ 24 := by simp
    rw [mul_comm] at hmul; exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  · let I' := I.filter fun α => (sheet F4 (C α)).Nonempty
    have hpick : ∀ α, ∃ z₀ : Fin 24 → F4, α ∈ I' → z₀ ∈ sheet F4 (C α) := fun α => by
      by_cases h : α ∈ I'
      · obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp h).2; exact ⟨z₀, fun _ => hz₀⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose z₀ hz₀ using hpick
    have hlb := matmul_34_sheet_cover_lb (K := F4) I' (fun α => e (z₀ α)) (fun α => (clauseDir F4 (C α)).map e.toLinearMap)
      (fun α hα => by
        obtain ⟨T, hT⟩ := havoid α (Finset.mem_filter.mp hα).1; refine ⟨T, fun w hw => ?_⟩; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
        have hz_mem : z₀ α + v ∈ sheet F4 (C α) := by rw [(sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα)]; simpa using hv
        simpa [e, map_add] using hT (z₀ α + v) hz_mem)
      (fun p => by
        obtain ⟨α, hα, hz⟩ := hcover (e.symm p); have hα' : α ∈ I' := Finset.mem_filter.mpr ⟨hα, ⟨e.symm p, hz⟩⟩; refine ⟨α, hα', ?_⟩
        have hdiff : e.symm p - z₀ α ∈ clauseDir F4 (C α) := ((sheet_eq_affine_and_codim_invariance F4 (C α)).1 (z₀ α) (hz₀ α hα') (e.symm p)).mp hz; rw [show p - e (z₀ α) = e (e.symm p - z₀ α) by rw [map_sub, e.apply_symm_apply]]
        exact Submodule.mem_map_of_mem hdiff)
    rw [F4.card_eq_four] at hlb; have h256 : (256 : ℕ) = 4 ^ 4 := by norm_num
    rw [h256]; exact hlb.trans (Finset.card_le_card (Finset.filter_subset _ I))

end Section4FrontB2MinAvoid34

end RhoFloor.Frontier.Track31
