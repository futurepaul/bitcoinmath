module

public import RhoFloor.ResXorEntropyLiftingFloor
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Track 5 Formalization — 4D-Ghost Advances & Rim Walls (`Res(⊕)`, `IP_b`, Hasse Calculus, Mod-2 Rigidity)

Zero-`sorry`, zero-custom-`axiom`, zero-`native_decide` Lean 4 formalization of the productive
mathematical **ADVANCES** and **WALLS** (guarding the rim) of Track 5:

- **Section 0:** Concrete 4-element field `F4` (with `Field F4` and `Algebra (ZMod 2) F4`) and
  characteristic-2 / `ZMod 2` linear-algebra helpers.
- **Section 1 `[ADVANCE 1]`:** Universal `K`-Ghost Tape-Seam Conservation Law (`Res(⊕)` 5-rule
  fragment + semantic weakening + `Sem-Lin`, **Theorem 1**), Coordinate Pivot-Label Cover
  (**Theorem 2**), and Pseudo-Boolean Möbius Balance Point / Signed Dipole Contraction
  (**Theorem 7**).
- **Section 2 `[ADVANCE 2]`:** Sharp Blockwise `IP_b` Symplectic Lifting with sharp `r_j < b`
  threshold and rank-`b` obstruction (**Theorem 3**), plus `K`-sound `Goldreich4` pin-to-clause
  PC degree-`≤ 4` compiler bridged onto `bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional`
  and Pang's external Corollary 1.3 as an explicit hypothesis (**Corollary 0**).
- **Section 3 `[ADVANCE 3]`:** Canonical `I_bool`-adic free-module decomposition (**Theorem 4**),
  exact 1mm tangent / 2mm mixed-curvature curl / 2mm diagonal / squarefree subset Hasse calculus
  (**Theorem 5**), and characteristic-2 Frobenius nilpotence + multilinear square expansion
  (**Theorem 6**).
- **Section 4 `[ADVANCE 4]`:** Unconditional Pure Mod-2 Integer-Lift Cut-Rank Rigidity
  (OpenAI Act II "Weight Doesn't Die" theorem: `rank_{F_2}(Y) ≤ rank_ℚ(Z)` for every integer
  lift `Z ≡ Y (mod 2)` under arbitrary even 4D ghosts `2 • G`).
- **Section 5 `[WALL 1]`:** Astra's Acyclic `IP_h` Raw-Rank Wall: exact `rank_{F_2} = h`,
  exact Walsh–Hadamard `rank_ℚ = 2^h`, exact `0/1` `IP_h` `rank_ℚ = 2^h - 1` (exponential raw
  gap `2^h - 1 - h`), alongside an explicit acyclic `h`-AND / `≤ 2h`-gate formula.
- **Section 6 `[WALL 2]`:** Rim-guarding counterexamples: omitting `K`-soundness breaks Seam
  Conservation, Astra's `n = 2` 3-leak inference-node wall, exact minimum `CoM_deg = 2` witness
  for `IP_h` (all `h ≥ 1`), Astra's acyclic `1 - 2^d` negative-dipole tree, and Astra's Theorem 6
  `q_{12}`-cancellation and jet-cutoff-blindness walls.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track5

open scoped BigOperators Classical Matrix
open RhoFloor.ProofComplexityFloor
open RhoFloor.AvoidPercolationFloor
open RhoFloor.ResXorEntropyLiftingFloor

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 0 — Concrete Field `F4` and Characteristic-2 Helpers -/

section Section0Helpers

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

theorem omega_sq_add_omega_add_one : F4.omega ^ 2 + F4.omega + 1 = 0 := by
  change mul (mul omega omega) one + omega + one = zero
  decide

theorem omega_ne_zero : F4.omega ≠ 0 := by decide
theorem omega_ne_one : F4.omega ≠ 1 := by decide
theorem omega1_sq_add_omega1_add_one : F4.omega1 ^ 2 + F4.omega1 + 1 = 0 := by
  change mul (mul omega1 omega1) one + omega1 + one = zero
  decide

end F4

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma char2_add_self {K : Type*} [Ring K] [Algebra (ZMod 2) K] (x : K) : x + x = 0 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  have h11 : (1 : K) + 1 = 0 := by
    rw [← map_one (algebraMap (ZMod 2) K), ← map_add, h2, map_zero]
  calc x + x = 1 * x + 1 * x := by rw [one_mul]
    _ = (1 + 1) * x := (add_mul 1 1 x).symm
    _ = 0 * x := by rw [h11]
    _ = 0 := zero_mul x

lemma char2_sub_eq_add {K : Type*} [Ring K] [Algebra (ZMod 2) K] (x y : K) : x - y = x + y := by
  have h := char2_add_self y
  have hneg : -y = y := eq_neg_of_add_eq_zero_left h |>.symm
  rw [sub_eq_add_neg, hneg]

lemma algebraMap_zmod2_bool {K : Type*} [Ring K] [Algebra (ZMod 2) K] (b : ZMod 2) :
    (algebraMap (ZMod 2) K b = 0 ∨ algebraMap (ZMod 2) K b = 1) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · left; simp
  · right; simp

lemma algebraMap_zmod2_pair_eq_bool {K : Type*} [Ring K] [Algebra (ZMod 2) K] (b : ZMod 2) (v : K) :
    (v = algebraMap (ZMod 2) K b ∨ v = algebraMap (ZMod 2) K (b + 1)) ↔ (v = 0 ∨ v = 1) := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_one, map_zero, or_comm]

/-- In any vector space over a field `F`, a nonzero vector admits a dual linear functional
mapping it to `1`. -/
lemma exists_dual_eq_one_of_ne_zero {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    {q : E} (hq : q ≠ 0) :
    ∃ g : E →ₗ[F] F, g q = 1 := by
  let L : Submodule F E := Submodule.span F {q}
  obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L
  let proj : E →ₗ[F] L := L.projectionOnto M hLM
  let coord : L ≃ₗ[F] F := (LinearEquiv.toSpanNonzeroSingleton F E q hq).symm
  refine ⟨coord.toLinearMap.comp proj, ?_⟩
  have hqL : q ∈ L := Submodule.subset_span (Set.mem_singleton q)
  have hproj : proj q = ⟨q, hqL⟩ := Submodule.projectionOnto_apply_left hLM ⟨q, hqL⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hproj]
  change (LinearEquiv.toSpanNonzeroSingleton F E q hq).symm ⟨q, hqL⟩ = 1
  apply (LinearEquiv.toSpanNonzeroSingleton F E q hq).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  change q = (1 : F) • q
  rw [one_smul]

/-- Separating linear functional: if `v ∉ W` in an `F`-vector space, there is `ψ : V →ₗ[F] F`
vanishing on `W` with `ψ v = 1`. -/
lemma exists_linearMap_vanishing_on_eq_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) {v : V} (hv : v ∉ W) :
    ∃ ψ : V →ₗ[F] F, (∀ w ∈ W, ψ w = 0) ∧ ψ v = 1 := by
  have hq : W.mkQ v ≠ 0 := by
    intro h
    exact hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨g, hg⟩ := exists_dual_eq_one_of_ne_zero (F := F) hq
  refine ⟨g.comp W.mkQ, ?_, hg⟩
  intro w hw
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]

/-- Extending a linear functional from a submodule `W` to the ambient vector space `V`. -/
lemma exists_linearMap_extension {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : Submodule F V) (g : W →ₗ[F] F) :
    ∃ ψ : V →ₗ[F] F, ∀ w : W, ψ w.1 = g w := by
  obtain ⟨M, hWM⟩ := Submodule.exists_isCompl W
  let proj : V →ₗ[F] W := W.projectionOnto M hWM
  refine ⟨g.comp proj, fun w => ?_⟩
  simp only [LinearMap.comp_apply]
  have hproj : proj w.1 = w := Submodule.projectionOnto_apply_left hWM w
  rw [hproj]

end Section0Helpers

/-! ## Section 1 `[ADVANCE 1]` — Seam Conservation (`Res(⊕)` / `Sem-Lin`) & Signed Dipole Contraction -/

section Section1SeamConservationAndDipoles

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
  unfold evalLin
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.add_apply, map_add, add_mul]

lemma evalLin_zero (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (z : Fin n → K) : evalLin K 0 z = 0 := by
  simp [evalLin]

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

/-- A linear-CNF axiom set `Axioms` is a `K`-sound encoding of `F` iff no axiom sheet intersects
`V_K(F)`. -/
def KSoundEncoding (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Axioms : Set (List (LinLit n))) : Prop :=
  ∀ C ∈ Axioms, sheet K C ∩ variety K F = ∅

/-- Scalar extension of `𝔽₂`-sheet inclusion to ANY field extension `K / 𝔽₂` (the algebraic core
of zero-leak semantic weakening and `Sem-Lin` in Theorem 1). -/
theorem sheet_mono_of_bool_sheet_mono (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    {D C : List (LinLit n)} (hsub : sheet (ZMod 2) D ⊆ sheet (ZMod 2) C) :
    sheet K D ⊆ sheet K C := by
  let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin D.length → ZMod 2) :=
    { toFun := fun x j => ∑ i : Fin n, (D[j]).coeff i * x i
      map_add' := fun x y => by
        ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext j; simp [Finset.mul_sum]; congr 1; ext i; ring }
  let bD : Fin D.length → ZMod 2 := fun j => (D[j]).rhs + 1
  have hmemD : ∀ x : Fin n → ZMod 2, x ∈ sheet (ZMod 2) D ↔ Φ x = bD := by
    intro x
    constructor
    · intro hx
      ext j
      have hj := hx (D[j]) (List.getElem_mem j.isLt)
      simpa [isFalsified, evalLin, Φ, bD] using hj
    · intro hΦ l hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have hjj := congrFun hΦ ⟨j, hj⟩
      simpa [isFalsified, evalLin, Φ, bD] using hjj
  by_cases hEmpty : ∃ x₀ : Fin n → ZMod 2, x₀ ∈ sheet (ZMod 2) D
  · -- Case 2: `S_{𝔽₂}(D)` is nonempty; every equation of `C` is an `𝔽₂`-linear combination of `D`
    obtain ⟨x₀, hx₀D⟩ := hEmpty
    have hx₀C : x₀ ∈ sheet (ZMod 2) C := hsub hx₀D
    intro z hzD l hlC
    let φl : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ i : Fin n, l.coeff i * x i
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          congr 1; ext i; ring }
    have hker : LinearMap.ker Φ ≤ LinearMap.ker φl := by
      intro v hv
      have hxv : x₀ + v ∈ sheet (ZMod 2) D := by
        rw [hmemD] at hx₀D ⊢
        rw [map_add, hv, add_zero, hx₀D]
      have hxvC := hsub hxv l hlC
      have hx₀Cl := hx₀C l hlC
      have h1 : φl (x₀ + v) = l.rhs + 1 := by simpa [isFalsified, evalLin, φl] using hxvC
      have h0 : φl x₀ = l.rhs + 1 := by simpa [isFalsified, evalLin, φl] using hx₀Cl
      rw [map_add, h0] at h1
      have hsub0 : (l.rhs + 1) + φl v - (l.rhs + 1) = (l.rhs + 1) - (l.rhs + 1) :=
        congrArg (· - (l.rhs + 1)) h1
      simpa [LinearMap.mem_ker] using hsub0
    -- Factor `φl` through `range Φ` and extend to `(Fin D.length → ZMod 2) →ₗ[ZMod 2] ZMod 2`
    let g_range : LinearMap.range Φ →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y => φl y.2.choose
        map_add' := fun y₁ y₂ => by
          have hd : (y₁ + y₂).2.choose - (y₁.2.choose + y₂.2.choose) ∈ LinearMap.ker Φ := by
            rw [LinearMap.mem_ker, map_sub, map_add, y₁.2.choose_spec, y₂.2.choose_spec,
              (y₁ + y₂).2.choose_spec]
            simp
          have h0 := hker hd
          rw [LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at h0
          exact h0
        map_smul' := fun c y => by
          have hd : (c • y).2.choose - c • y.2.choose ∈ LinearMap.ker Φ := by
            rw [LinearMap.mem_ker, map_sub, map_smul, y.2.choose_spec, (c • y).2.choose_spec]
            simp
          have h0 := hker hd
          rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at h0
          exact h0 }
    obtain ⟨ψ, hψ⟩ := exists_linearMap_extension (LinearMap.range Φ) g_range
    have hψΦ : ∀ v : Fin n → ZMod 2, ψ (Φ v) = φl v := by
      intro v
      have h1 := hψ ⟨Φ v, ⟨v, rfl⟩⟩
      dsimp only [g_range, LinearMap.coe_mk, AddHom.coe_mk] at h1
      have hd : (⟨Φ v, ⟨v, rfl⟩⟩ : LinearMap.range Φ).2.choose - v ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker, map_sub, (⟨Φ v, ⟨v, rfl⟩⟩ : LinearMap.range Φ).2.choose_spec,
          sub_self]
      have h0 := hker hd
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h0
      exact h1.trans h0
    let w : Fin D.length → ZMod 2 := fun j => ψ (Pi.single j 1)
    have hψ_eval : ∀ y : Fin D.length → ZMod 2, ψ y = ∑ j : Fin D.length, w j * y j := by
      intro y
      have hy : y = ∑ j : Fin D.length, y j • Pi.single j (1 : ZMod 2) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hcoeff : ∀ i : Fin n, l.coeff i = ∑ j : Fin D.length, w j * (D[j]).coeff i := by
      intro i
      have hi := hψΦ (Pi.single i 1)
      rw [hψ_eval] at hi
      have hφi : φl (Pi.single i 1) = l.coeff i := by
        simp [φl, Pi.single_apply]
      have hΦi : ∀ j : Fin D.length, Φ (Pi.single i 1) j = (D[j]).coeff i := by
        intro j; simp [Φ, Pi.single_apply]
      rw [hφi] at hi
      simpa [hΦi] using hi.symm
    have hrhs : l.rhs + 1 = ∑ j : Fin D.length, w j * ((D[j]).rhs + 1) := by
      have hx := hψΦ x₀
      rw [hψ_eval, (hmemD x₀).mp hx₀D] at hx
      have hφx : φl x₀ = l.rhs + 1 := by simpa [isFalsified, evalLin, φl] using hx₀C l hlC
      rw [hφx] at hx
      simpa [bD] using hx.symm
    change evalLin K l.coeff z = algebraMap (ZMod 2) K (l.rhs + 1)
    calc evalLin K l.coeff z
        = ∑ i : Fin n, algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * (D[j]).coeff i) * z i := by
            unfold evalLin
            refine Finset.sum_congr rfl fun i _ => by rw [hcoeff i]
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
            refine Finset.sum_congr rfl fun j _ => ?_
            have hzj := hzD (D[j]) (List.getElem_mem j.isLt)
            rw [hzj]
      _ = algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * ((D[j]).rhs + 1)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
      _ = algebraMap (ZMod 2) K (l.rhs + 1) := by rw [← hrhs]
  · -- Case 1: `S_{𝔽₂}(D) = ∅`, so `bD ∉ range Φ`, hence `0 = 1` over `K`
    have hbD : bD ∉ LinearMap.range Φ := by
      rintro ⟨x₀, hx₀⟩
      exact hEmpty ⟨x₀, (hmemD x₀).mpr hx₀⟩
    obtain ⟨ψ, hψ0, hψ1⟩ := exists_linearMap_vanishing_on_eq_one (LinearMap.range Φ) hbD
    let w : Fin D.length → ZMod 2 := fun j => ψ (Pi.single j 1)
    have hψ_eval : ∀ y : Fin D.length → ZMod 2, ψ y = ∑ j : Fin D.length, w j * y j := by
      intro y
      have hy : y = ∑ j : Fin D.length, y j • Pi.single j (1 : ZMod 2) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have h0coeff : ∀ i : Fin n, ∑ j : Fin D.length, w j * (D[j]).coeff i = 0 := by
      intro i
      have hi := hψ0 (Φ (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
      rw [hψ_eval] at hi
      have hΦi : ∀ j : Fin D.length, Φ (Pi.single i 1) j = (D[j]).coeff i := by
        intro j; simp [Φ, Pi.single_apply]
      simpa [hΦi] using hi
    have h1rhs : ∑ j : Fin D.length, w j * ((D[j]).rhs + 1) = 1 := by
      rw [← hψ_eval bD]
      exact hψ1
    intro z hzD
    exfalso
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
              refine Finset.sum_congr rfl fun j _ => ?_
              have hzj := hzD (D[j]) (List.getElem_mem j.isLt)
              rw [hzj]
        _ = algebraMap (ZMod 2) K (∑ j : Fin D.length, w j * ((D[j]).rhs + 1)) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [map_mul]
        _ = 1 := by rw [h1rhs, map_one]
    exact zero_ne_one hzero

/-- Exact local leak equality for the `res` rule (Theorem 1(1a)). -/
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
    · apply hnot; right
      refine ⟨?_, hz2⟩
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, map_zero]
      exact h0
    · apply hnot; left
      refine ⟨?_, hz1⟩
      rw [zero_add, map_one]
      exact h1
  · rintro ⟨⟨hzV, hz1, hz2⟩, hnb⟩
    refine ⟨⟨hzV, hz1, hz2⟩, ?_⟩
    rintro (⟨hp, _⟩ | ⟨hq, _⟩)
    · rw [zero_add, map_one] at hp
      exact hnb (Or.inr hp)
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, map_zero] at hq
      exact hnb (Or.inl hq)

/-- Exact local leak equality for the `lin` rule (Theorem 1(1b)). -/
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
    rw [evalLin_add] at hsum
    intro hbool
    rw [← algebraMap_zmod2_pair_eq_bool b₁] at hbool
    apply hnot
    rcases hbool with hb₁ | hb₁'
    · right
      refine ⟨?_, hz2⟩
      have h2 : evalLin K L₂ z = algebraMap (ZMod 2) K (b₁ + b₂ + 1) + evalLin K L₁ z := by
        have h' := congrArg (· + evalLin K L₁ z) hsum
        have hcancel : evalLin K L₁ z + evalLin K L₂ z + evalLin K L₁ z = evalLin K L₂ z := by
          calc evalLin K L₁ z + evalLin K L₂ z + evalLin K L₁ z
              = (evalLin K L₁ z + evalLin K L₁ z) + evalLin K L₂ z := by ring
            _ = 0 + evalLin K L₂ z := by rw [char2_add_self]
            _ = evalLin K L₂ z := zero_add _
        rw [hcancel] at h'
        exact h'
      rw [h2, hb₁, ← map_add]
      congr 1
      have : b₁ + b₂ + 1 + b₁ = b₂ + 1 := by
        calc b₁ + b₂ + 1 + b₁ = (b₁ + b₁) + (b₂ + 1) := by ring
          _ = 0 + (b₂ + 1) := by rw [char2_add_self]
          _ = b₂ + 1 := zero_add _
      exact this
    · left
      exact ⟨hb₁', hz1⟩
  · rintro ⟨⟨hzV, hsum, hz1, hz2⟩, hnb⟩
    refine ⟨⟨hzV, hsum, hz1, hz2⟩, ?_⟩
    rw [evalLin_add] at hsum
    rintro (⟨hp, _⟩ | ⟨hq, _⟩)
    · apply hnb
      rw [← algebraMap_zmod2_pair_eq_bool b₁]
      right; exact hp
    · apply hnb
      rw [← algebraMap_zmod2_pair_eq_bool b₁]
      left
      have h1 : evalLin K L₁ z = algebraMap (ZMod 2) K (b₁ + b₂ + 1) + evalLin K L₂ z := by
        have h' := congrArg (· + evalLin K L₂ z) hsum
        have hcancel : evalLin K L₁ z + evalLin K L₂ z + evalLin K L₂ z = evalLin K L₁ z := by
          calc evalLin K L₁ z + evalLin K L₂ z + evalLin K L₂ z
              = evalLin K L₁ z + (evalLin K L₂ z + evalLin K L₂ z) := by ring
            _ = evalLin K L₁ z + 0 := by rw [char2_add_self]
            _ = evalLin K L₁ z := add_zero _
        rw [hcancel] at h'
        exact h'
      rw [h1, hq, ← map_add]
      congr 1
      have : b₁ + b₂ + 1 + (b₂ + 1) = b₁ := by
        calc b₁ + b₂ + 1 + (b₂ + 1) = b₁ + ((b₂ + 1) + (b₂ + 1)) := by ring
          _ = b₁ + 0 := by rw [char2_add_self]
          _ = b₁ := add_zero _
      exact this

/-- Exact local leak trichotomy / equality for sound two-premise semantic inference (`Sem-Lin`,
Theorem 1(1d)): either zero leaks (`S_K(C) ⊆ S_K(Cp) ∪ S_K(Cq)`), OR there exists an implicit
separating `𝔽₂`-linear form `L` such that the leak equals `{z ∈ V_K(F) ∩ S_K(C) | L(z) ∉ 𝔽₂}`. -/
theorem leak_sem2_eq (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (Cp Cq C : List (LinLit n))
    (hsem : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cp ∪ sheet (ZMod 2) Cq) :
    sheet K C ⊆ sheet K Cp ∪ sheet K Cq ∨
      ∃ L : Fin n → ZMod 2,
        (variety K F ∩ sheet K C) \ (sheet K Cp ∪ sheet K Cq) =
          { z ∈ variety K F ∩ sheet K C | ¬ isBooleanVal K (evalLin K L z) } := by
  by_cases hCp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cp
  · left
    exact (sheet_mono_of_bool_sheet_mono K hCp).trans Set.subset_union_left
  by_cases hCq : sheet (ZMod 2) C ⊆ sheet (ZMod 2) Cq
  · left
    exact (sheet_mono_of_bool_sheet_mono K hCq).trans Set.subset_union_right
  -- Both `B₁ = S₂(C) ∩ S₂(Cp)` and `B₂ = S₂(C) ∩ S₂(Cq)` are nonempty proper affine subspaces of `S₂(C)`.
  right
  have hnotCp : ∃ x₂, x₂ ∈ sheet (ZMod 2) C ∧ x₂ ∉ sheet (ZMod 2) Cp := by
    by_contra h; push Not at h; exact hCp h
  have hnotCq : ∃ x₁, x₁ ∈ sheet (ZMod 2) C ∧ x₁ ∉ sheet (ZMod 2) Cq := by
    by_contra h; push Not at h; exact hCq h
  obtain ⟨x₂, hx₂C, hx₂nCp⟩ := hnotCp
  obtain ⟨x₁, hx₁C, hx₁nCq⟩ := hnotCq
  have hx₂Cq : x₂ ∈ sheet (ZMod 2) Cq := (hsem hx₂C).resolve_left hx₂nCp
  have hx₁Cp : x₁ ∈ sheet (ZMod 2) Cp := (hsem hx₁C).resolve_right hx₁nCq
  -- Direction subspaces of `C`, `C ++ Cp`, `C ++ Cq`
  let mkSub : List (LinLit n) → Submodule (ZMod 2) (Fin n → ZMod 2) := fun D =>
    { carrier := { v | ∀ l ∈ D, (∑ i : Fin n, l.coeff i * v i) = 0 }
      add_mem' := fun {u v} hu hv l hl => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu l hl, hv l hl, add_zero]
      zero_mem' := fun l _ => by simp
      smul_mem' := fun c {v} hv l hl => by
        simp only [Pi.smul_apply, smul_eq_mul]
        have : ∑ i : Fin n, l.coeff i * (c * v i) = c * ∑ i : Fin n, l.coeff i * v i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hv l hl, mul_zero] }
  let W := mkSub C
  let W₁ := mkSub (C ++ Cp)
  let W₂ := mkSub (C ++ Cq)
  have hsheet_shift : ∀ (D : List (LinLit n)) {a : Fin n → ZMod 2}, a ∈ sheet (ZMod 2) D →
      ∀ x : Fin n → ZMod 2, x ∈ sheet (ZMod 2) D ↔ x - a ∈ mkSub D := by
    intro D a ha x
    constructor
    · intro hx l hl
      have h1 : (∑ i, l.coeff i * x i) = l.rhs + 1 := by simpa [isFalsified, evalLin] using hx l hl
      have h0 : (∑ i, l.coeff i * a i) = l.rhs + 1 := by simpa [isFalsified, evalLin] using ha l hl
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h0, sub_self]
    · intro hsub l hl
      have hd : (∑ i, l.coeff i * (x i - a i)) = 0 := hsub l hl
      have h0 : (∑ i, l.coeff i * a i) = l.rhs + 1 := by simpa [isFalsified, evalLin] using ha l hl
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hd
      change (∑ i, algebraMap (ZMod 2) (ZMod 2) (l.coeff i) * x i) =
        algebraMap (ZMod 2) (ZMod 2) (l.rhs + 1)
      simpa using hd.trans h0
  have hW₁_le : W₁ ≤ W := fun v hv l hl => hv l (List.mem_append_left _ hl)
  have hW₂_le : W₂ ≤ W := fun v hv l hl => hv l (List.mem_append_left _ hl)
  have hx₁_in_1 : x₁ ∈ sheet (ZMod 2) (C ++ Cp) := by
    rw [sheet_append]; exact ⟨hx₁C, hx₁Cp⟩
  have hx₂_in_2 : x₂ ∈ sheet (ZMod 2) (C ++ Cq) := by
    rw [sheet_append]; exact ⟨hx₂C, hx₂Cq⟩
  have hW₁_lt : W₁ < W := by
    refine lt_of_le_of_ne hW₁_le ?_
    intro hEq
    have hdiff : x₂ - x₁ ∈ W := (hsheet_shift C hx₁C x₂).mp hx₂C
    rw [← hEq] at hdiff
    have hx₂1 := (hsheet_shift (C ++ Cp) hx₁_in_1 x₂).mpr hdiff
    rw [sheet_append] at hx₂1
    exact hx₂nCp hx₂1.2
  have hW₂_lt : W₂ < W := by
    refine lt_of_le_of_ne hW₂_le ?_
    intro hEq
    have hdiff : x₁ - x₂ ∈ W := (hsheet_shift C hx₂C x₁).mp hx₁C
    rw [← hEq] at hdiff
    have hx₁2 := (hsheet_shift (C ++ Cq) hx₂_in_2 x₁).mpr hdiff
    rw [sheet_append] at hx₁2
    exact hx₁nCq hx₁2.2
  -- Counting over `𝔽₂`: strict subspaces of `W` have cardinality `≤ |W| / 2`, forcing `|W₁|=|W₂|=|W|/2` and `W₁ ∩ W₂`-disjointness of cosets!
  have hcard_lt : ∀ {U : Submodule (ZMod 2) (Fin n → ZMod 2)}, U < W →
      2 * Fintype.card U ≤ Fintype.card W := by
    intro U hU
    have hfin : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) W :=
      Submodule.finrank_lt_finrank_of_lt hU
    have h1 : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
      simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    have h2 : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
      simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    rw [h1, h2]
    have hpow : 2 ^ (Module.finrank (ZMod 2) U + 1) ≤ 2 ^ Module.finrank (ZMod 2) W :=
      Nat.pow_le_pow_right (by omega) hfin
    simpa [pow_succ, mul_comm] using hpow
  have hc1 := hcard_lt hW₁_lt
  have hc2 := hcard_lt hW₂_lt
  -- Every `w ∈ W` yields `x₁ + w ∈ S₂(C) ⊆ S₂(Cp) ∪ S₂(Cq)`, so `W` is covered by `W₁` and `(x₂ - x₁) + W₂`!
  let S_W : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ W)
  let S_1 : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ∈ W₁)
  let S_2 : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun v => v - (x₂ - x₁) ∈ W₂)
  have hcover : S_W ⊆ S_1 ∪ S_2 := by
    intro v hv
    simp only [S_W, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hx : x₁ + v ∈ sheet (ZMod 2) C := by
      rw [hsheet_shift C hx₁C]; simpa using hv
    rcases hsem hx with h1 | h2
    · apply Finset.mem_union_left
      simp only [S_1, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1' : x₁ + v ∈ sheet (ZMod 2) (C ++ Cp) := by rw [sheet_append]; exact ⟨hx, h1⟩
      have := (hsheet_shift (C ++ Cp) hx₁_in_1 (x₁ + v)).mp h1'
      simpa using this
    · apply Finset.mem_union_right
      simp only [S_2, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2' : x₁ + v ∈ sheet (ZMod 2) (C ++ Cq) := by rw [sheet_append]; exact ⟨hx, h2⟩
      have := (hsheet_shift (C ++ Cq) hx₂_in_2 (x₁ + v)).mp h2'
      have heq : x₁ + v - x₂ = v - (x₂ - x₁) := by abel
      rwa [heq] at this
  have hcard_SW : S_W.card = Fintype.card W := by
    simpa [S_W] using (Fintype.card_subtype (· ∈ W)).symm
  have hcard_S1 : S_1.card = Fintype.card W₁ := by
    simpa [S_1] using (Fintype.card_subtype (· ∈ W₁)).symm
  have hcard_S2 : S_2.card = Fintype.card W₂ := by
    have hbij : S_2 = (Finset.univ.filter (· ∈ W₂)).image (fun u => u + (x₂ - x₁)) := by
      ext v
      simp only [S_2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv; exact ⟨v - (x₂ - x₁), hv, sub_add_cancel v (x₂ - x₁)⟩
      · rintro ⟨u, hu, rfl⟩; simpa using hu
    rw [hbij, Finset.card_image_of_injective _ (add_left_injective _)]
    simpa using (Fintype.card_subtype (· ∈ W₂)).symm
  have hdisj : Disjoint S_1 S_2 := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hpos : 0 < (S_1 ∩ S_2).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hsum := Finset.card_union_add_card_inter S_1 S_2
    have hle : S_W.card ≤ (S_1 ∪ S_2).card := Finset.card_le_card hcover
    rw [hcard_SW] at hle
    rw [hcard_S1, hcard_S2] at hsum
    omega
  have hcard_eq1 : 2 * Fintype.card W₁ = Fintype.card W := by
    have hle : S_W.card ≤ S_1.card + S_2.card :=
      (Finset.card_le_card hcover).trans (Finset.card_union_le S_1 S_2)
    rw [hcard_SW, hcard_S1, hcard_S2] at hle
    omega
  have hfin1 : Module.finrank (ZMod 2) W₁ + 1 = Module.finrank (ZMod 2) W := by
    have h1 : Fintype.card W₁ = 2 ^ Module.finrank (ZMod 2) W₁ := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W₁)
      simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    have h2 : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
      simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    rw [h1, h2] at hcard_eq1
    have hpow : 2 ^ (Module.finrank (ZMod 2) W₁ + 1) = 2 ^ Module.finrank (ZMod 2) W := by
      simpa [pow_succ, mul_comm] using hcard_eq1
    exact Nat.pow_right_injective (by norm_num) hpow
  -- Prove `W₁ = W₂` (if `W₁ ≠ W₂`, then `W₁ ⊔ W₂ = W`, forcing `S_1 ∩ S_2 ≠ ∅`)
  have hW_eq : W₁ = W₂ := by
    by_contra hne
    have hsup_gt : W₁ < W₁ ⊔ W₂ := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro hEq
      have h2le1 : W₂ ≤ W₁ := le_sup_right.trans hEq.symm.le
      have hc21 : Fintype.card W₂ ≤ Fintype.card W₁ := by
        have := Submodule.finrank_mono h2le1
        have ha : Fintype.card W₁ = 2 ^ Module.finrank (ZMod 2) W₁ := by
          have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W₁)
          simpa [Nat.card_eq_fintype_card, ZMod.card] using this
        have hb : Fintype.card W₂ = 2 ^ Module.finrank (ZMod 2) W₂ := by
          have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W₂)
          simpa [Nat.card_eq_fintype_card, ZMod.card] using this
        rw [ha, hb]; exact Nat.pow_le_pow_right (by omega) this
      have hEq' : W₂ = W₁ := by
        apply Submodule.eq_of_le_of_finrank_eq h2le1
        have hle : S_W.card ≤ S_1.card + S_2.card :=
          (Finset.card_le_card hcover).trans (Finset.card_union_le S_1 S_2)
        rw [hcard_SW, hcard_S1, hcard_S2] at hle
        have hc2_eq : Fintype.card W₂ = Fintype.card W₁ := by omega
        have ha : Fintype.card W₁ = 2 ^ Module.finrank (ZMod 2) W₁ := by
          have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W₁)
          simpa [Nat.card_eq_fintype_card, ZMod.card] using this
        have hb : Fintype.card W₂ = 2 ^ Module.finrank (ZMod 2) W₂ := by
          have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W₂)
          simpa [Nat.card_eq_fintype_card, ZMod.card] using this
        rw [ha, hb] at hc2_eq
        exact Nat.pow_right_injective (by norm_num) hc2_eq
      exact hne hEq'.symm
    have hsup_eq : W₁ ⊔ W₂ = W := by
      apply Submodule.eq_of_le_of_finrank_eq (sup_le hW₁_le hW₂_le)
      have hgt := Submodule.finrank_lt_finrank_of_lt hsup_gt
      have hle := Submodule.finrank_mono (sup_le hW₁_le hW₂_le)
      omega
    have hdiffW : x₂ - x₁ ∈ W₁ ⊔ W₂ := by
      rw [hsup_eq]; exact (hsheet_shift C hx₁C x₂).mp hx₂C
    obtain ⟨w₁, hw₁, w₂, hw₂, hsum⟩ := Submodule.mem_sup.mp hdiffW
    have hw₁_S1 : w₁ ∈ S_1 := by simp [S_1, hw₁]
    have hw₁_S2 : w₁ ∈ S_2 := by
      simp only [S_2, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : w₁ - (x₂ - x₁) = -w₂ := by rw [← hsum]; abel
      rw [heq]; exact W₂.neg_mem hw₂
    exact Finset.disjoint_left.mp hdisj hw₁_S1 hw₁_S2
  -- Construct the separating linear functional `ψ` vanishing on `W₁` with `ψ (x₂ - x₁) = 1`
  have hdiff_notin : x₂ - x₁ ∉ W₁ := by
    intro hmem
    have hx₂1 := (hsheet_shift (C ++ Cp) hx₁_in_1 x₂).mpr hmem
    rw [sheet_append] at hx₂1
    exact hx₂nCp hx₂1.2
  obtain ⟨ψ, hψW₁, hψdiff⟩ := exists_linearMap_vanishing_on_eq_one W₁ hdiff_notin
  let L : Fin n → ZMod 2 := fun i => ψ (Pi.single i 1)
  have hψ_eval : ∀ x : Fin n → ZMod 2, ψ x = ∑ i : Fin n, L i * x i := by
    intro x
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let b₁ : ZMod 2 := ψ x₁
  have hψx₂ : ψ x₂ = b₁ + 1 := by
    have h := map_sub ψ x₂ x₁
    rw [hψdiff] at h
    have : ψ x₂ - ψ x₁ = 1 := h.symm
    have hadd := congrArg (· + ψ x₁) this
    simpa [b₁, add_comm] using hadd
  -- Over `𝔽₂`, `S₂(C ++ Cp) = S₂(⟨L, b₁ + 1⟩ :: C)` and `S₂(C ++ Cq) = S₂(⟨L, b₁⟩ :: C)`!
  have hB1_eq : sheet (ZMod 2) (C ++ Cp) = sheet (ZMod 2) (⟨L, b₁ + 1⟩ :: C) := by
    ext x
    rw [sheet_cons]
    constructor
    · intro hx
      have hxC : x ∈ sheet (ZMod 2) C := (sheet_append (ZMod 2) C Cp ▸ hx).1
      have hd : x - x₁ ∈ W₁ := (hsheet_shift (C ++ Cp) hx₁_in_1 x).mp hx
      refine ⟨?_, hxC⟩
      change (∑ i, algebraMap (ZMod 2) (ZMod 2) (L i) * x i) =
        algebraMap (ZMod 2) (ZMod 2) (b₁ + 1 + 1)
      have hb11 : b₁ + 1 + 1 = b₁ := by
        calc b₁ + 1 + 1 = b₁ + (1 + 1) := by ring
          _ = b₁ + 0 := by rw [char2_add_self]
          _ = b₁ := add_zero _
      rw [hb11]
      have hψ0 := hψW₁ (x - x₁) hd
      rw [map_sub, sub_eq_zero] at hψ0
      simpa [hψ_eval, b₁] using hψ0
    · rintro ⟨hLx, hxC⟩
      have hψx : ψ x = b₁ := by
        have hb11 : b₁ + 1 + 1 = b₁ := by
          calc b₁ + 1 + 1 = b₁ + (1 + 1) := by ring
            _ = b₁ + 0 := by rw [char2_add_self]
            _ = b₁ := add_zero _
        have hLx' : (∑ i, L i * x i) = b₁ + 1 + 1 := by simpa [isFalsified, evalLin] using hLx
        rw [hψ_eval, hLx', hb11]
      rcases hsem hxC with h1 | h2
      · rw [sheet_append]; exact ⟨hxC, h1⟩
      · exfalso
        have h2' : x ∈ sheet (ZMod 2) (C ++ Cq) := by rw [sheet_append]; exact ⟨hxC, h2⟩
        have hd2 : x - x₂ ∈ W₂ := (hsheet_shift (C ++ Cq) hx₂_in_2 x).mp h2'
        rw [← hW_eq] at hd2
        have hψ0 := hψW₁ (x - x₂) hd2
        rw [map_sub, sub_eq_zero, hψx, hψx₂] at hψ0
        have : (0 : ZMod 2) = 1 := by
          have := congrArg (· - b₁) hψ0
          simp at this
        exact zero_ne_one this
  have hB2_eq : sheet (ZMod 2) (C ++ Cq) = sheet (ZMod 2) (⟨L, b₁⟩ :: C) := by
    ext x
    rw [sheet_cons]
    constructor
    · intro hx
      have hxC : x ∈ sheet (ZMod 2) C := (sheet_append (ZMod 2) C Cq ▸ hx).1
      have hd : x - x₂ ∈ W₂ := (hsheet_shift (C ++ Cq) hx₂_in_2 x).mp hx
      rw [← hW_eq] at hd
      refine ⟨?_, hxC⟩
      have hψ0 := hψW₁ (x - x₂) hd
      rw [map_sub, sub_eq_zero, hψx₂] at hψ0
      change (∑ i, algebraMap (ZMod 2) (ZMod 2) (L i) * x i) =
        algebraMap (ZMod 2) (ZMod 2) (b₁ + 1)
      simpa [hψ_eval] using hψ0
    · rintro ⟨hLx, hxC⟩
      have hψx : ψ x = b₁ + 1 := by
        have hLx' : (∑ i, L i * x i) = b₁ + 1 := by simpa [isFalsified, evalLin] using hLx
        rw [hψ_eval, hLx']
      rcases hsem hxC with h1 | h2
      · exfalso
        have h1' : x ∈ sheet (ZMod 2) (C ++ Cp) := by rw [sheet_append]; exact ⟨hxC, h1⟩
        have hd1 : x - x₁ ∈ W₁ := (hsheet_shift (C ++ Cp) hx₁_in_1 x).mp h1'
        have hψ0 := hψW₁ (x - x₁) hd1
        rw [map_sub, sub_eq_zero, hψx] at hψ0
        have : (1 : ZMod 2) = 0 := by
          have := congrArg (· - b₁) hψ0
          simp [b₁] at this
        exact one_ne_zero this
      · rw [sheet_append]; exact ⟨hxC, h2⟩
  -- Scalar-extend both equalities to `K`!
  have hKB1 : sheet K (C ++ Cp) = sheet K (⟨L, b₁ + 1⟩ :: C) :=
    Set.Subset.antisymm
      (sheet_mono_of_bool_sheet_mono K hB1_eq.le)
      (sheet_mono_of_bool_sheet_mono K hB1_eq.ge)
  have hKB2 : sheet K (C ++ Cq) = sheet K (⟨L, b₁⟩ :: C) :=
    Set.Subset.antisymm
      (sheet_mono_of_bool_sheet_mono K hB2_eq.le)
      (sheet_mono_of_bool_sheet_mono K hB2_eq.ge)
  refine ⟨L, ?_⟩
  ext z
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, isBooleanVal]
  constructor
  · rintro ⟨⟨hzV, hzC⟩, hnot⟩
    refine ⟨⟨hzV, hzC⟩, ?_⟩
    rw [← algebraMap_zmod2_pair_eq_bool b₁]
    rintro (h0 | h1)
    · apply hnot; left
      have hz1 : z ∈ sheet K (⟨L, b₁ + 1⟩ :: C) := by
        rw [sheet_cons]; refine ⟨?_, hzC⟩
        change evalLin K L z = algebraMap (ZMod 2) K (b₁ + 1 + 1)
        have hb11 : b₁ + 1 + 1 = b₁ := by
          calc b₁ + 1 + 1 = b₁ + (1 + 1) := by ring
            _ = b₁ + 0 := by rw [char2_add_self]
            _ = b₁ := add_zero _
        rw [hb11]; exact h0
      rw [← hKB1, sheet_append] at hz1
      exact hz1.2
    · apply hnot; right
      have hz2 : z ∈ sheet K (⟨L, b₁⟩ :: C) := by
        rw [sheet_cons]; exact ⟨h1, hzC⟩
      rw [← hKB2, sheet_append] at hz2
      exact hz2.2
  · rintro ⟨⟨hzV, hzC⟩, hnb⟩
    refine ⟨⟨hzV, hzC⟩, ?_⟩
    rintro (hzCp | hzCq)
    · apply hnb
      rw [← algebraMap_zmod2_pair_eq_bool b₁]; left
      have hz1 : z ∈ sheet K (C ++ Cp) := by rw [sheet_append]; exact ⟨hzC, hzCp⟩
      rw [hKB1, sheet_cons] at hz1
      have h1 : evalLin K L z = algebraMap (ZMod 2) K (b₁ + 1 + 1) := hz1.1
      have hb11 : b₁ + 1 + 1 = b₁ := by
        calc b₁ + 1 + 1 = b₁ + (1 + 1) := by ring
          _ = b₁ + 0 := by rw [char2_add_self]
          _ = b₁ := add_zero _
      rwa [hb11] at h1
    · apply hnb
      rw [← algebraMap_zmod2_pair_eq_bool b₁]; right
      have hz2 : z ∈ sheet K (C ++ Cq) := by rw [sheet_append]; exact ⟨hzC, hzCq⟩
      rw [hKB2, sheet_cons] at hz2
      exact hz2.1

/-- Unified `Res(⊕)` / `Sem-Lin` derivation step covering our 5-rule fragment AND standard
Itsykson–Sokolov semantic weakening and sound two-premise inference. -/
inductive GhostRefStep (n : ℕ) (Axioms : Set (List (LinLit n)))
    (lines : List (List (LinLit n))) (idx : ℕ) (C : List (LinLit n)) : Prop where
  | axiom_ (hC : C ∈ Axioms) : GhostRefStep n Axioms lines idx C
  | em (L : Fin n → ZMod 2) (hC : C = [⟨L, 0⟩, ⟨L, 1⟩]) : GhostRefStep n Axioms lines idx C
  | dropFalse (C₁ : List (LinLit n)) (p : ℕ) (hp : p < idx) (hp_lt : p < lines.length)
      (hp_eq : lines[p] = ⟨0, 1⟩ :: C₁) (hC : C = C₁) : GhostRefStep n Axioms lines idx C
  | semWeak (p : ℕ) (hp : p < idx) (hp_lt : p < lines.length)
      (himp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) lines[p]) : GhostRefStep n Axioms lines idx C
  | res (L : Fin n → ZMod 2) (C₁ C₂ : List (LinLit n)) (p q : ℕ)
      (hp : p < idx) (hq : q < idx) (hp_lt : p < lines.length) (hq_lt : q < lines.length)
      (hp_eq : lines[p] = ⟨L, 0⟩ :: C₁) (hq_eq : lines[q] = ⟨L, 1⟩ :: C₂)
      (hC : C = C₁ ++ C₂) : GhostRefStep n Axioms lines idx C
  | lin (L₁ L₂ : Fin n → ZMod 2) (b₁ b₂ : ZMod 2) (C₁ C₂ : List (LinLit n)) (p q : ℕ)
      (hp : p < idx) (hq : q < idx) (hp_lt : p < lines.length) (hq_lt : q < lines.length)
      (hp_eq : lines[p] = ⟨L₁, b₁⟩ :: C₁) (hq_eq : lines[q] = ⟨L₂, b₂⟩ :: C₂)
      (hC : C = ⟨L₁ + L₂, b₁ + b₂⟩ :: (C₁ ++ C₂)) : GhostRefStep n Axioms lines idx C
  | sem2 (p q : ℕ) (hp : p < idx) (hq : q < idx)
      (hp_lt : p < lines.length) (hq_lt : q < lines.length)
      (himp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) lines[p] ∪ sheet (ZMod 2) lines[q]) :
      GhostRefStep n Axioms lines idx C

/-- Predicate identifying a binary inference step (`res`, `lin`, or `sem2`) with parents `(p, q)`
justifying line `idx` of a refutation. -/
def IsBinaryGhostStep {n : ℕ} (lines : List (List (LinLit n))) (idx p q : ℕ) : Prop :=
  p < idx ∧ q < idx ∧ ∃ (hp : p < lines.length) (hq : q < lines.length) (hidx : idx < lines.length),
    sheet (ZMod 2) lines[idx] ⊆ sheet (ZMod 2) lines[p] ∪ sheet (ZMod 2) lines[q]

/-- A DAG refutation of `Axioms` ending in the empty clause `[]`. -/
structure GhostRefutation (n : ℕ) (Axioms : Set (List (LinLit n))) where
  lines : List (List (LinLit n))
  valid : ∀ (idx : ℕ) (hidx : idx < lines.length), GhostRefStep n Axioms lines idx lines[idx]
  refutes : lines.getLast? = some []

/-- **`[ADVANCE 1A]` Theorem 1 (Universal `K`-Ghost Tape-Seam Conservation Law):**
For ANY field extension `K / 𝔽₂`, ANY `K`-sound encoding `Axioms` of `F`, and ANY DAG refutation
`pf` (in the 5-rule fragment, standard Itsykson–Sokolov `Res(⊕)`, or `Sem-Lin`), EVERY `K`-root
`z ∈ V_K(F)` must leak out at some binary inference step `u` (with parents `p, q < u`), where
it enters `S_K(C_u)` without lying in `S_K(C_p) ∪ S_K(C_q)`, and an explicit non-Boolean linear
form `L(z) ∉ 𝔽₂` witnesses the seam! -/
theorem seam_conservation_cover (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Axioms : Set (List (LinLit n)))
    (hsound : KSoundEncoding K F Axioms)
    (pf : GhostRefutation n Axioms) :
    ∀ z ∈ variety K F,
      ∃ (u : ℕ) (hu : u < pf.lines.length) (p q : ℕ) (hp : p < pf.lines.length)
        (hq : q < pf.lines.length) (L : Fin n → ZMod 2),
        p < u ∧ q < u ∧
        IsBinaryGhostStep pf.lines u p q ∧
        z ∈ (variety K F ∩ sheet K pf.lines[u]) \ (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) ∧
        ¬ isBooleanVal K (evalLin K L z) := by
  intro z hzV
  -- Existence of some index `u` with `z ∈ sheet K pf.lines[u]` (the final line is `[]`).
  have hne : pf.lines ≠ [] := by
    intro h
    have href := pf.refutes
    rw [h] at href
    simp at href
  have hlast_idx : pf.lines.length - 1 < pf.lines.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  have hlast_eq : pf.lines[pf.lines.length - 1]'hlast_idx = [] := by
    have h1 := List.getLast?_eq_some_getLast hne
    rw [pf.refutes] at h1
    have h2 : pf.lines.getLast hne = [] := Option.some.inj h1.symm
    rwa [List.getLast_eq_getElem] at h2
  have hex : ∃ u : ℕ, ∃ hu : u < pf.lines.length, z ∈ sheet K pf.lines[u] :=
    ⟨pf.lines.length - 1, hlast_idx, by rw [hlast_eq, sheet_nil]; trivial⟩
  -- Take the earliest occurrence `u* = Nat.find hex`.
  let u := Nat.find hex
  have hu_spec : ∃ hu : u < pf.lines.length, z ∈ sheet K pf.lines[u] := Nat.find_spec hex
  obtain ⟨hu, hzu⟩ := hu_spec
  have hmin : ∀ j < u, ∀ hj : j < pf.lines.length, z ∉ sheet K pf.lines[j] := fun j hj hjlt hzj =>
    Nat.find_min hex hj ⟨hjlt, hzj⟩
  -- Inspect the rule justifying line `u`.
  rcases pf.valid u hu with
    hC | ⟨L, hC⟩ | ⟨C₁, p, hp, hp_lt, hp_eq, hC⟩ | ⟨p, hp, hp_lt, himp⟩ |
    ⟨L, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨L₁, L₂, b₁, b₂, C₁, C₂, p, q, hp, hq, hp_lt, hq_lt, hp_eq, hq_eq, hC⟩ |
    ⟨p, q, hp, hq, hp_lt, hq_lt, himp⟩
  · -- axiom
    exfalso
    have hdisj := hsound _ hC
    have : z ∈ sheet K pf.lines[u] ∩ variety K F := ⟨hzu, hzV⟩
    rw [hdisj] at this
    exact this
  · -- em
    exfalso
    rw [hC, sheet_cons, sheet_cons, sheet_nil] at hzu
    have h0 : evalLin K L z = 1 := by
      have := hzu.1; simpa [isFalsified] using this
    have h1 : evalLin K L z = 0 := by
      have := hzu.2.1
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa [isFalsified, h11] using this
    exact zero_ne_one (h1.symm.trans h0)
  · -- dropFalse
    exfalso
    apply hmin p hp hp_lt
    rw [hp_eq, sheet_cons]
    refine ⟨?_, ?_⟩
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [isFalsified, evalLin_zero, h11]
    · rwa [← hC]
  · -- semWeak
    exfalso
    exact hmin p hp hp_lt (sheet_mono_of_bool_sheet_mono K himp hzu)
  · -- res
    have hnp : z ∉ sheet K pf.lines[p] := hmin p hp hp_lt
    have hnq : z ∉ sheet K pf.lines[q] := hmin q hq hq_lt
    have hleak : z ∈ (variety K F ∩ sheet K pf.lines[u]) \
        (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) :=
      ⟨⟨hzV, hzu⟩, fun h => h.elim hnp hnq⟩
    have hL : ¬ isBooleanVal K (evalLin K L z) := by
      have hleak' := hleak
      rw [hC, hp_eq, hq_eq, leak_res_eq] at hleak'
      exact hleak'.2
    have hbin : IsBinaryGhostStep pf.lines u p q := by
      refine ⟨hp, hq, hp_lt, hq_lt, hu, ?_⟩
      intro x hx
      rw [hC, sheet_append] at hx
      rw [hp_eq, hq_eq, sheet_cons, sheet_cons]
      rcases zmod2_eq_zero_or_one (evalLin (ZMod 2) L x) with h0 | h1
      · right
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        exact ⟨by simpa [isFalsified, h11] using h0, hx.2⟩
      · left
        exact ⟨by simpa [isFalsified] using h1, hx.1⟩
    exact ⟨u, hu, p, q, hp_lt, hq_lt, L, hp, hq, hbin, hleak, hL⟩
  · -- lin
    have hnp : z ∉ sheet K pf.lines[p] := hmin p hp hp_lt
    have hnq : z ∉ sheet K pf.lines[q] := hmin q hq hq_lt
    have hleak : z ∈ (variety K F ∩ sheet K pf.lines[u]) \
        (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) :=
      ⟨⟨hzV, hzu⟩, fun h => h.elim hnp hnq⟩
    have hL : ¬ isBooleanVal K (evalLin K L₁ z) := by
      have hleak' := hleak
      rw [hC, hp_eq, hq_eq, leak_lin_eq] at hleak'
      exact hleak'.2
    have hbin : IsBinaryGhostStep pf.lines u p q := by
      refine ⟨hp, hq, hp_lt, hq_lt, hu, ?_⟩
      intro x hx
      rw [hC, sheet_cons, sheet_append] at hx
      rw [hp_eq, hq_eq, sheet_cons, sheet_cons]
      have hsum : evalLin (ZMod 2) L₁ x + evalLin (ZMod 2) L₂ x = b₁ + b₂ + 1 := by
        have := hx.1; simpa [isFalsified, evalLin_add] using this
      by_cases h1 : evalLin (ZMod 2) L₁ x = b₁ + 1
      · left; exact ⟨by simpa [isFalsified] using h1, hx.2.1⟩
      · right
        have hb : evalLin (ZMod 2) L₁ x = b₁ := by
          have hpair : evalLin (ZMod 2) L₁ x = b₁ ∨ evalLin (ZMod 2) L₁ x = b₁ + 1 := by
            have := (algebraMap_zmod2_pair_eq_bool (K := ZMod 2) b₁ (evalLin (ZMod 2) L₁ x)).mpr
              (zmod2_eq_zero_or_one _)
            simpa using this
          exact hpair.resolve_right h1
        have h2 : evalLin (ZMod 2) L₂ x = b₂ + 1 := by
          rw [hb] at hsum
          have := congrArg (· + b₁) hsum
          have hlhs : b₁ + evalLin (ZMod 2) L₂ x + b₁ = evalLin (ZMod 2) L₂ x := by
            calc b₁ + evalLin (ZMod 2) L₂ x + b₁ = (b₁ + b₁) + evalLin (ZMod 2) L₂ x := by ring
              _ = 0 + evalLin (ZMod 2) L₂ x := by rw [char2_add_self]
              _ = evalLin (ZMod 2) L₂ x := zero_add _
          have hrhs : b₁ + b₂ + 1 + b₁ = b₂ + 1 := by
            calc b₁ + b₂ + 1 + b₁ = (b₁ + b₁) + (b₂ + 1) := by ring
              _ = 0 + (b₂ + 1) := by rw [char2_add_self]
              _ = b₂ + 1 := zero_add _
          rwa [hlhs, hrhs] at this
        exact ⟨by simpa [isFalsified] using h2, hx.2.2⟩
    exact ⟨u, hu, p, q, hp_lt, hq_lt, L₁, hp, hq, hbin, hleak, hL⟩
  · -- sem2
    have hnp : z ∉ sheet K pf.lines[p] := hmin p hp hp_lt
    have hnq : z ∉ sheet K pf.lines[q] := hmin q hq hq_lt
    have hleak : z ∈ (variety K F ∩ sheet K pf.lines[u]) \
        (sheet K pf.lines[p] ∪ sheet K pf.lines[q]) :=
      ⟨⟨hzV, hzu⟩, fun h => h.elim hnp hnq⟩
    rcases leak_sem2_eq K F pf.lines[p] pf.lines[q] pf.lines[u] himp with hzero | ⟨L, hLeq⟩
    · exfalso
      exact (hzero hzu).elim hnp hnq
    · have hL : ¬ isBooleanVal K (evalLin K L z) := by
        rw [hLeq] at hleak; exact hleak.2
      exact ⟨u, hu, p, q, hp_lt, hq_lt, L, hp, hq, ⟨hp, hq, hp_lt, hq_lt, hu, himp⟩, hleak, hL⟩

/-- **Theorem 2 (Coordinate Pivot-Label Cover — Valid Repaired Statement):**
If `F` is Boolean-UNSAT (`V_{𝔽₂}(F) = ∅`), then every `K`-root `z ∈ V_K(F)` has at least one
off-floor coordinate `z i ∉ {0, 1}`. (See Section 6 `thm2_inference_node_counterexample` for why
this bounds pivot *labels* only, NOT inference nodes!) -/
theorem coordinate_pivot_label_cover (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (hunsat : variety (ZMod 2) F = ∅) :
    ∀ z ∈ variety K F, ∃ i : Fin n, ¬ isBooleanVal K (z i) := by
  intro z hzV
  by_contra hall
  push Not at hall
  -- Lift `z` back to a Boolean point `x : Fin n → ZMod 2`
  let x : Fin n → ZMod 2 := fun i => if z i = 0 then 0 else 1
  have hz_eq : z = fun i => algebraMap (ZMod 2) K (x i) := by
    ext i
    rcases hall i with h0 | h1
    · simp [x, h0]
    · simp [x, h1]
  have hxV : x ∈ variety (ZMod 2) F := by
    intro f hf
    have hKf := hzV f hf
    rw [hz_eq] at hKf
    have hcomp : MvPolynomial.aeval (fun i => algebraMap (ZMod 2) K (x i)) f =
        algebraMap (ZMod 2) K (MvPolynomial.aeval (R := ZMod 2) x f) := by
      have : (MvPolynomial.aeval (fun i => algebraMap (ZMod 2) K (x i))).toRingHom =
          (algebraMap (ZMod 2) K).comp (MvPolynomial.aeval (R := ZMod 2) x).toRingHom := by
        ext i <;> simp
      exact congrFun (congrArg DFunLike.coe this) f
    rw [hcomp] at hKf
    exact (algebraMap (ZMod 2) K).injective (by simpa using hKf)
  rw [hunsat] at hxV
  exact hxV

/-! ### Part 1B: Pseudo-Boolean Möbius Balance Point & Signed Dipole Contraction (Theorem 7) -/

/-- Exact integer Möbius coefficient `c_S(T) = ∑_{A ⊆ S} (-1)^{|S| - |A|} T(A)`. -/
def mobiusCoeff {n : ℕ} (T : Finset (Fin n) → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ A ∈ S.powerset, (-1 : ℤ) ^ (S.card - A.card) * T A

/-- Classical Boolean Möbius inversion: `∑_{S ⊆ x} c_S(T) = T(x)`. -/
theorem mobius_inversion {n : ℕ} (T : Finset (Fin n) → ℤ) (x : Finset (Fin n)) :
    ∑ S ∈ x.powerset, mobiusCoeff T S = T x := by
  unfold mobiusCoeff
  calc ∑ S ∈ x.powerset, ∑ A ∈ S.powerset, (-1 : ℤ) ^ (S.card - A.card) * T A
      = ∑ A ∈ x.powerset, (∑ S ∈ x.powerset.filter (A ⊆ ·), (-1 : ℤ) ^ (S.card - A.card)) * T A := by
          trans ∑ S ∈ x.powerset, ∑ A ∈ x.powerset,
              if A ⊆ S then (-1 : ℤ) ^ (S.card - A.card) * T A else 0
          · refine Finset.sum_congr rfl fun S hS => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext A
            simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun hAS => ⟨hAS.trans (Finset.mem_powerset.mp hS), hAS⟩, fun h => h.2⟩
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [← Finset.sum_filter, Finset.sum_mul]
    _ = ∑ A ∈ x.powerset, (if A = x then (1 : ℤ) else 0) * T A := by
          refine Finset.sum_congr rfl fun A hA => ?_
          congr 1
          have hAx : A ⊆ x := Finset.mem_powerset.mp hA
          -- Reindex `S` by `D = S \ A ⊆ x \ A`
          have hbij : ∑ S ∈ x.powerset.filter (A ⊆ ·), (-1 : ℤ) ^ (S.card - A.card) =
              ∑ D ∈ (x \ A).powerset, (-1 : ℤ) ^ D.card := by
            refine Finset.sum_bij (fun S _ => S \ A) ?_ ?_ ?_ ?_
            · intro S hS
              simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
              exact Finset.sdiff_subset_sdiff hS.1 le_rfl
            · intro S₁ hS₁ S₂ hS₂ hEq
              simp only [Finset.mem_filter] at hS₁ hS₂
              rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, hEq]
            · intro D hD
              refine ⟨D ∪ A, ?_, ?_⟩
              · simp only [Finset.mem_powerset, Finset.mem_filter] at hD ⊢
                exact ⟨Finset.union_subset (hD.trans Finset.sdiff_subset) hAx, Finset.subset_union_right⟩
              · simp only [Finset.mem_powerset] at hD
                have hdisj : Disjoint D A :=
                  Finset.disjoint_left.mpr fun u huD huA => (Finset.mem_sdiff.mp (hD huD)).2 huA
                exact Finset.union_sdiff_cancel_right hdisj
            · intro S hS
              simp only [Finset.mem_filter] at hS
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.2]
          rw [hbij]
          by_cases heq : A = x
          · subst heq; simp
          · simp only [heq, ↓reduceIte]
            have hne : (x \ A).Nonempty := Finset.sdiff_nonempty.mpr (fun h => heq (hAx.antisymm h))
            obtain ⟨a, ha⟩ := hne
            -- Pair subsets `D ⊆ (x \ A).erase a` with `insert a D`
            have hpart : (x \ A).powerset =
                ((x \ A).erase a).powerset ∪ (((x \ A).erase a).powerset.image (insert a)) := by
              ext D
              simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
              constructor
              · intro hD
                by_cases haD : a ∈ D
                · right
                  refine ⟨D.erase a, ?_, Finset.insert_erase haD⟩
                  intro u hu
                  have ⟨hne, huD⟩ := Finset.mem_erase.mp hu
                  exact Finset.mem_erase.mpr ⟨hne, hD huD⟩
                · left
                  intro u hu
                  exact Finset.mem_erase.mpr ⟨fun h => haD (h ▸ hu), hD hu⟩
              · rintro (hD | ⟨E, hE, rfl⟩)
                · exact hD.trans (Finset.erase_subset _ _)
                · exact Finset.insert_subset ha (hE.trans (Finset.erase_subset _ _))
            have hdisj : Disjoint ((x \ A).erase a).powerset
                (((x \ A).erase a).powerset.image (insert a)) := by
              rw [Finset.disjoint_left]
              intro D hD1 hD2
              rw [Finset.mem_powerset] at hD1
              obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp hD2
              exact (Finset.notMem_erase a (x \ A)) (hD1 (Finset.mem_insert_self a E))
            rw [hpart, Finset.sum_union hdisj, Finset.sum_image]
            · rw [← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun E hE => ?_
              have haE : a ∉ E := fun h => (Finset.notMem_erase a _) (Finset.mem_powerset.mp hE h)
              rw [Finset.card_insert_of_notMem haE, pow_succ]
              ring
            · intro E₁ hE₁ E₂ hE₂ hEq
              have h1 : a ∉ E₁ := fun h => (Finset.notMem_erase a _) (Finset.mem_powerset.mp hE₁ h)
              have h2 : a ∉ E₂ := fun h => (Finset.notMem_erase a _) (Finset.mem_powerset.mp hE₂ h)
              have := congrArg (fun S => S.erase a) hEq
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    _ = T x := by
          simp

/-- Coordinate Möbius center of mass `CoM_i(T; x)`. -/
def comCoord {n : ℕ} (T : Finset (Fin n) → ℤ) (x : Finset (Fin n)) (i : Fin n) : ℚ :=
  ((∑ S ∈ x.powerset.filter (i ∈ ·), mobiusCoeff T S : ℤ) : ℚ) / (T x : ℚ)

/-- Degree Möbius center of mass `CoM_deg(T; x) = (1 / T(x)) ∑_{S ⊆ x} |S| c_S(T)`. -/
def comDeg {n : ℕ} (T : Finset (Fin n) → ℤ) (x : Finset (Fin n)) : ℚ :=
  ((∑ S ∈ x.powerset, (S.card : ℤ) * mobiusCoeff T S : ℤ) : ℚ) / (T x : ℚ)

/-- **`[ADVANCE 1B]` Theorem 7(1a) (Exact Integer Coordinate-Dipole Identity):**
`∑_{S ⊆ x, i ∈ S} c_S(T) = if i ∈ x then T(x) - T(x \ {i}) else 0`. -/
theorem mobius_coord_sum_eq_diff {n : ℕ} (T : Finset (Fin n) → ℤ) (x : Finset (Fin n)) (i : Fin n) :
    ∑ S ∈ x.powerset.filter (i ∈ ·), mobiusCoeff T S =
      if i ∈ x then T x - T (x.erase i) else 0 := by
  by_cases hi : i ∈ x
  · simp only [hi, ↓reduceIte]
    have hsplit : ∑ S ∈ x.powerset, mobiusCoeff T S =
        (∑ S ∈ x.powerset.filter (i ∈ ·), mobiusCoeff T S) +
        (∑ S ∈ x.powerset.filter (i ∉ ·), mobiusCoeff T S) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    have herase : x.powerset.filter (i ∉ ·) = (x.erase i).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hSx, hiS⟩ u hu
        exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hu), hSx hu⟩
      · intro hS
        exact ⟨hS.trans (Finset.erase_subset _ _), fun h => (Finset.notMem_erase i x) (hS h)⟩
    rw [mobius_inversion, herase, mobius_inversion] at hsplit
    linarith
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun S hS => ?_
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    exact absurd (hS.1 hS.2) hi

/-- **`[ADVANCE 1B]` Theorem 7(1b) (Exact Integer Degree-Moment Identity):**
`∑_{S ⊆ x} |S| c_S(T) = |x| T(x) - ∑_{i ∈ x} T(x \ {i})`. -/
theorem mobius_deg_sum_eq_downward {n : ℕ} (T : Finset (Fin n) → ℤ) (x : Finset (Fin n)) :
    ∑ S ∈ x.powerset, (S.card : ℤ) * mobiusCoeff T S =
      (x.card : ℤ) * T x - ∑ i ∈ x, T (x.erase i) := by
  calc ∑ S ∈ x.powerset, (S.card : ℤ) * mobiusCoeff T S
      = ∑ S ∈ x.powerset, ∑ i ∈ x, if i ∈ S then mobiusCoeff T S else 0 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 2
          have hSx : S ⊆ x := Finset.mem_powerset.mp hS
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSx]
    _ = ∑ i ∈ x, ∑ S ∈ x.powerset.filter (i ∈ ·), mobiusCoeff T S := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    _ = ∑ i ∈ x, (T x - T (x.erase i)) := by
          refine Finset.sum_congr rfl fun i hi => by rw [mobius_coord_sum_eq_diff]; simp [hi]
    _ = (x.card : ℤ) * T x - ∑ i ∈ x, T (x.erase i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- **`[ADVANCE 1B]` Theorem 7(1c) (Rational Balance-Point Formula):**
For ANY `T : Finset (Fin n) → ℤ` and ANY `x` with `T x ≠ 0`,
`comDeg T x = |x| - (∑_{i ∈ x} T(x \ {i})) / T(x)`. -/
theorem comDeg_eq_downward_sum {n : ℕ} (T : Finset (Fin n) → ℤ) (x : Finset (Fin n))
    (hTx : T x ≠ 0) :
    comDeg T x = (x.card : ℚ) - (∑ i ∈ x, (T (x.erase i) : ℚ)) / (T x : ℚ) := by
  unfold comDeg
  rw [mobius_deg_sum_eq_downward]
  have hTxQ : (T x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hTx
  push_cast
  field_simp [hTxQ]

/-- **`[ADVANCE 1B]` Theorem 7(2) (Outside Wall on Boolean 1-Inputs):**
For every `{0, 1}`-valued function `f` and every 1-input `x` (`f x = 1`),
`comDeg f x = #{i ∈ x | f(x \ {i}) = 0} ∈ [0, |x|]`. -/
theorem boolean_outside_wall_comDeg {n : ℕ} (f : Finset (Fin n) → ℤ)
    (hbool : ∀ y, f y = 0 ∨ f y = 1) {x : Finset (Fin n)} (hfx : f x = 1) :
    comDeg f x = ((x.filter fun i => f (x.erase i) = 0).card : ℚ) ∧
      0 ≤ comDeg f x ∧ comDeg f x ≤ (x.card : ℚ) := by
  have h1 : comDeg f x = ((x.filter fun i => f (x.erase i) = 0).card : ℚ) := by
    rw [comDeg_eq_downward_sum f x (by omega), hfx]
    simp only [Int.cast_one, div_one]
    have hsum : ∑ i ∈ x, (f (x.erase i) : ℚ) = ((x.filter fun i => f (x.erase i) = 1).card : ℚ) := by
      have : ∀ i ∈ x, (f (x.erase i) : ℚ) = if f (x.erase i) = 1 then 1 else 0 := by
        intro i _
        rcases hbool (x.erase i) with h0 | h1'
        · simp [h0]
        · simp [h1']
      rw [Finset.sum_congr rfl this, Finset.sum_boole]
    rw [hsum]
    have hpart : (x.filter fun i => f (x.erase i) = 0).card +
        (x.filter fun i => f (x.erase i) = 1).card = x.card := by
      have heq : (x.filter fun i => f (x.erase i) = 1) =
          (x.filter fun i => ¬ (f (x.erase i) = 0)) := by
        ext i; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hi, h1'⟩; exact ⟨hi, by omega⟩
        · rintro ⟨hi, hne⟩; exact ⟨hi, (hbool (x.erase i)).resolve_left hne⟩
      rw [heq]
      exact Finset.card_filter_add_card_filter_not _
    have hpartQ : ((x.filter fun i => f (x.erase i) = 0).card : ℚ) +
        ((x.filter fun i => f (x.erase i) = 1).card : ℚ) = (x.card : ℚ) := by
      exact_mod_cast hpart
    linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; exact Nat.cast_nonneg _
  · rw [h1]; exact_mod_cast Finset.card_filter_le x _

/-- **`[ADVANCE 1B]` Theorem 7(3) (Positive Counting-Lift Overshoot & Anti-Mass `L₁` Suitcase):**
If `T ≥ 0`, `T x > 0`, `|x| ≥ 1`, and `comDeg T x = -Δ < 0`, then:
1. Some downward neighbor `x \ {i}` has `T(x \ {i}) ≥ (1 + Δ / |x|) * T(x) > T(x)` (hence `≥ 2`!),
2. The Möbius `L₁` mass strictly exceeds `T(x)`: `T(x) < ∑_{S ⊆ x} |c_S(T)|` (forced signed dipoles!). -/
theorem positive_lift_overshoot_and_dipole_L1 {n : ℕ} (T : Finset (Fin n) → ℤ)
    {x : Finset (Fin n)} (hTx : 0 < T x) (hw : 0 < x.card)
    {Δ : ℚ} (hΔ : 0 < Δ) (hneg : comDeg T x = -Δ) :
    (∃ i ∈ x, (1 + Δ / (x.card : ℚ)) * (T x : ℚ) ≤ (T (x.erase i) : ℚ) ∧
        T x < T (x.erase i) ∧ 2 ≤ T (x.erase i)) ∧
      T x < ∑ S ∈ x.powerset, |mobiusCoeff T S| := by
  have hTx_ne : T x ≠ 0 := ne_of_gt hTx
  have hTxQ : (0 : ℚ) < (T x : ℚ) := Int.cast_pos.mpr hTx
  have hwQ : (0 : ℚ) < (x.card : ℚ) := Nat.cast_pos.mpr hw
  have hsumQ : ∑ i ∈ x, (T (x.erase i) : ℚ) = ((x.card : ℚ) + Δ) * (T x : ℚ) := by
    have h := comDeg_eq_downward_sum T x hTx_ne
    rw [hneg] at h
    field_simp [ne_of_gt hTxQ] at h
    linarith
  constructor
  · -- Pigeonhole / averaging over the `|x| > 0` downward neighbors
    by_contra hnone
    push Not at hnone
    have hlt : ∀ i ∈ x, (T (x.erase i) : ℚ) < (1 + Δ / (x.card : ℚ)) * (T x : ℚ) := by
      intro i hi
      by_contra hge
      push Not at hge
      have hgtQ : (T x : ℚ) < (T (x.erase i) : ℚ) := by
        have hpos : (0 : ℚ) < (Δ / (x.card : ℚ)) * (T x : ℚ) :=
          mul_pos (div_pos hΔ hwQ) hTxQ
        linarith
      have hgtZ : T x < T (x.erase i) := Int.cast_lt.mp hgtQ
      have hlt2 : T (x.erase i) < 2 := hnone i hi hge hgtZ
      omega
    have hsum_lt : ∑ i ∈ x, (T (x.erase i) : ℚ) <
        ∑ _i ∈ x, (1 + Δ / (x.card : ℚ)) * (T x : ℚ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hw) hlt
    rw [Finset.sum_const, nsmul_eq_mul, hsumQ] at hsum_lt
    have hrhs : (x.card : ℚ) * ((1 + Δ / (x.card : ℚ)) * (T x : ℚ)) =
        ((x.card : ℚ) + Δ) * (T x : ℚ) := by
      field_simp [ne_of_gt hwQ]
    linarith
  · -- Strict `L₁` dipole overshoot: if every `c_S ≥ 0`, then `∑ |S| c_S ≥ 0`, contradicting `comDeg < 0`!
    have hneg_num : ∑ S ∈ x.powerset, (S.card : ℤ) * mobiusCoeff T S < 0 := by
      have hQ : ((∑ S ∈ x.powerset, (S.card : ℤ) * mobiusCoeff T S : ℤ) : ℚ) < 0 := by
        unfold comDeg at hneg
        have hmul := congrArg (· * (T x : ℚ)) hneg
        rw [div_mul_cancel₀ _ (ne_of_gt hTxQ)] at hmul
        nlinarith
      exact (Int.cast_lt (R := ℚ)).mp (by rw [Int.cast_zero]; exact hQ)
    have hex_neg : ∃ S ∈ x.powerset, mobiusCoeff T S < 0 := by
      by_contra hall
      push Not at hall
      have hge0 : 0 ≤ ∑ S ∈ x.powerset, (S.card : ℤ) * mobiusCoeff T S :=
        Finset.sum_nonneg fun S hS => mul_nonneg (Nat.cast_nonneg _) (hall S hS)
      omega
    obtain ⟨S₀, hS₀, hnegS₀⟩ := hex_neg
    have hle : ∀ S ∈ x.powerset, mobiusCoeff T S ≤ |mobiusCoeff T S| :=
      fun S _ => le_abs_self _
    have hstrict : mobiusCoeff T S₀ < |mobiusCoeff T S₀| := by
      rw [abs_of_neg hnegS₀]; omega
    calc T x = ∑ S ∈ x.powerset, mobiusCoeff T S := (mobius_inversion T x).symm
      _ < ∑ S ∈ x.powerset, |mobiusCoeff T S| :=
          Finset.sum_lt_sum hle ⟨S₀, hS₀, hstrict⟩

/-- Formal Euler degree operator `∑_i X_i ∂_i P` over `ℤ[X₁, …, Xₙ]`. -/
noncomputable def eulerOp {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i P

/-- **`[ADVANCE 1B]` Theorem 7(4) (Formal Signed Polynomial Euler Shift on Boolean Inputs):**
Adding arbitrary integer 4D-ghost dipoles `∑_i (X_i² - X_i) H_i(X)` preserves the Boolean truth
table `P(x) = f(x)` on `{0, 1}^n` while shifting the formal Euler degree sum at every `x ∈ {0, 1}^n`
by `∑_i x_i H_i(x)`. -/
theorem formal_euler_shift_on_bool {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    (H : Fin n → MvPolynomial (Fin n) ℤ) (x : Fin n → ℤ)
    (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1) :
    let P := f + ∑ i : Fin n, (MvPolynomial.X i ^ 2 - MvPolynomial.X i) * H i
    MvPolynomial.eval x P = MvPolynomial.eval x f ∧
      MvPolynomial.eval x (eulerOp P) =
        MvPolynomial.eval x (eulerOp f) + ∑ i : Fin n, x i * MvPolynomial.eval x (H i) := by
  intro P
  have hxsq : ∀ i : Fin n, x i ^ 2 - x i = 0 := by
    intro i; rcases hx i with h | h <;> simp [h]
  have hxlin : ∀ i : Fin n, x i * (2 * x i - 1) = x i := by
    intro i; rcases hx i with h | h <;> simp [h]
  constructor
  · simp [P, map_add, map_sum, map_mul, map_sub, map_pow, hxsq]
  · unfold eulerOp
    have hpd : ∀ j : Fin n,
        MvPolynomial.eval x (MvPolynomial.pderiv j P) =
          MvPolynomial.eval x (MvPolynomial.pderiv j f) +
            (2 * x j - 1) * MvPolynomial.eval x (H j) := by
      intro j
      simp only [P, map_add, map_sum, Derivation.leibniz, smul_eq_mul, map_mul,
        map_sub, Derivation.leibniz_pow]
      congr 1
      have hterm : ∀ i : Fin n,
          (MvPolynomial.eval x (MvPolynomial.X i ^ 2) - MvPolynomial.eval x (MvPolynomial.X i)) *
              MvPolynomial.eval x (MvPolynomial.pderiv j (H i)) +
            MvPolynomial.eval x (H i) *
              (MvPolynomial.eval x ((2 : ℕ) • (MvPolynomial.X i ^ (2 - 1) * MvPolynomial.pderiv j (MvPolynomial.X i))) -
                MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i))) =
          if i = j then (2 * x j - 1) * MvPolynomial.eval x (H j) else 0 := by
        intro i
        have h0 : MvPolynomial.eval x (MvPolynomial.X i ^ 2) - MvPolynomial.eval x (MvPolynomial.X i) = 0 := by
          simp [hxsq i]
        rw [h0, zero_mul, zero_add]
        by_cases hij : i = j
        · subst hij
          rw [MvPolynomial.pderiv_X_self]
          simp only [mul_one, map_one, ↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat,
            map_mul, map_pow, MvPolynomial.eval_X, map_ofNat]
          ring
        · rw [MvPolynomial.pderiv_X_of_ne hij]
          simp [hij]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      simp
    simp only [map_sum, map_mul, MvPolynomial.eval_X, hpd, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hxlin i]

/-- **`[ADVANCE 1C]` Signed Dipole Contraction Invariance (Integer Suitcase):**
For any finite list of signed-mass points `(pos, mass) : List (ℤ × ℤ)`:
1. Canceling/inserting a coincident balanced dipole `(p, m) :: (p, -m)` (`m ≠ 0`) preserves BOTH
   total mass and total first moment (hence the algebraic center of mass `moment / mass`!) while
   strictly changing raw `L₁` weight by `2 * |m| > 0`.
2. Inserting a separated balanced zero-net-mass dipole `(p₁, m) :: (p₂, -m)` preserves total mass,
   shifts total moment by `m * (p₁ - p₂)`, and increases raw `L₁` weight by `2 * |m|`. -/
def totalMass (μ : List (ℤ × ℤ)) : ℤ := (μ.map Prod.snd).sum
def totalMoment (μ : List (ℤ × ℤ)) : ℤ := (μ.map fun pm => pm.1 * pm.2).sum
def rawL1Weight (μ : List (ℤ × ℤ)) : ℤ := (μ.map fun pm => |pm.2|).sum

theorem signed_dipole_contraction_invariance (μ : List (ℤ × ℤ)) (p p₁ p₂ m : ℤ) :
    let μ_coinc := (p, m) :: (p, -m) :: μ
    let μ_sep := (p₁, m) :: (p₂, -m) :: μ
    (totalMass μ_coinc = totalMass μ ∧
      totalMoment μ_coinc = totalMoment μ ∧
      rawL1Weight μ_coinc = rawL1Weight μ + 2 * |m| ∧
      (m ≠ 0 → rawL1Weight μ < rawL1Weight μ_coinc)) ∧
    (totalMass μ_sep = totalMass μ ∧
      totalMoment μ_sep = totalMoment μ + m * (p₁ - p₂) ∧
      rawL1Weight μ_sep = rawL1Weight μ + 2 * |m|) := by
  simp only [totalMass, totalMoment, rawL1Weight, List.map_cons, List.sum_cons, abs_neg]
  refine ⟨⟨by ring, by ring, by ring, fun hm => ?_⟩, ⟨by ring, by ring, by ring⟩⟩
  have hpos : 0 < |m| := abs_pos.mpr hm
  omega

end Section1SeamConservationAndDipoles

/-! ## Section 2 `[ADVANCE 2]` — Sharp Symplectic `IP_b` Lifting (`r_j < b`) & `K`-Sound `Goldreich4` Pin-to-Clause Transfer -/

section Section2SymplecticLiftingAndGoldreich4

/-! ### Part 2A: Sharp Blockwise `IP_b` Symplectic Lifting (Theorem 3) -/

/-- Block inner product `IP_b(u, v) = ∑_{t : Fin b} u_t * v_t` over any commutative semiring `R`. -/
def ipBlock (R : Type*) [CommSemiring R] (b : ℕ) (v : Fin b ⊕ Fin b → R) : R :=
  ∑ t : Fin b, v (Sum.inl t) * v (Sum.inr t)

/-- Symplectic polarization `ω_b((u, v), (u', v')) = ∑_t (u_t v'_t + v_t u'_t)`. -/
def sympBlock (R : Type*) [CommSemiring R] (b : ℕ) (v w : Fin b ⊕ Fin b → R) : R :=
  ∑ t : Fin b, (v (Sum.inl t) * w (Sum.inr t) + v (Sum.inr t) * w (Sum.inl t))

lemma ipBlock_add_smul (R : Type*) [CommRing R] (b : ℕ)
    (a q : Fin b ⊕ Fin b → R) (t : R) :
    ipBlock R b (a + t • q) =
      ipBlock R b a + t ^ 2 * ipBlock R b q + t * sympBlock R b a q := by
  unfold ipBlock sympBlock
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma ipBlock_map {K : Type*} [Field K] [Algebra (ZMod 2) K] (b : ℕ)
    (v : Fin b ⊕ Fin b → ZMod 2) :
    ipBlock K b (fun s => algebraMap (ZMod 2) K (v s)) =
      algebraMap (ZMod 2) K (ipBlock (ZMod 2) b v) := by
  unfold ipBlock
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => by rw [map_mul]

lemma sympBlock_map {K : Type*} [Field K] [Algebra (ZMod 2) K] (b : ℕ)
    (v w : Fin b ⊕ Fin b → ZMod 2) :
    sympBlock K b (fun s => algebraMap (ZMod 2) K (v s)) (fun s => algebraMap (ZMod 2) K (w s)) =
      algebraMap (ZMod 2) K (sympBlock (ZMod 2) b v w) := by
  unfold sympBlock
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => by rw [map_add, map_mul, map_mul]

/-- **Single-Block Sharp Symplectic Section (`r < b`):**
If `A : Matrix (Fin r) (Fin b ⊕ Fin b) (ZMod 2)` has `A.rank < b`, then there exist kernel vectors
`p, q ∈ ker(A)` such that `IP_b(q) = 0` and `ω_b(p, q) = 1`. -/
theorem single_block_symplectic_pair_of_rank_lt {r b : ℕ}
    (A : Matrix (Fin r) (Fin b ⊕ Fin b) (ZMod 2)) (hr : A.rank < b) :
    ∃ p q : Fin b ⊕ Fin b → ZMod 2,
      A.mulVec p = 0 ∧ A.mulVec q = 0 ∧
      ipBlock (ZMod 2) b q = 0 ∧ sympBlock (ZMod 2) b p q = 1 := by
  let U : Submodule (ZMod 2) (Fin b ⊕ Fin b → ZMod 2) := LinearMap.ker A.mulVecLin
  have hdimU : b < Module.finrank (ZMod 2) U := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hdom : Module.finrank (ZMod 2) (Fin b ⊕ Fin b → ZMod 2) = 2 * b := by
      rw [Module.finrank_pi_fintype]
      simp [Fintype.card_sum, two_mul]
    rw [hdom] at hrn
    change A.rank + Module.finrank (ZMod 2) U = 2 * b at hrn
    omega
  -- Project `U` onto the left `b` coordinates `Sum.inl`.
  let πu : U →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    { toFun := fun x t => x.1 (Sum.inl t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P : Submodule (ZMod 2) (Fin b → ZMod 2) := LinearMap.range πu
  let Ku : Submodule (ZMod 2) U := LinearMap.ker πu
  have hdimPK : b < Module.finrank (ZMod 2) P + Module.finrank (ZMod 2) Ku := by
    have h := LinearMap.finrank_range_add_finrank_ker πu
    change Module.finrank (ZMod 2) P + Module.finrank (ZMod 2) Ku = Module.finrank (ZMod 2) U at h
    omega
  -- Inject `Ku` into `Fin b → ZMod 2` via right coordinates `Sum.inr`.
  let ι : Ku →ₗ[ZMod 2] (Fin b → ZMod 2) :=
    { toFun := fun q t => q.1.1 (Sum.inr t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ hEq
    apply Subtype.ext; apply Subtype.ext
    ext s
    cases s with
    | inl t =>
      have h1 : q₁.1.1 (Sum.inl t) = 0 := congrFun q₁.2 t
      have h2 : q₂.1.1 (Sum.inl t) = 0 := congrFun q₂.2 t
      rw [h1, h2]
    | inr t => exact congrFun hEq t
  have hdimR : Module.finrank (ZMod 2) (LinearMap.range ι) = Module.finrank (ZMod 2) Ku :=
    LinearMap.finrank_range_of_inj hι_inj
  -- Standard dot-product pairing `Ψ : (Fin b → 𝔽₂) →ₗ (P →ₗ 𝔽₂)`.
  let Ψ : (Fin b → ZMod 2) →ₗ[ZMod 2] (P →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun v =>
        { toFun := fun p => ∑ t : Fin b, p.1 t * v t
          map_add' := fun p₁ p₂ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c p => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring }
      map_add' := fun v₁ v₂ => by
        ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext p
        simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring }
  have hΨ_surj : Function.Surjective Ψ := by
    intro g
    obtain ⟨ψ, hψ⟩ := exists_linearMap_extension P g
    refine ⟨fun t => ψ (Pi.single t 1), ?_⟩
    ext p
    change (∑ t : Fin b, p.1 t * ψ (Pi.single t 1)) = g p
    have hp_decomp : p.1 = ∑ t : Fin b, p.1 t • Pi.single t (1 : ZMod 2) := by
      ext k; simp [Pi.single_apply]
    rw [← hψ p]
    conv_rhs => rw [hp_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
  have hdim_kerΨ : Module.finrank (ZMod 2) (LinearMap.ker Ψ) + Module.finrank (ZMod 2) P = b := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have hrange : LinearMap.range Ψ = ⊤ := LinearMap.range_eq_top.mpr hΨ_surj
    rw [hrange, finrank_top] at hrn
    have hdual : Module.finrank (ZMod 2) (P →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) P := by
      rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
    have hdom : Module.finrank (ZMod 2) (Fin b → ZMod 2) = b := by
      rw [Module.finrank_pi_fintype]; simp
    rw [hdual, hdom] at hrn
    omega
  -- `finrank (range ι) > finrank (ker Ψ)`, so `∃ q ∈ Ku, Ψ (ι q) ≠ 0`!
  have hnotle : ¬ (LinearMap.range ι ≤ LinearMap.ker Ψ) := by
    intro hle
    have hmono := Submodule.finrank_mono hle
    omega
  have hex : ∃ v ∈ LinearMap.range ι, v ∉ LinearMap.ker Ψ := by
    by_contra hall
    push Not at hall
    exact hnotle hall
  obtain ⟨v, ⟨q, rfl⟩, hv⟩ := hex
  rw [LinearMap.mem_ker] at hv
  have hex_p : ∃ p : P, Ψ (ι q) p ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext p
    exact hall p
  obtain ⟨p, hp_ne⟩ := hex_p
  have hp_one : (∑ t : Fin b, p.1 t * q.1.1 (Sum.inr t)) = 1 :=
    (zmod2_eq_zero_or_one _).resolve_left hp_ne
  obtain ⟨pU, hpU⟩ := p.2
  refine ⟨pU.1, q.1.1, pU.2, q.1.2, ?_, ?_⟩
  · -- `ipBlock (ZMod 2) b q.1.1 = 0` since `q.1.1 (Sum.inl t) = 0` for all `t`.
    unfold ipBlock
    refine Finset.sum_eq_zero fun t _ => ?_
    have h0 : q.1.1 (Sum.inl t) = 0 := congrFun q.2 t
    rw [h0, zero_mul]
  · -- `sympBlock (ZMod 2) b pU.1 q.1.1 = 1`
    unfold sympBlock
    have hq0 : ∀ t : Fin b, q.1.1 (Sum.inl t) = 0 := fun t => congrFun q.2 t
    have hpeq : ∀ t : Fin b, pU.1 (Sum.inl t) = p.1 t := fun t => congrFun hpU t
    calc ∑ t : Fin b, (pU.1 (Sum.inl t) * q.1.1 (Sum.inr t) + pU.1 (Sum.inr t) * q.1.1 (Sum.inl t))
        = ∑ t : Fin b, p.1 t * q.1.1 (Sum.inr t) := by
            refine Finset.sum_congr rfl fun t _ => by rw [hq0 t, mul_zero, add_zero, hpeq t]
      _ = 1 := hp_one

/-- Columns of a multi-block matrix `A` restricted to block `j : Fin m`. -/
def blockCols {r m b : ℕ} (A : Matrix (Fin r) (Fin m × (Fin b ⊕ Fin b)) (ZMod 2)) (j : Fin m) :
    Matrix (Fin r) (Fin b ⊕ Fin b) (ZMod 2) :=
  fun i s => A i (j, s)

/-- Embed a single-block vector `v : Fin b ⊕ Fin b → ZMod 2` into block `j` (zeros elsewhere). -/
def embedBlock {m b : ℕ} (j : Fin m) (v : Fin b ⊕ Fin b → ZMod 2) :
    Fin m × (Fin b ⊕ Fin b) → ZMod 2 :=
  fun p => if p.1 = j then v p.2 else 0

lemma mulVec_embedBlock {r m b : ℕ}
    (A : Matrix (Fin r) (Fin m × (Fin b ⊕ Fin b)) (ZMod 2))
    (j : Fin m) (v : Fin b ⊕ Fin b → ZMod 2) :
    A.mulVec (embedBlock j v) = (blockCols A j).mulVec v := by
  ext i
  unfold Matrix.mulVec dotProduct embedBlock blockCols
  rw [Fintype.sum_prod_type]
  have hterm : ∀ j' : Fin m,
      (∑ s : Fin b ⊕ Fin b, A i (j', s) * if j' = j then v s else 0) =
      if j' = j then ∑ s : Fin b ⊕ Fin b, A i (j, s) * v s else 0 := by
    intro j'
    by_cases h : j' = j
    · subst h; simp
    · simp [h]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **`[ADVANCE 2A]` Theorem 3(1) (Sharp Blockwise `IP_b` Symplectic Affine Section, `r_j < b`):**
Given ANY nonempty `𝔽₂`-affine subspace `W = {x | A x = c}` on `m` blocks of size `2b` such that
every block column matrix `A_j` satisfies `rank(A_j) < b`, there exist `a' ∈ W` and block-supported
vectors `q_j ∈ ker(A)` such that for EVERY field extension `K / 𝔽₂` and EVERY target `t : Fin m → K`,
the affine section `ψ(t) = a' + ∑_j t_j q_j` stays inside `W_K` and hits
`IP_b(ψ(t)_j) = IP_b(a'_j) + t_j` simultaneously across all `m` blocks! -/
theorem symplectic_ip_lifting_sharp {r m b : ℕ}
    (A : Matrix (Fin r) (Fin m × (Fin b ⊕ Fin b)) (ZMod 2))
    (c : Fin r → ZMod 2)
    (a₀ : Fin m × (Fin b ⊕ Fin b) → ZMod 2) (ha₀ : A.mulVec a₀ = c)
    (hr : ∀ j : Fin m, (blockCols A j).rank < b) :
    ∃ (a' : Fin m × (Fin b ⊕ Fin b) → ZMod 2)
      (q : Fin m → (Fin m × (Fin b ⊕ Fin b) → ZMod 2)),
      A.mulVec a' = c ∧
      (∀ j : Fin m, A.mulVec (q j) = 0) ∧
      (∀ j j' : Fin m, j ≠ j' → ∀ s, q j (j', s) = 0) ∧
      ∀ (K : Type*) [Field K] [Algebra (ZMod 2) K] (t : Fin m → K),
        let ψ : Fin m × (Fin b ⊕ Fin b) → K :=
          fun idx => algebraMap (ZMod 2) K (a' idx) +
            ∑ j : Fin m, t j * algebraMap (ZMod 2) K (q j idx)
        (A.map (algebraMap (ZMod 2) K)).mulVec ψ = (fun i => algebraMap (ZMod 2) K (c i)) ∧
        ∀ j : Fin m,
          ipBlock K b (fun s => ψ (j, s)) =
            algebraMap (ZMod 2) K (ipBlock (ZMod 2) b (fun s => a' (j, s))) + t j := by
  -- Choose `(p_j, q_j)` on each block `j` independently using `single_block_symplectic_pair_of_rank_lt`.
  have hpair : ∀ j : Fin m, ∃ pq : (Fin b ⊕ Fin b → ZMod 2) × (Fin b ⊕ Fin b → ZMod 2),
      (blockCols A j).mulVec pq.1 = 0 ∧ (blockCols A j).mulVec pq.2 = 0 ∧
      ipBlock (ZMod 2) b pq.2 = 0 ∧ sympBlock (ZMod 2) b pq.1 pq.2 = 1 := by
    intro j
    obtain ⟨p, q, hp, hq, hip, hsymp⟩ := single_block_symplectic_pair_of_rank_lt (blockCols A j) (hr j)
    exact ⟨(p, q), hp, hq, hip, hsymp⟩
  choose pq hpq using hpair
  let p_blk : Fin m → (Fin b ⊕ Fin b → ZMod 2) := fun j => (pq j).1
  let q_blk : Fin m → (Fin b ⊕ Fin b → ZMod 2) := fun j => (pq j).2
  let coeff : Fin m → ZMod 2 := fun j => 1 + sympBlock (ZMod 2) b (fun s => a₀ (j, s)) (q_blk j)
  let a' : Fin m × (Fin b ⊕ Fin b) → ZMod 2 :=
    a₀ + ∑ j : Fin m, coeff j • embedBlock j (p_blk j)
  let q : Fin m → (Fin m × (Fin b ⊕ Fin b) → ZMod 2) := fun j => embedBlock j (q_blk j)
  have hAq : ∀ j : Fin m, A.mulVec (q j) = 0 := by
    intro j
    rw [mulVec_embedBlock]
    exact (hpq j).2.1
  have hAa' : A.mulVec a' = c := by
    dsimp only [a']
    rw [Matrix.mulVec_add, ha₀]
    have hsum0 : A.mulVec (∑ j : Fin m, coeff j • embedBlock j (p_blk j)) = 0 := by
      change A.mulVecLin (∑ j : Fin m, coeff j • embedBlock j (p_blk j)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul]
      change coeff j • A.mulVec (embedBlock j (p_blk j)) = 0
      rw [mulVec_embedBlock, (hpq j).1, smul_zero]
    rw [hsum0, add_zero]
  have hsupp : ∀ j j' : Fin m, j ≠ j' → ∀ s, q j (j', s) = 0 := by
    intro j j' hne s
    simp [q, embedBlock, hne.symm]
  have ha'_blk : ∀ j : Fin m, (fun s => a' (j, s)) =
      (fun s => a₀ (j, s)) + coeff j • p_blk j := by
    intro j
    ext s
    simp only [a', Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embedBlock]
    congr 1
    have hterm : ∀ j' : Fin m,
        coeff j' * (if j = j' then p_blk j' s else 0) =
        if j' = j then coeff j * p_blk j s else 0 := by
      intro j'
      by_cases h : j' = j
      · subst h; simp
      · have h' : j ≠ j' := Ne.symm h
        simp [h, h']
    simp [hterm]
  have hsymp_a' : ∀ j : Fin m, sympBlock (ZMod 2) b (fun s => a' (j, s)) (q_blk j) = 1 := by
    intro j
    rw [ha'_blk j]
    unfold sympBlock
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : ∑ t : Fin b,
        ((a₀ (j, Sum.inl t) + coeff j * p_blk j (Sum.inl t)) * q_blk j (Sum.inr t) +
         (a₀ (j, Sum.inr t) + coeff j * p_blk j (Sum.inr t)) * q_blk j (Sum.inl t)) =
        sympBlock (ZMod 2) b (fun s => a₀ (j, s)) (q_blk j) +
          coeff j * sympBlock (ZMod 2) b (p_blk j) (q_blk j) := by
      unfold sympBlock
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, (hpq j).2.2.2, mul_one]
    dsimp only [coeff]
    have hadd : sympBlock (ZMod 2) b (fun s => a₀ (j, s)) (q_blk j) +
        (1 + sympBlock (ZMod 2) b (fun s => a₀ (j, s)) (q_blk j)) = 1 := by
      set s0 := sympBlock (ZMod 2) b (fun s => a₀ (j, s)) (q_blk j)
      calc s0 + (1 + s0) = (s0 + s0) + 1 := by ring
        _ = 0 + 1 := by rw [char2_add_self]
        _ = 1 := zero_add _
    exact hadd
  refine ⟨a', q, hAa', hAq, hsupp, ?_⟩
  intro K _ _ t ψ
  constructor
  · -- Verify `(A_K).mulVec ψ = map c`.
    ext i
    unfold Matrix.mulVec dotProduct
    simp only [Matrix.map_apply, ψ, mul_add, Finset.sum_add_distrib]
    have hpart1 : ∑ x : Fin m × (Fin b ⊕ Fin b),
        algebraMap (ZMod 2) K (A i x) * algebraMap (ZMod 2) K (a' x) =
        algebraMap (ZMod 2) K (c i) := by
      have hi := congrFun hAa' i
      rw [← hi, Matrix.mulVec, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun x _ => (map_mul _ _ _).symm
    have hpart2 : ∑ x : Fin m × (Fin b ⊕ Fin b),
        algebraMap (ZMod 2) K (A i x) * ∑ j : Fin m, t j * algebraMap (ZMod 2) K (q j x) = 0 := by
      calc ∑ x : Fin m × (Fin b ⊕ Fin b),
            algebraMap (ZMod 2) K (A i x) * ∑ j : Fin m, t j * algebraMap (ZMod 2) K (q j x)
          = ∑ x : Fin m × (Fin b ⊕ Fin b), ∑ j : Fin m,
              t j * (algebraMap (ZMod 2) K (A i x) * algebraMap (ZMod 2) K (q j x)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin m, t j * ∑ x : Fin m × (Fin b ⊕ Fin b),
              algebraMap (ZMod 2) K (A i x * q j x) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by rw [map_mul]
        _ = ∑ j : Fin m, t j * algebraMap (ZMod 2) K (A.mulVec (q j) i) := by
              refine Finset.sum_congr rfl fun j _ => by rw [← map_sum]; rfl
        _ = 0 := by
              refine Finset.sum_eq_zero fun j _ => by rw [hAq j, Pi.zero_apply, map_zero, mul_zero]
    rw [hpart1, hpart2, add_zero]
  · -- Verify `ipBlock K b (ψ_j) = map (ipBlock (ZMod 2) b (a'_j)) + t j`.
    intro j
    have hψj : (fun s => ψ (j, s)) =
        (fun s => algebraMap (ZMod 2) K (a' (j, s))) +
        t j • (fun s => algebraMap (ZMod 2) K (q_blk j s)) := by
      ext s
      simp only [ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      have hterm : ∀ j' : Fin m,
          t j' * algebraMap (ZMod 2) K (q j' (j, s)) =
          if j' = j then t j * algebraMap (ZMod 2) K (q_blk j s) else 0 := by
        intro j'
        by_cases h : j' = j
        · subst h; simp [q, embedBlock]
        · rw [hsupp j' j h s, map_zero, mul_zero]; simp [h]
      simp [hterm]
    rw [hψj, ipBlock_add_smul, ipBlock_map, ipBlock_map, sympBlock_map,
      (hpq j).2.2.1, hsymp_a' j]
    simp

/-- **`[ADVANCE 2A]` Theorem 3(1b) (Sharpness at `r_j = b` — Explicit Rank-`b` Obstruction):**
For EVERY `b : ℕ`, the explicit `b × 2b` matrix `u_0 = … = u_{b-1} = 0` has exact `𝔽₂`-rank `b`,
yet forces `IP_b(w) = 0` identically over EVERY field extension `K / 𝔽₂` (obstructing every
nonzero target `z ≠ 0`, such as any root of `x² + x + 1` in `𝔽₄`!). -/
def ipRankBObstructionMatrix (b : ℕ) : Matrix (Fin b) (Fin b ⊕ Fin b) (ZMod 2) :=
  fun i s => match s with
    | Sum.inl j => if i = j then 1 else 0
    | Sum.inr _ => 0

theorem symplectic_ip_rank_b_obstruction (b : ℕ) :
    (ipRankBObstructionMatrix b).rank = b ∧
    ∀ (K : Type*) [Field K] [Algebra (ZMod 2) K] (w : Fin b ⊕ Fin b → K),
      ((ipRankBObstructionMatrix b).map (algebraMap (ZMod 2) K)).mulVec w = 0 →
      ipBlock K b w = 0 := by
  constructor
  · -- Surjectivity onto `Fin b → ZMod 2` gives `rank = b`.
    have hsurj : LinearMap.range (ipRankBObstructionMatrix b).mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      refine ⟨fun s => match s with | Sum.inl j => y j | Sum.inr _ => 0, ?_⟩
      ext i
      change ∑ s : Fin b ⊕ Fin b, ipRankBObstructionMatrix b i s *
        (match s with | Sum.inl j => y j | Sum.inr _ => 0) = y i
      rw [Fintype.sum_sum_type]
      simp [ipRankBObstructionMatrix]
    change Module.finrank (ZMod 2) (LinearMap.range (ipRankBObstructionMatrix b).mulVecLin) = b
    rw [hsurj, finrank_top, Module.finrank_pi_fintype]
    simp
  · -- Every solution satisfies `w (Sum.inl i) = 0`, forcing `IP_b(w) = 0`.
    intro K _ _ w hw
    unfold ipBlock
    refine Finset.sum_eq_zero fun t _ => ?_
    have ht := congrFun hw t
    change (∑ s : Fin b ⊕ Fin b,
      algebraMap (ZMod 2) K (ipRankBObstructionMatrix b t s) * w s) = 0 at ht
    rw [Fintype.sum_sum_type] at ht
    have hleft : ∑ j : Fin b,
        algebraMap (ZMod 2) K (if t = j then (1 : ZMod 2) else 0) * w (Sum.inl j) =
        w (Sum.inl t) := by
      have hterm : ∀ j : Fin b,
          algebraMap (ZMod 2) K (if t = j then (1 : ZMod 2) else 0) * w (Sum.inl j) =
          if j = t then w (Sum.inl t) else 0 := by
        intro j
        by_cases h : j = t
        · subst h; simp
        · have h' : t ≠ j := Ne.symm h
          simp [h, h']
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hright : ∑ j : Fin b, algebraMap (ZMod 2) K (0 : ZMod 2) * w (Sum.inr j) = 0 := by
      simp
    simp only [ipRankBObstructionMatrix] at ht
    rw [hleft, hright, add_zero] at ht
    rw [ht, zero_mul]

/-- **`[ADVANCE 2A]` Theorem 3(2) (Input-Axiom Rank & `2^b` Cover Count for Any `K`-Sound
Encoding of `F ∘ IP_b`):**
Suppose a base target `z : Fin m → K` exists (e.g. `z ∈ V_K(F)`). For ANY nonempty `𝔽₂`-affine
sheet `W = {x | A x = c}` whose `K`-extension avoids the lifted fiber `IP_b^{-1}(z)`:
1. Some block column matrix has `b ≤ rank(A_j)`, hence `b ≤ rank(A)`;
2. The Boolean sheet has cardinality `≤ 2 ^ (2 * b * m - b)`;
3. Consequently, any finite family of such `K`-sound affine sheets covering all of
   `(Fin m × (Fin b ⊕ Fin b)) → ZMod 2` (with `1 ≤ m`) MUST contain at least `2 ^ b` distinct
   axioms! -/
theorem symplectic_ip_ksound_axiom_rank_and_card {r m b : ℕ}
    (K : Type*) [Field K] [Algebra (ZMod 2) K] (z : Fin m → K)
    (A : Matrix (Fin r) (Fin m × (Fin b ⊕ Fin b)) (ZMod 2)) (c : Fin r → ZMod 2)
    (hnonempty : ∃ a₀, A.mulVec a₀ = c)
    (havoid : ∀ w : Fin m × (Fin b ⊕ Fin b) → K,
      (A.map (algebraMap (ZMod 2) K)).mulVec w = (fun i => algebraMap (ZMod 2) K (c i)) →
      ∃ j : Fin m, ipBlock K b (fun s => w (j, s)) ≠ z j) :
    (∃ j : Fin m, b ≤ (blockCols A j).rank) ∧
    b ≤ A.rank ∧
    (Finset.univ.filter fun x => A.mulVec x = c).card ≤ 2 ^ (2 * b * m - b) := by
  obtain ⟨a₀, ha₀⟩ := hnonempty
  have hblk : ∃ j : Fin m, b ≤ (blockCols A j).rank := by
    by_contra hall
    push Not at hall
    obtain ⟨a', q, _, _, _, hlift⟩ := symplectic_ip_lifting_sharp A c a₀ ha₀ hall
    let t : Fin m → K := fun j =>
      z j + algebraMap (ZMod 2) K (ipBlock (ZMod 2) b (fun s => a' (j, s)))
    obtain ⟨hmem, hip⟩ := hlift K t
    obtain ⟨j, hj⟩ := havoid _ hmem
    apply hj
    rw [hip j]
    dsimp only [t]
    set u := algebraMap (ZMod 2) K (ipBlock (ZMod 2) b (fun s => a' (j, s)))
    calc u + (z j + u) = (u + u) + z j := by ring
      _ = 0 + z j := by rw [char2_add_self]
      _ = z j := zero_add _
  obtain ⟨j₀, hj₀⟩ := hblk
  have hrankA : b ≤ A.rank := by
    refine le_trans hj₀ ?_
    apply Submodule.finrank_mono
    rintro y ⟨v, rfl⟩
    exact ⟨embedBlock j₀ v, mulVec_embedBlock A j₀ v⟩
  have hcard : (Finset.univ.filter fun x => A.mulVec x = c).card ≤ 2 ^ (2 * b * m - b) := by
    -- Bijection between `{x | A x = c}` and `ker A.mulVecLin` via `x ↦ x - a₀`.
    have hbij : (Finset.univ.filter fun x => A.mulVec x = c).card =
        Fintype.card (LinearMap.ker A.mulVecLin) := by
      have hset : (Finset.univ.filter fun x => A.mulVec x = c) =
          (Finset.univ.filter fun v => v ∈ LinearMap.ker A.mulVecLin).image (fun v => a₀ + v) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          LinearMap.mem_ker]
        constructor
        · intro hx
          refine ⟨x - a₀, ?_, add_sub_cancel a₀ x⟩
          change A.mulVec (x - a₀) = 0
          rw [Matrix.mulVec_sub, hx, ha₀, sub_self]
        · rintro ⟨v, hv, rfl⟩
          rw [Matrix.mulVec_add, ha₀, show A.mulVec v = 0 from hv, add_zero]
      rw [hset, Finset.card_image_of_injective _ (add_right_injective a₀)]
      exact (Fintype.card_subtype (fun v => v ∈ LinearMap.ker A.mulVecLin)).symm
    rw [hbij]
    have hker_card : Fintype.card (LinearMap.ker A.mulVecLin) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker A.mulVecLin)
      simpa [Nat.card_eq_fintype_card, ZMod.card] using this
    rw [hker_card]
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hdom : Module.finrank (ZMod 2) (Fin m × (Fin b ⊕ Fin b) → ZMod 2) = 2 * b * m := by
      rw [Module.finrank_pi_fintype]
      simp [Fintype.card_prod, Fintype.card_sum]
      ring
    rw [hdom] at hrn
    change A.rank + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 2 * b * m at hrn
    have hle : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) ≤ 2 * b * m - b := by
      omega
    exact Nat.pow_le_pow_right (by omega) hle
  exact ⟨⟨j₀, hj₀⟩, hrankA, hcard⟩

theorem symplectic_ip_ksound_cover_card_ge_two_pow {m b : ℕ} (hm : 1 ≤ m)
    {ι : Type*} (I : Finset ι)
    (sheetOf : ι → Finset (Fin m × (Fin b ⊕ Fin b) → ZMod 2))
    (hsize : ∀ α ∈ I, (sheetOf α).card ≤ 2 ^ (2 * b * m - b))
    (hcover : ∀ x : Fin m × (Fin b ⊕ Fin b) → ZMod 2, ∃ α ∈ I, x ∈ sheetOf α) :
    2 ^ b ≤ I.card := by
  have htot : (Finset.univ : Finset (Fin m × (Fin b ⊕ Fin b) → ZMod 2)).card = 2 ^ (2 * b * m) := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_sum]
    congr 1; ring
  have hsub : (Finset.univ : Finset (Fin m × (Fin b ⊕ Fin b) → ZMod 2)) ⊆ I.biUnion sheetOf := by
    intro x _
    obtain ⟨α, hα, hx⟩ := hcover x
    exact Finset.mem_biUnion.mpr ⟨α, hα, hx⟩
  have hle1 : 2 ^ (2 * b * m) ≤ ∑ α ∈ I, (sheetOf α).card := by
    rw [← htot]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle2 : ∑ α ∈ I, (sheetOf α).card ≤ I.card * 2 ^ (2 * b * m - b) := by
    calc ∑ α ∈ I, (sheetOf α).card ≤ ∑ _α ∈ I, 2 ^ (2 * b * m - b) := Finset.sum_le_sum hsize
      _ = I.card * 2 ^ (2 * b * m - b) := by rw [Finset.sum_const, smul_eq_mul]
  have hpow : 2 ^ (2 * b * m) = 2 ^ b * 2 ^ (2 * b * m - b) := by
    rw [← pow_add]
    congr 1
    have : b ≤ 2 * b * m := by nlinarith
    omega
  have hmul : 2 ^ b * 2 ^ (2 * b * m - b) ≤ I.card * 2 ^ (2 * b * m - b) := by
    rw [← hpow]; exact hle1.trans hle2
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-! ### Part 2B: `K`-Sound `Goldreich4` Pin-to-Clause PC Transfer & Pang Corollary 1.3 Bridge (Corollary 0) -/

/-- Linear part `A_i = X_{a₁(i)} + X_{a₂(i)} + (constBit_i + y_i)` of `Goldreich4` pin `i`. -/
noncomputable def goldreich4PinA {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) : MvPolynomial (Fin m) (ZMod 2) :=
  MvPolynomial.X (spec.a₁ i) + MvPolynomial.X (spec.a₂ i) +
    MvPolynomial.C (spec.constBit i + y i)

/-- The 3 width-`≤ 3` linear clauses encoding `Goldreich4` pin `i`:
- `0`: `[(b, 1), (a₁ + a₂, β_i)]` (falsified iff `b = 0 ∧ A_i = 1`),
- `1`: `[(c, 1), (a₁ + a₂, β_i)]` (falsified iff `c = 0 ∧ A_i = 1`),
- `2`: `[(b, 0), (c, 0), (a₁ + a₂, β_i + 1)]` (falsified iff `b = 1 ∧ c = 1 ∧ A_i = 0`). -/
def goldreich4PinClauses {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) : Fin 3 → List (LinLit m)
  | ⟨0, _⟩ => [⟨Pi.single (spec.b i) 1, 1⟩,
               ⟨Pi.single (spec.a₁ i) 1 + Pi.single (spec.a₂ i) 1, spec.constBit i + y i⟩]
  | ⟨1, _⟩ => [⟨Pi.single (spec.c i) 1, 1⟩,
               ⟨Pi.single (spec.a₁ i) 1 + Pi.single (spec.a₂ i) 1, spec.constBit i + y i⟩]
  | ⟨2, _⟩ => [⟨Pi.single (spec.b i) 1, 0⟩,
               ⟨Pi.single (spec.c i) 1, 0⟩,
               ⟨Pi.single (spec.a₁ i) 1 + Pi.single (spec.a₂ i) 1, spec.constBit i + y i + 1⟩]

/-- Every `Goldreich4` pin clause has width `≤ 3`. -/
theorem goldreich4PinClauses_width_le_three {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) (t : Fin 3) :
    (goldreich4PinClauses spec y i t).length ≤ 3 := by
  fin_cases t <;> simp [goldreich4PinClauses]

/-- **`[ADVANCE 2B]` Exact `K`-Soundness of the 3-Clause `Goldreich4` Encoding:**
Over EVERY field extension `K / 𝔽₂`, none of the 3 linear clauses for pin `i` has a `K`-falsifier
sheet intersecting the pin hypersurface `{z ∈ K^m | P_i(z) = 0}`! -/
theorem goldreich4_clauses_ksound (K : Type*) [Field K] [Algebra (ZMod 2) K]
    {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (y : Fin N → ZMod 2)
    (i : Fin N) (t : Fin 3) :
    sheet K (goldreich4PinClauses spec y i t) ∩
      variety K {goldreich4MvPin spec y i} = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hzS hzV
  have hP : MvPolynomial.aeval z (goldreich4MvPin spec y i) = 0 := hzV _ rfl
  simp only [goldreich4MvPin, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hP
  have hsingle : ∀ v : Fin m, evalLin K (Pi.single v (1 : ZMod 2)) z = z v := by
    intro v
    unfold evalLin
    have hterm : ∀ j : Fin m,
        algebraMap (ZMod 2) K (Pi.single (M := fun _ => ZMod 2) v 1 j) * z j =
        if j = v then z v else 0 := by
      intro j
      by_cases h : j = v
      · subst h; simp
      · simp [h, Pi.single_eq_of_ne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases t
  · -- Clause 0: `b = 0` and `a₁ + a₂ = β + 1` → `P_i = 1 ≠ 0`
    simp only [goldreich4PinClauses, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ,
      and_true, Set.mem_ofPred_eq, isFalsified, hsingle, evalLin_add] at hzS
    obtain ⟨hb0, hA1⟩ := hzS
    rw [h11, map_zero] at hb0
    rw [hb0, zero_mul, add_zero, hA1] at hP
    have hsum1 : spec.constBit i + y i + 1 + (spec.constBit i + y i) = 1 := by
      set β := spec.constBit i + y i
      calc β + 1 + β = (β + β) + 1 := by ring
        _ = 0 + 1 := by rw [char2_add_self]
        _ = 1 := zero_add _
    have hP1 : algebraMap (ZMod 2) K (spec.constBit i + y i + 1) +
        algebraMap (ZMod 2) K (spec.constBit i + y i) = 1 := by
      rw [← map_add (algebraMap (ZMod 2) K) (spec.constBit i + y i + 1), hsum1, map_one]
    rw [← map_add (algebraMap (ZMod 2) K) (spec.constBit i) (y i), hP1] at hP
    exact one_ne_zero hP
  · -- Clause 1: `c = 0` and `a₁ + a₂ = β + 1` → `P_i = 1 ≠ 0`
    simp only [goldreich4PinClauses, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ,
      and_true, Set.mem_ofPred_eq, isFalsified, hsingle, evalLin_add] at hzS
    obtain ⟨hc0, hA1⟩ := hzS
    rw [h11, map_zero] at hc0
    rw [hc0, mul_zero, add_zero, hA1] at hP
    have hsum1 : spec.constBit i + y i + 1 + (spec.constBit i + y i) = 1 := by
      set β := spec.constBit i + y i
      calc β + 1 + β = (β + β) + 1 := by ring
        _ = 0 + 1 := by rw [char2_add_self]
        _ = 1 := zero_add _
    have hP1 : algebraMap (ZMod 2) K (spec.constBit i + y i + 1) +
        algebraMap (ZMod 2) K (spec.constBit i + y i) = 1 := by
      rw [← map_add (algebraMap (ZMod 2) K) (spec.constBit i + y i + 1), hsum1, map_one]
    rw [← map_add (algebraMap (ZMod 2) K) (spec.constBit i) (y i), hP1] at hP
    exact one_ne_zero hP
  · -- Clause 2: `b = 1`, `c = 1`, and `a₁ + a₂ = β` → `P_i = 1 ≠ 0`
    simp only [goldreich4PinClauses, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ,
      and_true, Set.mem_ofPred_eq, isFalsified, hsingle, evalLin_add] at hzS
    obtain ⟨hb1, hc1, hA0⟩ := hzS
    rw [zero_add, map_one] at hb1 hc1
    have hβ0 : spec.constBit i + y i + 1 + 1 = spec.constBit i + y i := by
      rw [add_assoc, h11, add_zero]
    rw [hβ0] at hA0
    rw [hb1, hc1, mul_one, hA0] at hP
    have hβK : algebraMap (ZMod 2) K (spec.constBit i) + algebraMap (ZMod 2) K (y i) =
        algebraMap (ZMod 2) K (spec.constBit i + y i) := (map_add _ _ _).symm
    rw [hβK] at hP
    set βK := algebraMap (ZMod 2) K (spec.constBit i + y i)
    have h1 : βK + 1 + βK = 1 := by
      calc βK + 1 + βK = (βK + βK) + 1 := by ring
        _ = 0 + 1 := by rw [char2_add_self]
        _ = 1 := zero_add _
    rw [h1] at hP
    exact one_ne_zero hP

/-- Formal falsity polynomials `(1 + b)A`, `(1 + c)A`, `bc(A + 1)` of the 3 clauses for pin `i`. -/
noncomputable def goldreich4ClausePoly {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) : Fin 3 → MvPolynomial (Fin m) (ZMod 2)
  | ⟨0, _⟩ => (1 + MvPolynomial.X (spec.b i)) * goldreich4PinA spec y i
  | ⟨1, _⟩ => (1 + MvPolynomial.X (spec.c i)) * goldreich4PinA spec y i
  | ⟨2, _⟩ => MvPolynomial.X (spec.b i) * MvPolynomial.X (spec.c i) *
      (goldreich4PinA spec y i + 1)

/-- Full clause-system PC axioms (`3 * N` clause falsity polynomials + `m` Boolean axioms `X_v² - X_v`). -/
noncomputable def goldreich4ClausePCAxioms {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (idx : Fin (3 * N + m)) : MvPolynomial (Fin m) (ZMod 2) :=
  if h : idx.val < 3 * N then
    goldreich4ClausePoly spec y ⟨idx.val / 3, by omega⟩ ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩
  else
    let v : Fin m := ⟨idx.val - 3 * N, by omega⟩
    MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v

/-- **`[ADVANCE 2B]` Three Exact Formal Degree-`≤ 4` Polynomial Identities (Pin → 3 Clauses):**
1. `(1 + b) P_i + c (b² - b) = (1 + b) A_i`,
2. `(1 + c) P_i + b (c² - c) = (1 + c) A_i`,
3. `b c P_i + c² (b² - b) + b (c² - c) = b c (A_i + 1)`. -/
theorem goldreich4_pin_to_clause_identities {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    let P := goldreich4MvPin spec y i
    let xb : MvPolynomial (Fin m) (ZMod 2) := MvPolynomial.X (spec.b i)
    let xc : MvPolynomial (Fin m) (ZMod 2) := MvPolynomial.X (spec.c i)
    let ub := xb * xb - xb
    let uc := xc * xc - xc
    (P + xb * P + xc * ub = goldreich4ClausePoly spec y i ⟨0, by omega⟩) ∧
    (P + xc * P + xb * uc = goldreich4ClausePoly spec y i ⟨1, by omega⟩) ∧
    (xb * (xc * P) + xc * (xc * ub) + xb * uc = goldreich4ClausePoly spec y i ⟨2, by omega⟩) := by
  intro P xb xc ub uc
  have hPeq : P = goldreich4PinA spec y i + xb * xc := by
    dsimp only [P, goldreich4MvPin, goldreich4PinA, xb, xc]; ring
  have hsub : ∀ p q : MvPolynomial (Fin m) (ZMod 2), p - q = p + q := char2_sub_eq_add
  have h2 : ∀ p : MvPolynomial (Fin m) (ZMod 2), p + p = 0 := char2_add_self
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [goldreich4ClausePoly, ub]
    rw [hPeq, hsub]
    set A := goldreich4PinA spec y i
    calc (A + xb * xc) + xb * (A + xb * xc) + xc * (xb * xb + xb)
        = (1 + xb) * A + ((xb * xc + xb * xc) + (xb * xb * xc + xb * xb * xc)) := by ring
      _ = (1 + xb) * A := by rw [h2, h2, add_zero, add_zero]
  · dsimp only [goldreich4ClausePoly, uc]
    rw [hPeq, hsub]
    set A := goldreich4PinA spec y i
    calc (A + xb * xc) + xc * (A + xb * xc) + xb * (xc * xc + xc)
        = (1 + xc) * A + ((xb * xc + xb * xc) + (xb * xc * xc + xb * xc * xc)) := by ring
      _ = (1 + xc) * A := by rw [h2, h2, add_zero, add_zero]
  · dsimp only [goldreich4ClausePoly, ub, uc]
    rw [hPeq, hsub, hsub]
    set A := goldreich4PinA spec y i
    calc xb * (xc * (A + xb * xc)) + xc * (xc * (xb * xb + xb)) + xb * (xc * xc + xc)
        = xb * xc * (A + 1) +
            ((xb * xb * xc * xc + xb * xb * xc * xc) + (xb * xc * xc + xb * xc * xc)) := by ring
      _ = xb * xc * (A + 1) := by rw [h2, h2, add_zero, add_zero]

/-- All 3 `Goldreich4` clause falsity polynomials are ALREADY multilinear (every variable appears
with exponent `≤ 1` in every monomial, by `spec.hDistinct`). -/
theorem goldreich4_clause_polys_multilinear {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) (t : Fin 3) :
    ∀ μ ∈ (goldreich4ClausePoly spec y i t).support, ∀ v : Fin m, μ v ≤ 1 := by
  have hD := spec.hDistinct i
  have hsupp_add : ∀ p q : MvPolynomial (Fin m) (ZMod 2),
      (∀ μ ∈ p.support, ∀ v, μ v ≤ 1) → (∀ μ ∈ q.support, ∀ v, μ v ≤ 1) →
      ∀ μ ∈ (p + q).support, ∀ v, μ v ≤ 1 := by
    intro p q hp hq μ hμ v
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
    · exact hp μ h1 v
    · exact hq μ h2 v
  have hmem_C : ∀ (c : ZMod 2) (μ : Fin m →₀ ℕ), μ ∈ (MvPolynomial.C c).support → μ = 0 := by
    intro c μ hμ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hμ
    by_contra hne
    simp [Ne.symm hne] at hμ
  have hmem_X : ∀ (w : Fin m) (μ : Fin m →₀ ℕ),
      μ ∈ (MvPolynomial.X (R := ZMod 2) w).support → μ = Finsupp.single w 1 := by
    intro w μ hμ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hμ
    by_contra hne
    simp [Ne.symm hne] at hμ
  have hsupp_C : ∀ (c : ZMod 2) (μ : Fin m →₀ ℕ), μ ∈ (MvPolynomial.C c).support → ∀ v, μ v ≤ 1 := by
    intro c μ hμ v
    simp [hmem_C c μ hμ]
  have hsupp_X : ∀ (w : Fin m) (μ : Fin m →₀ ℕ),
      μ ∈ (MvPolynomial.X (R := ZMod 2) w).support → ∀ v, μ v ≤ 1 := by
    intro w μ hμ v
    rw [hmem_X w μ hμ, Finsupp.single_apply]; split_ifs <;> omega
  have hsupp_mul_disj : ∀ (w : Fin m) (q : MvPolynomial (Fin m) (ZMod 2)),
      (∀ μ ∈ q.support, ∀ v, μ v ≤ 1) → (∀ μ ∈ q.support, μ w = 0) →
      ∀ μ ∈ (MvPolynomial.X w * q).support, ∀ v, μ v ≤ 1 := by
    intro w q hq hzw μ hμ v
    have hmem := MvPolynomial.support_mul (MvPolynomial.X w) q hμ
    rw [Finset.mem_add] at hmem
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := hmem
    rw [hmem_X w μ₁ hμ₁, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hv : w = v
    · subst hv; simp [hzw μ₂ hμ₂]
    · simp [hv, hq μ₂ hμ₂ v]
  have hA_ml : ∀ μ ∈ (goldreich4PinA spec y i).support, ∀ v, μ v ≤ 1 := by
    unfold goldreich4PinA
    exact hsupp_add _ _ (hsupp_add _ _ (hsupp_X _) (hsupp_X _)) (hsupp_C _)
  have hA_zero : ∀ (w : Fin m), w ≠ spec.a₁ i → w ≠ spec.a₂ i →
      ∀ μ ∈ (goldreich4PinA spec y i).support, μ w = 0 := by
    intro w hw1 hw2 μ hμ
    unfold goldreich4PinA at hμ
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h12 | hC
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
      · rw [hmem_X _ _ h1, Finsupp.single_apply]; simp [hw1.symm]
      · rw [hmem_X _ _ h2, Finsupp.single_apply]; simp [hw2.symm]
    · simp [hmem_C _ _ hC]
  fin_cases t
  · -- `(1 + X b) * A = A + X b * A`
    change ∀ μ ∈ ((1 + MvPolynomial.X (spec.b i)) * goldreich4PinA spec y i).support, ∀ v, μ v ≤ 1
    rw [add_mul, one_mul]
    exact hsupp_add _ _ hA_ml
      (hsupp_mul_disj (spec.b i) _ hA_ml (hA_zero (spec.b i) hD.2.1.symm hD.2.2.2.1.symm))
  · -- `(1 + X c) * A = A + X c * A`
    change ∀ μ ∈ ((1 + MvPolynomial.X (spec.c i)) * goldreich4PinA spec y i).support, ∀ v, μ v ≤ 1
    rw [add_mul, one_mul]
    exact hsupp_add _ _ hA_ml
      (hsupp_mul_disj (spec.c i) _ hA_ml (hA_zero (spec.c i) hD.2.2.1.symm hD.2.2.2.2.1.symm))
  · -- `X b * X c * (A + 1) = X b * (X c * (A + 1))`
    change ∀ μ ∈ (MvPolynomial.X (spec.b i) * MvPolynomial.X (spec.c i) *
      (goldreich4PinA spec y i + 1)).support, ∀ v, μ v ≤ 1
    rw [mul_assoc]
    have hA1_ml : ∀ μ ∈ (goldreich4PinA spec y i + 1).support, ∀ v, μ v ≤ 1 :=
      hsupp_add _ _ hA_ml fun μ hμ v => hsupp_C 1 μ (by simpa [map_one] using hμ) v
    have hA1_zero : ∀ (w : Fin m), w ≠ spec.a₁ i → w ≠ spec.a₂ i →
        ∀ μ ∈ (goldreich4PinA spec y i + 1).support, μ w = 0 := by
      intro w hw1 hw2 μ hμ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hA | h1
      · exact hA_zero w hw1 hw2 μ hA
      · simp [hmem_C 1 μ (by simpa [map_one] using h1)]
    have hXc_ml : ∀ μ ∈ (MvPolynomial.X (spec.c i) * (goldreich4PinA spec y i + 1)).support,
        ∀ v, μ v ≤ 1 :=
      hsupp_mul_disj (spec.c i) _ hA1_ml (hA1_zero (spec.c i) hD.2.2.1.symm hD.2.2.2.2.1.symm)
    have hXc_zero_b : ∀ μ ∈ (MvPolynomial.X (spec.c i) * (goldreich4PinA spec y i + 1)).support,
        μ (spec.b i) = 0 := by
      intro μ hμ
      have hmem := MvPolynomial.support_mul _ _ hμ
      rw [Finset.mem_add] at hmem
      obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := hmem
      rw [hmem_X _ _ hμ₁, Finsupp.add_apply, Finsupp.single_apply]
      simp only [hD.2.2.2.2.2.symm, ↓reduceIte, zero_add]
      exact hA1_zero (spec.b i) hD.2.1.symm hD.2.2.2.1.symm μ₂ hμ₂
    exact hsupp_mul_disj (spec.b i) _ hXc_ml hXc_zero_b

/-! #### General PC Compilation Machinery (Prefix Append + Axiom Substitution) -/

private lemma pcStep_append_left {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)} {idx : ℕ} {p : MvPolynomial (Fin m) K}
    (hidx : idx < l₁.length) (hstep : PCStep K m r axioms l₁ idx p) :
    PCStep K m r axioms (l₁ ++ l₂) idx p := by
  cases hstep with
  | axiom_ i hp => exact PCStep.axiom_ i hp
  | linComb a b j k hj hk hj_lt hk_lt hp =>
    refine PCStep.linComb a b j k hj hk
      (by simp; omega) (by simp; omega) ?_
    rw [List.getElem_append_left hj_lt, List.getElem_append_left hk_lt]
    exact hp
  | varMul v j hj hj_lt hp =>
    refine PCStep.varMul v j hj (by simp; omega) ?_
    rw [List.getElem_append_left hj_lt]
    exact hp

private lemma pcStep_append_right {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)} {idx : ℕ} {p : MvPolynomial (Fin m) K}
    (hstep : PCStep K m r axioms l₂ idx p) :
    PCStep K m r axioms (l₁ ++ l₂) (l₁.length + idx) p := by
  cases hstep with
  | axiom_ i hp => exact PCStep.axiom_ i hp
  | linComb a b j k hj hk hj_lt hk_lt hp =>
    refine PCStep.linComb a b (l₁.length + j) (l₁.length + k) (by omega) (by omega)
      (by simp; omega) (by simp; omega) ?_
    rw [List.getElem_append_right (Nat.le_add_right _ _),
        List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hp
  | varMul v j hj hj_lt hp =>
    refine PCStep.varMul v (l₁.length + j) (by omega) (by simp; omega) ?_
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hp

private lemma isPCValid_append {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)}
    (h₁ : IsPCValid axioms l₁) (h₂ : IsPCValid axioms l₂) :
    IsPCValid axioms (l₁ ++ l₂) := by
  intro idx hidx
  by_cases hlt : idx < l₁.length
  · rw [List.getElem_append_left hlt]
    exact pcStep_append_left hlt (h₁ idx hlt)
  · have hge : l₁.length ≤ idx := Nat.le_of_not_lt hlt
    have hsub : idx - l₁.length < l₂.length := by simp at hidx; omega
    have heq : l₁.length + (idx - l₁.length) = idx := Nat.add_sub_cancel' hge
    rw [List.getElem_append_right hge]
    have hstep := pcStep_append_right (l₁ := l₁) (h₂ (idx - l₁.length) hsub)
    rwa [heq] at hstep

private lemma listMaxTotalDegree_append {K : Type*} [Field K] {m : ℕ}
    (l₁ l₂ : List (MvPolynomial (Fin m) K)) :
    listMaxTotalDegree (l₁ ++ l₂) = max (listMaxTotalDegree l₁) (listMaxTotalDegree l₂) := by
  induction l₁ with
  | nil => simp [listMaxTotalDegree]
  | cons p ps ih => simp [listMaxTotalDegree, ih, max_assoc]

private lemma isPCValid_flatMap {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {α : Type*} (L : List α) (f : α → List (MvPolynomial (Fin m) K))
    (hf : ∀ a ∈ L, IsPCValid axioms (f a)) :
    IsPCValid axioms (L.flatMap f) := by
  induction L with
  | nil =>
    intro idx hidx; simp at hidx
  | cons a as ih =>
    rw [List.flatMap_cons]
    exact isPCValid_append (hf a (List.mem_cons_self ..))
      (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

private lemma listMaxTotalDegree_flatMap_le {K : Type*} [Field K] {m : ℕ}
    {α : Type*} (L : List α) (f : α → List (MvPolynomial (Fin m) K)) (d : ℕ)
    (hf : ∀ a ∈ L, listMaxTotalDegree (f a) ≤ d) :
    listMaxTotalDegree (L.flatMap f) ≤ d := by
  induction L with
  | nil => simp [listMaxTotalDegree]
  | cons a as ih =>
    rw [List.flatMap_cons, listMaxTotalDegree_append]
    exact max_le (hf a (List.mem_cons_self ..)) (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))

/-- General PC Proof Compiler: if every axiom in `axioms'` admits a valid PC derivation from
`axioms` of total degree `≤ d₀`, then every `PCProof K m axioms'` compiles to a `PCProof K m axioms`
of total degree `≤ max pf.degree d₀`. -/
theorem pc_compile_from_derivations {K : Type*} [Field K] {m r r' : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {axioms' : Fin r' → MvPolynomial (Fin m) K} {d₀ : ℕ}
    (hderiv : ∀ j : Fin r', ∃ pref : List (MvPolynomial (Fin m) K),
      IsPCValid axioms pref ∧ axioms' j ∈ pref ∧ listMaxTotalDegree pref ≤ d₀)
    (pf : PCProof K m axioms') :
    ∃ pf' : PCProof K m axioms, pf'.degree ≤ max pf.degree d₀ := by
  choose deriv hderiv_spec using hderiv
  let pfx : List (MvPolynomial (Fin m) K) := (List.finRange r').flatMap deriv
  have hpfx_valid : IsPCValid axioms pfx :=
    isPCValid_flatMap _ _ fun j _ => (hderiv_spec j).1
  have hpfx_deg : listMaxTotalDegree pfx ≤ d₀ :=
    listMaxTotalDegree_flatMap_le _ _ d₀ fun j _ => (hderiv_spec j).2.2
  have hpfx_mem : ∀ j : Fin r', ∃ (pos : ℕ) (hpos : pos < pfx.length), pfx[pos]'hpos = axioms' j := by
    intro j
    have hmem : axioms' j ∈ pfx :=
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, (hderiv_spec j).2.1⟩
    exact List.getElem_of_mem hmem
  have hvalid : IsPCValid axioms (pfx ++ pf.lines) := by
    intro idx hidx
    by_cases hlt : idx < pfx.length
    · rw [List.getElem_append_left hlt]
      exact pcStep_append_left hlt (hpfx_valid idx hlt)
    · have hge : pfx.length ≤ idx := Nat.le_of_not_lt hlt
      have hsub : idx - pfx.length < pf.lines.length := by simp at hidx; omega
      rw [List.getElem_append_right hge]
      cases hstep : pf.valid (idx - pfx.length) hsub with
      | axiom_ j hp =>
        obtain ⟨pos, hpos, hpos_eq⟩ := hpfx_mem j
        refine PCStep.linComb 1 0 pos pos (by omega) (by omega)
          (by simp; omega) (by simp; omega) ?_
        rw [List.getElem_append_left hpos, hpos_eq, hp]
        simp
      | linComb a b j k hj hk hj_lt hk_lt hp =>
        refine PCStep.linComb a b (pfx.length + j) (pfx.length + k) (by omega) (by omega)
          (by simp; omega) (by simp; omega) ?_
        rw [List.getElem_append_right (Nat.le_add_right _ _),
            List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hp
      | varMul v j hj hj_lt hp =>
        refine PCStep.varMul v (pfx.length + j) (by omega) (by simp; omega) ?_
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hp
  have href : (pfx ++ pf.lines).getLast? = some 1 := by
    have hne : pf.lines ≠ [] := by
      intro h; have hr := pf.refutes; rw [h] at hr; simp at hr
    rw [List.getLast?_append_of_ne_nil pfx hne]
    exact pf.refutes
  refine ⟨⟨pfx ++ pf.lines, hvalid, href⟩, ?_⟩
  change listMaxTotalDegree (pfx ++ pf.lines) ≤ max pf.degree d₀
  rw [listMaxTotalDegree_append]
  exact max_le (le_trans hpfx_deg (le_max_right _ _)) (le_max_left _ _)

private lemma totalDegree_goldreich4MvPin_le_two {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    (goldreich4MvPin spec y i).totalDegree ≤ 2 := by
  unfold goldreich4MvPin
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; omega
    · rw [MvPolynomial.totalDegree_X]; omega
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]

private lemma totalDegree_boolAxiom_le_two {m : ℕ} (v : Fin m) :
    (MvPolynomial.X (R := ZMod 2) v * MvPolynomial.X v - MvPolynomial.X v).totalDegree ≤ 2 := by
  refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by rw [MvPolynomial.totalDegree_X]; omega))
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_X]

private lemma totalDegree_X_mul_le {m : ℕ} (v : Fin m) (p : MvPolynomial (Fin m) (ZMod 2))
    {d : ℕ} (hd : p.totalDegree ≤ d) :
    (MvPolynomial.X v * p).totalDegree ≤ d + 1 := by
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_X]; omega

/-- **`[ADVANCE 2B]` `Goldreich4` Clause-to-Pin PC Degree-`≤ 4` Compiler:**
Every `PCProof (ZMod 2) m (goldreich4ClausePCAxioms spec y)` of total degree `D` compiles directly
to a `PCProof (ZMod 2) m (goldreich4PCAxioms spec y)` of total degree `≤ max D 4`! -/
theorem goldreich4_clause_pc_to_pin_pc {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2)
    (pf : PCProof (ZMod 2) m (goldreich4ClausePCAxioms spec y)) :
    ∃ pf' : PCProof (ZMod 2) m (goldreich4PCAxioms spec y), pf'.degree ≤ max pf.degree 4 := by
  apply pc_compile_from_derivations (d₀ := 4)
  intro idx
  by_cases hlt : idx.val < 3 * N
  · set i : Fin N := ⟨idx.val / 3, by omega⟩
    have hax_eq : goldreich4ClausePCAxioms spec y idx =
        goldreich4ClausePoly spec y i ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩ := by
      simp [goldreich4ClausePCAxioms, hlt, i]
    generalize (⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = t at hax_eq
    let P := goldreich4MvPin spec y i
    let b := spec.b i
    let c := spec.c i
    let xb : MvPolynomial (Fin m) (ZMod 2) := MvPolynomial.X b
    let xc : MvPolynomial (Fin m) (ZMod 2) := MvPolynomial.X c
    let ub : MvPolynomial (Fin m) (ZMod 2) := xb * xb - xb
    let uc : MvPolynomial (Fin m) (ZMod 2) := xc * xc - xc
    have hP_ax : goldreich4PCAxioms spec y ⟨i.val, by omega⟩ = P := by
      simp [goldreich4PCAxioms, i.isLt, P]
    have hub_ax : goldreich4PCAxioms spec y ⟨N + b.val, by omega⟩ = ub := by
      simp [goldreich4PCAxioms, ub, xb, b]
    have huc_ax : goldreich4PCAxioms spec y ⟨N + c.val, by omega⟩ = uc := by
      simp [goldreich4PCAxioms, uc, xc, c]
    have hP_deg : P.totalDegree ≤ 2 := totalDegree_goldreich4MvPin_le_two spec y i
    have hub_deg : ub.totalDegree ≤ 2 := totalDegree_boolAxiom_le_two b
    have huc_deg : uc.totalDegree ≤ 2 := totalDegree_boolAxiom_le_two c
    obtain ⟨hid0, hid1, hid2⟩ := goldreich4_pin_to_clause_identities spec y i
    fin_cases t
    · -- Clause 0: `[P, xb*P, P + xb*P, ub, xc*ub, (P + xb*P) + xc*ub]`
      let pref : List (MvPolynomial (Fin m) (ZMod 2)) :=
        [P, xb * P, P + xb * P, ub, xc * ub, (P + xb * P) + xc * ub]
      refine ⟨pref, ?_, ?_, ?_⟩
      · intro k hk
        simp only [pref, List.length_cons, List.length_nil] at hk
        interval_cases k
        · exact PCStep.axiom_ ⟨i.val, by omega⟩ hP_ax.symm
        · exact PCStep.varMul b 0 (by omega) (by simp [pref]) rfl
        · exact PCStep.linComb 1 1 0 1 (by omega) (by omega) (by simp [pref]) (by simp [pref]) (by simp [pref])
        · exact PCStep.axiom_ ⟨N + b.val, by omega⟩ hub_ax.symm
        · exact PCStep.varMul c 3 (by omega) (by simp [pref]) rfl
        · exact PCStep.linComb 1 1 2 4 (by omega) (by omega) (by simp [pref]) (by simp [pref]) (by simp [pref])
      · rw [hax_eq]; change goldreich4ClausePoly spec y i ⟨0, by omega⟩ ∈ pref
        rw [← hid0]; simp [pref, P, xb, xc, ub, b, c]
      · simp only [pref, listMaxTotalDegree]
        have d1 : (xb * P).totalDegree ≤ 3 := totalDegree_X_mul_le b P hP_deg
        have d2 : (P + xb * P).totalDegree ≤ 3 :=
          le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) d1)
        have d4 : (xc * ub).totalDegree ≤ 3 := totalDegree_X_mul_le c ub hub_deg
        have d5 : (P + xb * P + xc * ub).totalDegree ≤ 3 :=
          le_trans (MvPolynomial.totalDegree_add _ _) (max_le d2 d4)
        omega
    · -- Clause 1: `[P, xc*P, P + xc*P, uc, xb*uc, (P + xc*P) + xb*uc]`
      let pref : List (MvPolynomial (Fin m) (ZMod 2)) :=
        [P, xc * P, P + xc * P, uc, xb * uc, (P + xc * P) + xb * uc]
      refine ⟨pref, ?_, ?_, ?_⟩
      · intro k hk
        simp only [pref, List.length_cons, List.length_nil] at hk
        interval_cases k
        · exact PCStep.axiom_ ⟨i.val, by omega⟩ hP_ax.symm
        · exact PCStep.varMul c 0 (by omega) (by simp [pref]) rfl
        · exact PCStep.linComb 1 1 0 1 (by omega) (by omega) (by simp [pref]) (by simp [pref]) (by simp [pref])
        · exact PCStep.axiom_ ⟨N + c.val, by omega⟩ huc_ax.symm
        · exact PCStep.varMul b 3 (by omega) (by simp [pref]) rfl
        · exact PCStep.linComb 1 1 2 4 (by omega) (by omega) (by simp [pref]) (by simp [pref]) (by simp [pref])
      · rw [hax_eq]; change goldreich4ClausePoly spec y i ⟨1, by omega⟩ ∈ pref
        rw [← hid1]; simp [pref, P, xb, xc, uc, b, c]
      · simp only [pref, listMaxTotalDegree]
        have d1 : (xc * P).totalDegree ≤ 3 := totalDegree_X_mul_le c P hP_deg
        have d2 : (P + xc * P).totalDegree ≤ 3 :=
          le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by omega) d1)
        have d4 : (xb * uc).totalDegree ≤ 3 := totalDegree_X_mul_le b uc huc_deg
        have d5 : (P + xc * P + xb * uc).totalDegree ≤ 3 :=
          le_trans (MvPolynomial.totalDegree_add _ _) (max_le d2 d4)
        omega
    · -- Clause 2: `[P, xc*P, xb*(xc*P), ub, xc*ub, xc*(xc*ub), xb*(xc*P)+xc*(xc*ub), uc, xb*uc, ...]`
      let pref : List (MvPolynomial (Fin m) (ZMod 2)) :=
        [P, xc * P, xb * (xc * P), ub, xc * ub, xc * (xc * ub),
         xb * (xc * P) + xc * (xc * ub), uc, xb * uc,
         (xb * (xc * P) + xc * (xc * ub)) + xb * uc]
      refine ⟨pref, ?_, ?_, ?_⟩
      · intro k hk
        simp only [pref, List.length_cons, List.length_nil] at hk
        interval_cases k
        · exact PCStep.axiom_ ⟨i.val, by omega⟩ hP_ax.symm
        · exact PCStep.varMul c 0 (by omega) (by simp [pref]) rfl
        · exact PCStep.varMul b 1 (by omega) (by simp [pref]) rfl
        · exact PCStep.axiom_ ⟨N + b.val, by omega⟩ hub_ax.symm
        · exact PCStep.varMul c 3 (by omega) (by simp [pref]) rfl
        · exact PCStep.varMul c 4 (by omega) (by simp [pref]) rfl
        · exact PCStep.linComb 1 1 2 5 (by omega) (by omega) (by simp [pref]) (by simp [pref]) (by simp [pref])
        · exact PCStep.axiom_ ⟨N + c.val, by omega⟩ huc_ax.symm
        · exact PCStep.varMul b 7 (by omega) (by simp [pref]) rfl
        · exact PCStep.linComb 1 1 6 8 (by omega) (by omega) (by simp [pref]) (by simp [pref]) (by simp [pref])
      · rw [hax_eq]; change goldreich4ClausePoly spec y i ⟨2, by omega⟩ ∈ pref
        rw [← hid2]; simp [pref, P, xb, xc, ub, uc, b, c]
      · simp only [pref, listMaxTotalDegree]
        have d1 : (xc * P).totalDegree ≤ 3 := totalDegree_X_mul_le c P hP_deg
        have d2 : (xb * (xc * P)).totalDegree ≤ 4 := totalDegree_X_mul_le b _ d1
        have d4 : (xc * ub).totalDegree ≤ 3 := totalDegree_X_mul_le c ub hub_deg
        have d5 : (xc * (xc * ub)).totalDegree ≤ 4 := totalDegree_X_mul_le c _ d4
        have d6 : (xb * (xc * P) + xc * (xc * ub)).totalDegree ≤ 4 :=
          le_trans (MvPolynomial.totalDegree_add _ _) (max_le d2 d5)
        have d8 : (xb * uc).totalDegree ≤ 3 := totalDegree_X_mul_le b uc huc_deg
        have d9 : (xb * (xc * P) + xc * (xc * ub) + xb * uc).totalDegree ≤ 4 :=
          le_trans (MvPolynomial.totalDegree_add _ _) (max_le d6 (by omega))
        omega
  · -- Boolean axiom `X_v² - X_v`
    let v : Fin m := ⟨idx.val - 3 * N, by omega⟩
    have hax_eq : goldreich4ClausePCAxioms spec y idx =
        goldreich4PCAxioms spec y ⟨N + v.val, by omega⟩ := by
      simp [goldreich4ClausePCAxioms, goldreich4PCAxioms, hlt, v]
    refine ⟨[goldreich4PCAxioms spec y ⟨N + v.val, by omega⟩], ?_, ?_, ?_⟩
    · intro k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      exact PCStep.axiom_ ⟨N + v.val, by omega⟩ rfl
    · rw [hax_eq]; simp
    · simp only [listMaxTotalDegree]
      have hsub : goldreich4PCAxioms spec y ⟨N + v.val, by omega⟩ =
          MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v := by
        simp [goldreich4PCAxioms]
      rw [hsub]
      exact max_le (le_trans (totalDegree_boolAxiom_le_two v) (by norm_num)) (by norm_num)

private lemma pcProof_varDegree_le_degree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    pf.varDegree ≤ pf.degree := by
  unfold PCProof.varDegree PCProof.degree
  induction pf.lines with
  | nil => simp [listMaxTotalDegree]
  | cons p ps ih =>
    simp only [List.foldr_cons, listMaxTotalDegree]
    exact max_le_max (polyVarDegree_le_totalDegree p) ih

/-- **`[ADVANCE 2B]` Unconditional `Ω(m)` PC Degree Lower Bound on the Width-3 `Goldreich4`
Linear-CNF Clause System (Directly from `bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional`!):**
For every `k ≥ 97 * 2^99`, there exist a stretching `Goldreich4` instance `(spec, y)` on
`m = 2k` variables such that `D := k / 2^99 - 1 ≥ 96 = 32 * 3` AND every `PCProof` of the
multilinearized width-3 clause falsity polynomials plus Boolean axioms has `pf.degree > D`! -/
theorem goldreich4_clause_pc_degree_omega_m (k : ℕ) (hk : 97 * 2 ^ 99 ≤ k) :
    ∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
      spec.toPrinter.Avoids y ∧
      32 * 3 ≤ k / 2 ^ 99 - 1 ∧
      (∀ pf : PCProof (ZMod 2) (2 * k) (goldreich4ClausePCAxioms spec y),
        k / 2 ^ 99 - 1 < pf.degree) := by
  have hk103 : 2 ^ 103 ≤ k := by
    have : 2 ^ 103 ≤ 97 * 2 ^ 99 := by norm_num
    omega
  obtain ⟨spec, y, hAvoid, _, hPC, _⟩ :=
    bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional k hk103
  have hD97 : 97 ≤ k / 2 ^ 99 := by
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hk
  refine ⟨spec, y, hAvoid, by omega, fun pf => ?_⟩
  obtain ⟨pf', hdeg⟩ := goldreich4_clause_pc_to_pin_pc spec y pf
  have hlb : k / 2 ^ 99 ≤ pf'.varDegree := (hPC pf').1
  have hvd : pf'.varDegree ≤ pf'.degree := pcProof_varDegree_le_degree pf'
  omega

/-- **`[ADVANCE 2B]` Corollary 0 (Conditional Bridge to Pang's Oct 2026 Corollary 1.3 — Explicit
Hypothesis, ZERO Custom Axioms!):**
Taking Pang (`arXiv:2610.00837v2`, Cor. 1.3) for width-3 linear-CNFs as an explicit hypothesis
`hPang`, our Lean-verified `Goldreich4` family immediately yields Pang's unrestricted General-DAG
`Res(⊕)` size lower bound `pangSize (2 * k) (k / 2^99 - 1)` for every `k ≥ 97 * 2^99`! -/
theorem pang_goldreich4_resxor_dag_size_bridge
    (DAGRefutes : ∀ (m N : ℕ), Goldreich4Spec m N 3 → (Fin N → ZMod 2) → ℕ → Prop)
    (pangSize : ℕ → ℕ → ℕ)
    (hPang : ∀ (m N : ℕ) (spec : Goldreich4Spec m N 3) (y : Fin N → ZMod 2) (D : ℕ),
      32 * 3 ≤ D →
      (∀ pf : PCProof (ZMod 2) m (goldreich4ClausePCAxioms spec y), D < pf.degree) →
      ∀ S : ℕ, DAGRefutes m N spec y S → pangSize m D ≤ S)
    (k : ℕ) (hk : 97 * 2 ^ 99 ≤ k) :
    ∃ (spec : Goldreich4Spec (2 * k) (2 * k + 1) 3) (y : Fin (2 * k + 1) → ZMod 2),
      spec.toPrinter.Avoids y ∧
      ∀ S : ℕ, DAGRefutes (2 * k) (2 * k + 1) spec y S →
        pangSize (2 * k) (k / 2 ^ 99 - 1) ≤ S := by
  obtain ⟨spec, y, hAvoid, hD, hPC⟩ := goldreich4_clause_pc_degree_omega_m k hk
  exact ⟨spec, y, hAvoid, hPang (2 * k) (2 * k + 1) spec y (k / 2 ^ 99 - 1) hD hPC⟩

end Section2SymplecticLiftingAndGoldreich4

/-! ## Section 3 `[ADVANCE 3]` — `I_bool`-Adic Decomposition, 2mm Curvature Hasse Calculus, & Characteristic-2 Nilpotence (Theorems 4, 5, 6) -/

section Section3IBoolAdicHasseAndFrobenius

/-- The Boolean-vanishing ghost generator `u_i = X_i² + X_i ∈ 𝔽₂[X₁, …, Xₙ]`. -/
noncomputable def uVar {n : ℕ} (i : Fin n) : MvPolynomial (Fin n) (ZMod 2) :=
  MvPolynomial.X i ^ 2 + MvPolynomial.X i

/-- Multi-index power `u^γ = ∏_i u_i^{γ_i}`. -/
noncomputable def uPow {n : ℕ} (γ : Fin n →₀ ℕ) : MvPolynomial (Fin n) (ZMod 2) :=
  ∏ i : Fin n, uVar i ^ (γ i)

/-- Squarefree monomial `x^S = ∏_{i ∈ S} X_i`. -/
noncomputable def xSubset {n : ℕ} (S : Finset (Fin n)) : MvPolynomial (Fin n) (ZMod 2) :=
  ∏ i ∈ S, MvPolynomial.X i

/-- Indicator multi-exponent `e_S : Fin n →₀ ℕ` taking value `1` on `S` and `0` outside `S`. -/
noncomputable def indFinsupp {n : ℕ} (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → ι →₀ M) (i : ι) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma mvCoeff_add {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

lemma indFinsupp_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indFinsupp S i = if i ∈ S then 1 else 0 := by
  unfold indFinsupp
  rw [finsupp_sum_apply]
  have hterm : ∀ j ∈ S, (Finsupp.single j 1 : Fin n →₀ ℕ) i = if j = i then 1 else 0 := by
    intro j _; simp [Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm]
  by_cases hi : i ∈ S <;> simp [hi]

lemma xSubset_eq_monomial {n : ℕ} (S : Finset (Fin n)) :
    xSubset S = MvPolynomial.monomial (indFinsupp S) (1 : ZMod 2) := by
  induction S using Finset.induction_on with
  | empty => simp [xSubset, indFinsupp]
  | insert a s ha ih =>
    rw [xSubset, Finset.prod_insert ha, ← xSubset, ih]
    have hind : indFinsupp (insert a s) = Finsupp.single a 1 + indFinsupp s := by
      unfold indFinsupp; exact Finset.sum_insert ha
    rw [hind, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

/-- A polynomial in `𝔽₂[X₁, …, Xₙ]` is multilinear iff every variable has exponent `≤ 1` in every
monomial of its support. -/
def IsMultilinear {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) : Prop :=
  ∀ μ ∈ p.support, ∀ i : Fin n, μ i ≤ 1

lemma isMultilinear_zero {n : ℕ} : IsMultilinear (0 : MvPolynomial (Fin n) (ZMod 2)) := by
  intro μ hμ; simp at hμ

lemma isMultilinear_add {n : ℕ} {p q : MvPolynomial (Fin n) (ZMod 2)}
    (hp : IsMultilinear p) (hq : IsMultilinear q) : IsMultilinear (p + q) := by
  intro μ hμ i
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
  · exact hp μ h1 i
  · exact hq μ h2 i

lemma isMultilinear_xSubset {n : ℕ} (S : Finset (Fin n)) : IsMultilinear (xSubset S) := by
  rw [xSubset_eq_monomial]
  intro μ hμ i
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hμ
  have hEq : indFinsupp S = μ := by
    by_contra hne; simp [hne] at hμ
  rw [← hEq, indFinsupp_apply]
  split_ifs <;> omega

lemma isMultilinear_iff_sum_xSubset {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) :
    IsMultilinear p →
    p = ∑ S : Finset (Fin n), MvPolynomial.C (p.coeff (indFinsupp S)) * xSubset S := by
  intro hml
  ext μ
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ S : Finset (Fin n),
      (MvPolynomial.C (p.coeff (indFinsupp S)) * xSubset S).coeff μ =
      if indFinsupp S = μ then p.coeff (indFinsupp S) else 0 := by
    intro S
    rw [xSubset_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl fun S _ => hterm S]
  by_cases hμ : μ ∈ p.support
  · let Sμ : Finset (Fin n) := Finset.univ.filter fun i => μ i = 1
    have hind : indFinsupp Sμ = μ := by
      ext i
      rw [indFinsupp_apply]
      have hle := hml μ hμ i
      simp only [Sμ, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : μ i = 1
      · simp [h1]
      · simp [h1]; omega
    have huniq : ∀ S : Finset (Fin n), indFinsupp S = μ ↔ S = Sμ := by
      intro S
      constructor
      · intro hS
        ext i
        simp only [Sμ, Finset.mem_filter, Finset.mem_univ, true_and]
        have hi := congrFun (congrArg DFunLike.coe hS) i
        rw [indFinsupp_apply] at hi
        by_cases h : i ∈ S <;> simp [h] at hi <;> simp [h, ← hi]
      · rintro rfl; exact hind
    have hrewrite : ∀ S : Finset (Fin n),
        (if indFinsupp S = μ then p.coeff (indFinsupp S) else 0) =
        if S = Sμ then p.coeff μ else 0 := by
      intro S
      by_cases h : S = Sμ
      · subst h; simp [hind]
      · have hne : indFinsupp S ≠ μ := fun he => h ((huniq S).mp he)
        simp [h, hne]
    rw [Finset.sum_congr rfl fun S _ => hrewrite S]
    simp
  · rw [MvPolynomial.notMem_support_iff] at hμ
    rw [hμ]
    symm
    refine Finset.sum_eq_zero fun S _ => ?_
    split_ifs with hEq
    · rw [hEq, hμ]
    · rfl

/-! ### Part 3A: Canonical `I_bool`-Adic Free-Module Decomposition (Theorem 4) -/

/-- Pointwise & total-degree leading-monomial property of `x^S u^γ`:
every monomial `μ` in `x^S u^γ` satisfies `μ i ≤ 2 * γ i + 1_{i ∈ S}` for all `i`, and the unique
top monomial `2 • γ + e_S` has coefficient `1`. -/
lemma xSubset_mul_uPow_leading {n : ℕ} (S : Finset (Fin n)) (γ : Fin n →₀ ℕ) :
    (∀ μ ∈ (xSubset S * uPow γ).support, ∀ i : Fin n, μ i ≤ 2 * γ i + indFinsupp S i) ∧
    (xSubset S * uPow γ).coeff (2 • γ + indFinsupp S) = 1 := by
  have hprod : xSubset S * uPow γ =
      ∏ i : Fin n, (MvPolynomial.X i ^ (indFinsupp S i) * uVar i ^ (γ i)) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    unfold xSubset
    have hterm : ∀ i : Fin n, MvPolynomial.X (R := ZMod 2) i ^ (indFinsupp S i) =
        if i ∈ S then MvPolynomial.X i else 1 := by
      intro i
      rw [indFinsupp_apply]
      split_ifs <;> simp
    rw [Finset.prod_congr rfl fun i _ => hterm i]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext i; simp
  have hsingle : ∀ (i : Fin n) (s k : ℕ),
      (∀ μ ∈ (MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ k).support,
        (∀ j, j ≠ i → μ j = 0) ∧ μ i ≤ 2 * k + s) ∧
      (MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ k).coeff (Finsupp.single i (2 * k + s)) = 1 := by
    intro i s k
    induction k with
    | zero =>
      have hpow : MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ 0 =
          MvPolynomial.monomial (Finsupp.single i s) 1 := by
        rw [pow_zero, mul_one, MvPolynomial.X_pow_eq_monomial]
      rw [hpow]
      constructor
      · intro μ hμ
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hμ
        have hEq : Finsupp.single i s = μ := by
          by_contra hne; simp [hne] at hμ
        rw [← hEq]
        exact ⟨fun j hj => Finsupp.single_eq_of_ne hj, by simp⟩
      · simp
    | succ k ih =>
      have hstep : MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ (k + 1) =
          (MvPolynomial.X i ^ s * uVar i ^ k) * MvPolynomial.X i ^ 2 +
          (MvPolynomial.X i ^ s * uVar i ^ k) * MvPolynomial.X i := by
        unfold uVar; ring
      rw [hstep]
      have hmul_pow : ∀ (r : ℕ) (p : MvPolynomial (Fin n) (ZMod 2)) (μ : Fin n →₀ ℕ),
          (p * MvPolynomial.X i ^ r).coeff μ =
          if r ≤ μ i then p.coeff (μ - Finsupp.single i r) else 0 := by
        intro r p μ
        rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
        by_cases hle : r ≤ μ i
        · have hfs : Finsupp.single i r ≤ μ := by
            intro j
            rw [Finsupp.single_apply]
            split_ifs with hji
            · subst hji; exact hle
            · exact Nat.zero_le _
          simp [hle, hfs]
        · have hnfs : ¬ (Finsupp.single i r ≤ μ) := by
            intro hfs
            exact hle (by simpa using hfs i)
          simp [hle, hnfs]
      constructor
      · intro μ hμ
        rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
        · rw [MvPolynomial.mem_support_iff, hmul_pow 2] at h1
          by_cases hle2 : 2 ≤ μ i
          · simp only [hle2, ↓reduceIte] at h1
            have hmem : μ - Finsupp.single i 2 ∈ (MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ k).support :=
              MvPolynomial.mem_support_iff.mpr h1
            obtain ⟨hzero, hbound⟩ := ih.1 _ hmem
            refine ⟨fun j hj => ?_, ?_⟩
            · have := hzero j hj
              simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj] at this
              exact this
            · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hbound
              omega
          · simp [hle2] at h1
        · have h2' : μ ∈ ((MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ k) * MvPolynomial.X i ^ 1).support := by
            simpa using h2
          rw [MvPolynomial.mem_support_iff, hmul_pow 1] at h2'
          by_cases hle1 : 1 ≤ μ i
          · simp only [hle1, ↓reduceIte] at h2'
            have hmem : μ - Finsupp.single i 1 ∈ (MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ k).support :=
              MvPolynomial.mem_support_iff.mpr h2'
            obtain ⟨hzero, hbound⟩ := ih.1 _ hmem
            refine ⟨fun j hj => ?_, ?_⟩
            · have := hzero j hj
              simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj] at this
              exact this
            · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hbound
              omega
          · simp [hle1] at h2'
      · rw [mvCoeff_add, hmul_pow 2]
        have h1pow : (MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ k) * MvPolynomial.X i =
            (MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ k) * MvPolynomial.X i ^ 1 := by ring
        rw [h1pow, hmul_pow 1]
        have hle2 : 2 ≤ (Finsupp.single i (2 * (k + 1) + s) : Fin n →₀ ℕ) i := by simp; omega
        have hle1 : 1 ≤ (Finsupp.single i (2 * (k + 1) + s) : Fin n →₀ ℕ) i := by simp; omega
        simp only [hle2, hle1, ↓reduceIte]
        have hsub2 : Finsupp.single i (2 * (k + 1) + s) - Finsupp.single i 2 =
            Finsupp.single i (2 * k + s) := by
          ext j
          simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs <;> omega
        have hsub1 : Finsupp.single i (2 * (k + 1) + s) - Finsupp.single i 1 =
            Finsupp.single i (2 * k + s + 1) := by
          ext j
          simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs <;> omega
        rw [hsub2, hsub1, ih.2]
        have hzero1 : (MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ k).coeff
            (Finsupp.single i (2 * k + s + 1)) = 0 := by
          by_contra hne
          have hmem : Finsupp.single i (2 * k + s + 1) ∈
              (MvPolynomial.X (R := ZMod 2) i ^ s * uVar i ^ k).support :=
            MvPolynomial.mem_support_iff.mpr hne
          have hb := (ih.1 _ hmem).2
          simp at hb
        rw [hzero1, add_zero]
  have hfinset : ∀ I : Finset (Fin n),
      let P := ∏ i ∈ I, (MvPolynomial.X (R := ZMod 2) i ^ (indFinsupp S i) * uVar i ^ (γ i))
      let top : Fin n →₀ ℕ := ∑ i ∈ I, Finsupp.single i (2 * γ i + indFinsupp S i)
      (∀ μ ∈ P.support, (∀ j ∉ I, μ j = 0) ∧ ∀ i ∈ I, μ i ≤ 2 * γ i + indFinsupp S i) ∧
      P.coeff top = 1 := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      dsimp only
      simp only [Finset.prod_empty]
      constructor
      · intro μ hμ
        have h0 : μ = 0 := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hμ
          by_contra hne; simp [Ne.symm hne] at hμ
        simp [h0]
      · simp
    | insert a s ha ih =>
      dsimp only
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      set fa := MvPolynomial.X (R := ZMod 2) a ^ (indFinsupp S a) * uVar a ^ (γ a)
      set Ps := ∏ i ∈ s, (MvPolynomial.X (R := ZMod 2) i ^ (indFinsupp S i) * uVar i ^ (γ i))
      set top_a : Fin n →₀ ℕ := Finsupp.single a (2 * γ a + indFinsupp S a)
      set top_s : Fin n →₀ ℕ := ∑ i ∈ s, Finsupp.single i (2 * γ i + indFinsupp S i)
      have hsa := hsingle a (indFinsupp S a) (γ a)
      constructor
      · intro μ hμ
        have hmem := MvPolynomial.support_mul fa Ps hμ
        rw [Finset.mem_add] at hmem
        obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := hmem
        obtain ⟨hz1, hb1⟩ := hsa.1 μ₁ hμ₁
        obtain ⟨hz2, hb2⟩ := ih.1 μ₂ hμ₂
        constructor
        · intro j hj
          have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a s)
          have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
          rw [Finsupp.add_apply, hz1 j hja, hz2 j hjs, add_zero]
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · rw [Finsupp.add_apply, hz2 i ha, add_zero]; exact hb1
          · have hia : i ≠ a := fun h => ha (h ▸ his)
            rw [Finsupp.add_apply, hz1 i hia, zero_add]; exact hb2 i his
      · rw [MvPolynomial.coeff_mul]
        have honly : ∀ xy ∈ Finset.antidiagonal (top_a + top_s),
            fa.coeff xy.1 * Ps.coeff xy.2 =
            if xy = (top_a, top_s) then 1 else 0 := by
          intro ⟨μ₁, μ₂⟩ hxy
          rw [Finset.mem_antidiagonal] at hxy
          by_cases hEq : (μ₁, μ₂) = (top_a, top_s)
          · cases hEq
            simp only [↓reduceIte]
            have h1 : fa.coeff top_a = 1 := hsa.2
            have h2 : Ps.coeff top_s = 1 := ih.2
            rw [h1, h2, mul_one]
          · simp only [hEq, ↓reduceIte]
            by_contra hne
            have h1 : μ₁ ∈ fa.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
            have h2 : μ₂ ∈ Ps.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
            obtain ⟨hz1, _⟩ := hsa.1 μ₁ h1
            obtain ⟨hz2, _⟩ := ih.1 μ₂ h2
            apply hEq
            have hμ₁_eq : μ₁ = top_a := by
              ext j
              have hj := congrFun (congrArg DFunLike.coe hxy) j
              rw [Finsupp.add_apply, Finsupp.add_apply] at hj
              by_cases hja : j = a
              · subst hja
                have hts : top_s j = 0 := by
                  simp only [top_s, finsupp_sum_apply]
                  refine Finset.sum_eq_zero fun i hi =>
                    Finsupp.single_eq_of_ne (fun h => ha (h ▸ hi))
                rw [hz2 j ha, hts, add_zero, add_zero] at hj
                exact hj
              · rw [hz1 j hja]
                simp [top_a, Finsupp.single_eq_of_ne hja]
            have hμ₂_eq : μ₂ = top_s := by
              have := hxy; rw [hμ₁_eq] at this
              exact add_left_cancel this
            rw [hμ₁_eq, hμ₂_eq]
        rw [Finset.sum_congr rfl honly]
        have hmem : (top_a, top_s) ∈ Finset.antidiagonal (top_a + top_s) :=
          Finset.mem_antidiagonal.mpr rfl
        simp [hmem]
  obtain ⟨hbound, htop⟩ := hfinset Finset.univ
  have htop_eq : (∑ i : Fin n, Finsupp.single i (2 * γ i + indFinsupp S i)) =
      2 • γ + indFinsupp S := by
    ext i
    rw [finsupp_sum_apply]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin n,
        (Finsupp.single j (2 * γ j + indFinsupp S j) : Fin n →₀ ℕ) i =
        if j = i then 2 * γ i + indFinsupp S i else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  rw [hprod]
  exact ⟨fun μ hμ i => (hbound μ hμ).2 i (Finset.mem_univ i), by rwa [← htop_eq]⟩

/-- **`[ADVANCE 3A]` Theorem 4 (Canonical `I_bool`-Adic Free-Module Decomposition — Existence &
Uniqueness):**
Every `C ∈ 𝔽₂[X₁, …, Xₙ]` admits a UNIQUE finitely-supported expansion
`C = ∑_γ g_γ(X) * u^γ` where each `g_γ` is multilinear and `u_i = X_i² + X_i`! -/
theorem ibool_adic_decomposition_exists_unique {n : ℕ} (C : MvPolynomial (Fin n) (ZMod 2)) :
    ∃! g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) (ZMod 2),
      (∀ γ, IsMultilinear (g γ)) ∧
      C = g.sum (fun γ p => p * uPow γ) := by
  let degM : (Fin n →₀ ℕ) → ℕ := fun μ => ∑ i : Fin n, μ i
  have hdegM_eq : ∀ μ : Fin n →₀ ℕ, degM μ = μ.sum (fun _ k => k) := by
    intro μ
    change (∑ i : Fin n, μ i) = ∑ i ∈ μ.support, μ i
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi
  have hex : ∀ (d : ℕ) (p : MvPolynomial (Fin n) (ZMod 2)), p.totalDegree ≤ d →
      ∃ g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) (ZMod 2),
        (∀ γ, IsMultilinear (g γ)) ∧ p = g.sum (fun γ q => q * uPow γ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p hdp
      by_cases hp0 : p = 0
      · subst hp0
        exact ⟨0, fun _ => isMultilinear_zero, by simp⟩
      · let topMon : Finset (Fin n →₀ ℕ) := p.support.filter fun μ => degM μ = p.totalDegree
        let splitS : (Fin n →₀ ℕ) → Finset (Fin n) := fun μ => Finset.univ.filter fun i => μ i % 2 = 1
        let splitG : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun μ =>
          Finsupp.equivFunOnFinite.symm (fun i => μ i / 2)
        have hrecon : ∀ μ : Fin n →₀ ℕ, 2 • splitG μ + indFinsupp (splitS μ) = μ := by
          intro μ
          ext i
          have hG : (splitG μ) i = μ i / 2 := rfl
          simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hG, splitS,
            indFinsupp_apply, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmod := Nat.div_add_mod (μ i) 2
          have hlt : μ i % 2 < 2 := Nat.mod_lt _ (by omega)
          split_ifs with h1 <;> omega
        let gTop : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) (ZMod 2) :=
          ∑ μ ∈ topMon, Finsupp.single (splitG μ) (MvPolynomial.C (p.coeff μ) * xSubset (splitS μ))
        have hgTop_ml : ∀ γ, IsMultilinear (gTop γ) := by
          intro γ
          change IsMultilinear ((∑ μ ∈ topMon,
            Finsupp.single (splitG μ) (MvPolynomial.C (p.coeff μ) * xSubset (splitS μ))) γ)
          rw [finsupp_sum_apply]
          induction topMon using Finset.induction_on with
          | empty => simpa using isMultilinear_zero
          | insert μ s hμs ihs =>
            rw [Finset.sum_insert hμs]
            refine isMultilinear_add ?_ ihs
            rw [Finsupp.single_apply]
            split_ifs
            · rcases zmod2_eq_zero_or_one (p.coeff μ) with h0 | h1
              · simp [h0]; exact isMultilinear_zero
              · simp [h1]; exact isMultilinear_xSubset _
            · exact isMultilinear_zero
        let qTop : MvPolynomial (Fin n) (ZMod 2) := gTop.sum (fun γ q => q * uPow γ)
        have hqTop_eq : qTop = ∑ μ ∈ topMon,
            MvPolynomial.C (p.coeff μ) * (xSubset (splitS μ) * uPow (splitG μ)) := by
          dsimp only [qTop, gTop]
          have hsum_hom : ∀ (S : Finset (Fin n →₀ ℕ))
              (f : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) (ZMod 2)),
              (∑ a ∈ S, f a).sum (fun γ q => q * uPow γ) =
              ∑ a ∈ S, (f a).sum (fun γ q => q * uPow γ) := by
            intro S f
            induction S using Finset.induction_on with
            | empty => simp
            | insert a s has ihs =>
              rw [Finset.sum_insert has, Finset.sum_insert has, Finsupp.sum_add_index']
              · rw [ihs]
              · intro _; simp
              · intro _ _ _; ring
          rw [hsum_hom]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finsupp.sum_single_index (by simp), mul_assoc]
        let p' := p + qTop
        have hdeg_qTop_term : ∀ μ ∈ topMon, ∀ ν ∈ (xSubset (splitS μ) * uPow (splitG μ)).support,
            degM ν ≤ degM μ ∧ (degM ν = degM μ → ν = μ) := by
          intro μ _ ν hν
          have hb := (xSubset_mul_uPow_leading (splitS μ) (splitG μ)).1 ν hν
          have hpw : ∀ i : Fin n, ν i ≤ μ i := by
            intro i
            have := hb i
            have hr := congrFun (congrArg DFunLike.coe (hrecon μ)) i
            simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hr
            omega
          refine ⟨Finset.sum_le_sum fun i _ => hpw i, fun heq => ?_⟩
          ext i
          by_contra hne
          have hlt_i : ν i < μ i := lt_of_le_of_ne (hpw i) hne
          have hsum_lt : degM ν < degM μ :=
            Finset.sum_lt_sum (fun j _ => hpw j) ⟨i, Finset.mem_univ i, hlt_i⟩
          omega
        have hp'_deg_lt : ∀ ν ∈ p'.support, degM ν < p.totalDegree := by
          intro ν hν
          have hle : degM ν ≤ p.totalDegree := by
            rcases Finset.mem_union.mp (MvPolynomial.support_add hν) with h1 | h2
            · rw [hdegM_eq]; exact MvPolynomial.le_totalDegree h1
            · rw [hqTop_eq] at h2
              have hex_μ : ∃ μ ∈ topMon,
                  ν ∈ (MvPolynomial.C (p.coeff μ) * (xSubset (splitS μ) * uPow (splitG μ))).support := by
                by_contra hnone
                push Not at hnone
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at h2
                apply h2
                refine Finset.sum_eq_zero fun μ hμ => ?_
                exact MvPolynomial.notMem_support_iff.mp (hnone μ hμ)
              obtain ⟨μ, hμ, hνμ⟩ := hex_μ
              have hν_in : ν ∈ (xSubset (splitS μ) * uPow (splitG μ)).support := by
                rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hνμ
                exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hνμ)
              have hle1 := (hdeg_qTop_term μ hμ ν hν_in).1
              have hμ_deg : degM μ = p.totalDegree := (Finset.mem_filter.mp hμ).2
              omega
          refine lt_of_le_of_ne hle ?_
          intro hEq
          have hqcoeff : qTop.coeff ν = p.coeff ν := by
            rw [hqTop_eq, MvPolynomial.coeff_sum]
            have hterm : ∀ μ ∈ topMon,
                (MvPolynomial.C (p.coeff μ) * (xSubset (splitS μ) * uPow (splitG μ))).coeff ν =
                if μ = ν then p.coeff ν else 0 := by
              intro μ hμ
              rw [MvPolynomial.coeff_C_mul]
              by_cases hμν : μ = ν
              · subst hμν
                have hlead := (xSubset_mul_uPow_leading (splitS μ) (splitG μ)).2
                rw [hrecon μ] at hlead
                simp [hlead]
              · simp only [hμν, ↓reduceIte]
                have hzero : (xSubset (splitS μ) * uPow (splitG μ)).coeff ν = 0 := by
                  by_contra hnz
                  have hmem := MvPolynomial.mem_support_iff.mpr hnz
                  have hμ_deg : degM μ = p.totalDegree := (Finset.mem_filter.mp hμ).2
                  have := (hdeg_qTop_term μ hμ ν hmem).2 (hEq.trans hμ_deg.symm)
                  exact hμν this.symm
                rw [hzero, mul_zero]
            rw [Finset.sum_congr rfl hterm]
            by_cases hν_top : ν ∈ topMon
            · simp [hν_top]
            · simp only [Finset.sum_ite_eq', hν_top, ↓reduceIte]
              have hν_nsupp : ν ∉ p.support := fun hs => hν_top (Finset.mem_filter.mpr ⟨hs, hEq⟩)
              exact (MvPolynomial.notMem_support_iff.mp hν_nsupp).symm
          have hzero_p' : p'.coeff ν = 0 := by
            dsimp only [p']
            rw [mvCoeff_add, hqcoeff, char2_add_self]
          exact MvPolynomial.mem_support_iff.mp hν hzero_p'
        by_cases hp'0 : p' = 0
        · refine ⟨gTop, hgTop_ml, ?_⟩
          have hp_eq : p = qTop := by
            have := congrArg (· + qTop) hp'0
            simpa [p', add_assoc, char2_add_self] using this
          exact hp_eq
        · have hpos_deg : 0 < p.totalDegree := by
            obtain ⟨ν, hν⟩ := MvPolynomial.support_nonempty.mpr hp'0
            have := hp'_deg_lt ν hν
            omega
          have hp'_td : p'.totalDegree ≤ p.totalDegree - 1 := by
            change p'.support.sup (fun s => s.sum fun _ e => e) ≤ p.totalDegree - 1
            refine Finset.sup_le fun ν hν => ?_
            have := hp'_deg_lt ν hν
            rw [← hdegM_eq]
            omega
          obtain ⟨gRem, hgRem_ml, hgRem_eq⟩ := ih (p.totalDegree - 1) (by omega) p' hp'_td
          refine ⟨gTop + gRem, fun γ => isMultilinear_add (hgTop_ml γ) (hgRem_ml γ), ?_⟩
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
          rw [← hgRem_eq]
          change p = qTop + (p + qTop)
          calc p = (qTop + qTop) + p := by rw [char2_add_self, zero_add]
            _ = qTop + (p + qTop) := by ring
  have huniq : ∀ g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) (ZMod 2),
      (∀ γ, IsMultilinear (g γ)) →
      g.sum (fun γ q => q * uPow γ) = 0 → g = 0 := by
    intro g hgml hsum0
    by_contra hne
    let pairs : Finset ((Fin n →₀ ℕ) × Finset (Fin n)) :=
      (g.support ×ˢ (Finset.univ : Finset (Finset (Fin n)))).filter
        fun p => (g p.1).coeff (indFinsupp p.2) ≠ 0
    have hpairs_ne : pairs.Nonempty := by
      obtain ⟨γ, hγ⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hgγ_ne : g γ ≠ 0 := Finsupp.mem_support_iff.mp hγ
      have hdecomp := isMultilinear_iff_sum_xSubset (g γ) (hgml γ)
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hgγ_ne
      rw [hdecomp]
      refine Finset.sum_eq_zero fun S _ => ?_
      have hnot : (γ, S) ∉ pairs := by rw [hempty]; simp
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        hγ, true_and, not_not] at hnot
      simp [hnot]
    obtain ⟨⟨γ0, S0⟩, hmem0, hmax0⟩ :=
      Finset.exists_max_image pairs (fun p => degM (2 • p.1 + indFinsupp p.2)) hpairs_ne
    let μ0 : Fin n →₀ ℕ := 2 • γ0 + indFinsupp S0
    have hexpand : g.sum (fun γ q => q * uPow γ) =
        ∑ p ∈ pairs, xSubset p.2 * uPow p.1 := by
      unfold Finsupp.sum
      calc ∑ γ ∈ g.support, g γ * uPow γ
          = ∑ γ ∈ g.support, ∑ S : Finset (Fin n),
              MvPolynomial.C ((g γ).coeff (indFinsupp S)) * (xSubset S * uPow γ) := by
              refine Finset.sum_congr rfl fun γ _ => ?_
              conv_lhs => rw [isMultilinear_iff_sum_xSubset (g γ) (hgml γ)]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun S _ => by ring
        _ = ∑ p ∈ g.support ×ˢ (Finset.univ : Finset (Finset (Fin n))),
              MvPolynomial.C ((g p.1).coeff (indFinsupp p.2)) * (xSubset p.2 * uPow p.1) := by
              rw [Finset.sum_product]
        _ = ∑ p ∈ pairs, xSubset p.2 * uPow p.1 := by
              rw [← Finset.sum_filter_add_sum_filter_not
                (g.support ×ˢ (Finset.univ : Finset (Finset (Fin n))))
                (fun p => (g p.1).coeff (indFinsupp p.2) ≠ 0)]
              have hzero : ∑ p ∈ (g.support ×ˢ (Finset.univ : Finset (Finset (Fin n)))).filter
                  (fun p => ¬ (g p.1).coeff (indFinsupp p.2) ≠ 0),
                  MvPolynomial.C ((g p.1).coeff (indFinsupp p.2)) * (xSubset p.2 * uPow p.1) = 0 := by
                refine Finset.sum_eq_zero fun p hp => ?_
                simp only [Finset.mem_filter, not_not] at hp
                simp [hp.2]
              rw [hzero, add_zero]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hc1 : (g p.1).coeff (indFinsupp p.2) = 1 :=
                (zmod2_eq_zero_or_one _).resolve_left (Finset.mem_filter.mp hp).2
              simp [hc1]
    have hcoeff0 : (∑ p ∈ pairs, xSubset p.2 * uPow p.1).coeff μ0 = 0 := by
      rw [← hexpand, hsum0]; rfl
    rw [MvPolynomial.coeff_sum] at hcoeff0
    have honly : ∀ p ∈ pairs, (xSubset p.2 * uPow p.1).coeff μ0 =
        if p = (γ0, S0) then 1 else 0 := by
      intro ⟨γ, S⟩ hp
      by_cases hEq : (γ, S) = (γ0, S0)
      · cases hEq
        simp only [↓reduceIte]
        exact (xSubset_mul_uPow_leading S0 γ0).2
      · simp only [hEq, ↓reduceIte]
        by_contra hnz
        have hsupp : μ0 ∈ (xSubset S * uPow γ).support := MvPolynomial.mem_support_iff.mpr hnz
        have hb := (xSubset_mul_uPow_leading S γ).1 μ0 hsupp
        have hle_deg : degM μ0 ≤ degM (2 • γ + indFinsupp S) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using hb i
        have hmax : degM (2 • γ + indFinsupp S) ≤ degM μ0 := hmax0 (γ, S) hp
        have hEq_deg : degM μ0 = degM (2 • γ + indFinsupp S) := le_antisymm hle_deg hmax
        have hμ_eq : μ0 = 2 • γ + indFinsupp S := by
          ext i
          by_contra hnei
          have hpw : ∀ j : Fin n, μ0 j ≤ (2 • γ + indFinsupp S) j := fun j => by
            simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using hb j
          have hlti : μ0 i < (2 • γ + indFinsupp S) i := lt_of_le_of_ne (hpw i) hnei
          have hsum_lt : degM μ0 < degM (2 • γ + indFinsupp S) :=
            Finset.sum_lt_sum (fun j _ => hpw j) ⟨i, Finset.mem_univ i, hlti⟩
          omega
        apply hEq
        refine Prod.ext ?_ ?_
        · dsimp only; ext i
          have hi : 2 * γ0 i + indFinsupp S0 i = 2 * γ i + indFinsupp S i := by
            have := congrFun (congrArg DFunLike.coe hμ_eq) i
            simpa [μ0, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using this
          rw [indFinsupp_apply, indFinsupp_apply] at hi
          split_ifs at hi <;> omega
        · dsimp only; ext i
          have hi : 2 * γ0 i + indFinsupp S0 i = 2 * γ i + indFinsupp S i := by
            have := congrFun (congrArg DFunLike.coe hμ_eq) i
            simpa [μ0, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using this
          rw [indFinsupp_apply, indFinsupp_apply] at hi
          by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S0 <;> simp [h1, h2] at hi ⊢ <;> omega
    rw [Finset.sum_congr rfl honly] at hcoeff0
    simp [hmem0] at hcoeff0
  obtain ⟨g, hgml, hgeq⟩ := hex C.totalDegree C le_rfl
  refine ⟨g, ⟨hgml, hgeq⟩, fun g' ⟨hg'ml, hg'eq⟩ => ?_⟩
  have hdiff0 : (g' + g).sum (fun γ q => q * uPow γ) = 0 := by
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring), ← hg'eq, ← hgeq]
    exact char2_add_self C
  have hgg' : g' + g = 0 := huniq (g' + g) (fun γ => isMultilinear_add (hg'ml γ) (hgml γ)) hdiff0
  apply Finsupp.ext
  intro γ
  have h0 : g' γ + g γ = 0 := congrFun (congrArg DFunLike.coe hgg') γ
  have hadd := congrArg (· + g γ) h0
  simpa [add_assoc, char2_add_self] using hadd

/-! ### Part 3B: Taylor Shift, Hasse–Schmidt Hyperderivatives, & Characteristic-2 Frobenius (Theorem 6) -/

/-- Formal Taylor shift `C(X) ↦ C(X + ε) ∈ (𝔽₂[X])[ε]`. -/
noncomputable def taylorMap (n : ℕ) :
    MvPolynomial (Fin n) (ZMod 2) →+* MvPolynomial (Fin n) (MvPolynomial (Fin n) (ZMod 2)) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp MvPolynomial.C)
    (fun i => MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i)

/-- Hasse–Schmidt hyperderivative `D^{(α)} C = [ε^α] C(X + ε)` in `𝔽₂[X₁, …, Xₙ]`. -/
noncomputable def hasseDeriv {n : ℕ} (α : Fin n →₀ ℕ) (C : MvPolynomial (Fin n) (ZMod 2)) :
    MvPolynomial (Fin n) (ZMod 2) :=
  (taylorMap n C).coeff α

lemma hasseDeriv_add {n : ℕ} (α : Fin n →₀ ℕ) (p q : MvPolynomial (Fin n) (ZMod 2)) :
    hasseDeriv α (p + q) = hasseDeriv α p + hasseDeriv α q := by
  unfold hasseDeriv; rw [map_add, mvCoeff_add]

lemma hasseDeriv_zero {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) :
    hasseDeriv 0 p = p := by
  unfold hasseDeriv
  have h0 : (MvPolynomial.eval (0 : Fin n → MvPolynomial (Fin n) (ZMod 2))).comp (taylorMap n) =
      RingHom.id (MvPolynomial (Fin n) (ZMod 2)) := by
    ext i <;> simp [taylorMap]
  have hev : (taylorMap n p).coeff 0 =
      MvPolynomial.eval (0 : Fin n → MvPolynomial (Fin n) (ZMod 2)) (taylorMap n p) := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  rw [hev]
  exact congrFun (congrArg DFunLike.coe h0) p

lemma hasseDeriv_C {n : ℕ} (α : Fin n →₀ ℕ) (c : ZMod 2) :
    hasseDeriv α (MvPolynomial.C c) = if α = 0 then MvPolynomial.C c else 0 := by
  unfold hasseDeriv taylorMap
  rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.coeff_C]
  split_ifs with h1 h2 <;> simp_all

lemma hasseDeriv_X {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) :
    hasseDeriv α (MvPolynomial.X i) =
      if α = 0 then MvPolynomial.X i
      else if α = Finsupp.single i 1 then 1
      else 0 := by
  unfold hasseDeriv taylorMap
  rw [MvPolynomial.eval₂Hom_X', mvCoeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_X]
  by_cases h0 : α = 0
  · subst h0
    have hne : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) := by
      intro h; have := congrFun (congrArg DFunLike.coe h) i; simp at this
    simp [hne]
  · simp only [h0, ↓reduceIte, Ne.symm h0, zero_add]
    by_cases h1 : α = Finsupp.single i 1
    · subst h1; simp
    · simp [h1, Ne.symm h1]

/-- Exact characteristic-2 Freshman's Dream for `2^r`-th powers in ANY `ZMod 2`-algebra. -/
lemma char2_add_pow_two_pow {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (r : ℕ) (a b : R) :
    (a + b) ^ (2 ^ r) = a ^ (2 ^ r) + b ^ (2 ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, ih, pow_two, pow_mul, pow_two, pow_mul, pow_two]
    set x := a ^ (2 ^ r)
    set y := b ^ (2 ^ r)
    calc (x + y) * (x + y) = x * x + (x * y + x * y) + y * y := by ring
      _ = x * x + 0 + y * y := by rw [char2_add_self]
      _ = x * x + y * y := by rw [add_zero]

lemma char2_sum_pow_two_pow {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {ι : Type*}
    (r : ℕ) (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ (2 ^ r) = ∑ i ∈ s, f i ^ (2 ^ r) := by
  induction s using Finset.induction_on with
  | empty =>
    have hpos : 2 ^ r ≠ 0 := by positivity
    simp [zero_pow hpos]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, char2_add_pow_two_pow, ih]

/-- **`[ADVANCE 3C]` Theorem 6(1) (Formal Characteristic-2 Frobenius / Nilpotence Identity):**
For EVERY `C ∈ 𝔽₂[X₁, …, Xₙ]`, EVERY `r : ℕ` (`s := 2^r`), and EVERY multi-index `α`:
`D^{(α)}(C^{2^r}) = (D^{(α / 2^r)} C)^{2^r}` if `2^r ∣ α_i` for all `i`, and `0` otherwise! -/
theorem hasseDeriv_pow_two_pow {n : ℕ} (C : MvPolynomial (Fin n) (ZMod 2)) (r : ℕ)
    (α : Fin n →₀ ℕ) :
    hasseDeriv α (C ^ (2 ^ r)) =
      if ∀ i : Fin n, 2 ^ r ∣ α i then
        (hasseDeriv (α.mapRange (· / 2 ^ r) (Nat.zero_div _)) C) ^ (2 ^ r)
      else 0 := by
  unfold hasseDeriv
  rw [map_pow]
  set P := taylorMap n C
  have hPpow : P ^ (2 ^ r) =
      ∑ β ∈ P.support, MvPolynomial.monomial ((2 ^ r) • β) ((P.coeff β) ^ (2 ^ r)) := by
    conv_lhs => rw [P.as_sum]
    rw [char2_sum_pow_two_pow]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.monomial_pow]
  rw [hPpow, MvPolynomial.coeff_sum]
  split_ifs with hdiv
  · let β₀ : Fin n →₀ ℕ := α.mapRange (· / 2 ^ r) (Nat.zero_div _)
    have hβ₀ : (2 ^ r) • β₀ = α := by
      ext i
      simp only [Finsupp.smul_apply, smul_eq_mul, β₀, Finsupp.mapRange_apply]
      exact Nat.mul_div_cancel' (hdiv i)
    have hterm : ∀ β ∈ P.support,
        (MvPolynomial.monomial ((2 ^ r) • β) ((P.coeff β) ^ (2 ^ r))).coeff α =
        if β = β₀ then (P.coeff β₀) ^ (2 ^ r) else 0 := by
      intro β _
      rw [MvPolynomial.coeff_monomial]
      have hiff : (2 ^ r) • β = α ↔ β = β₀ := by
        constructor
        · intro hEq
          ext i
          have hi := congrFun (congrArg DFunLike.coe hEq) i
          simp only [Finsupp.smul_apply, smul_eq_mul] at hi
          simp only [β₀, Finsupp.mapRange_apply, ← hi]
          exact (Nat.mul_div_cancel_left (β i) (Nat.pow_pos (by omega : 0 < 2))).symm
        · rintro rfl; exact hβ₀
      by_cases h : β = β₀
      · subst h; simp [hβ₀]
      · have hne : (2 ^ r) • β ≠ α := fun he => h (hiff.mp he)
        simp [h, hne]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : β₀ ∈ P.support
    · simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]; rfl
    · simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
      have h0 : P.coeff β₀ = 0 := MvPolynomial.notMem_support_iff.mp hmem
      have hpos : 2 ^ r ≠ 0 := by positivity
      change 0 = (P.coeff β₀) ^ (2 ^ r)
      rw [h0, zero_pow hpos]
  · refine Finset.sum_eq_zero fun β _ => ?_
    rw [MvPolynomial.coeff_monomial]
    have hne : (2 ^ r) • β ≠ α := by
      intro hEq
      apply hdiv
      intro i
      have hi := congrFun (congrArg DFunLike.coe hEq) i
      simp only [Finsupp.smul_apply, smul_eq_mul] at hi
      exact ⟨β i, hi.symm⟩
    simp [hne]

/-- **Corollary (Theorem 6(1b) — Zero Mixed 2mm Curvature & Zero Odd Derivatives of Squares):**
For every `r ≥ 1`, every odd-coordinate derivative `D^{(α)}(C^{2^r})` vanishes identically;
in particular `D^{(e_i + e_j)}(C^2) = 0` for `i ≠ j` and `D^{(e_i)}(C^2) = 0`! -/
theorem hasseDeriv_pow_two_pow_eq_zero_of_odd {n : ℕ} (C : MvPolynomial (Fin n) (ZMod 2))
    {r : ℕ} (hr : 1 ≤ r) (α : Fin n →₀ ℕ) (hodd : ∃ i : Fin n, ¬ (2 ∣ α i)) :
    hasseDeriv α (C ^ (2 ^ r)) = 0 := by
  rw [hasseDeriv_pow_two_pow]
  have hndiv : ¬ (∀ i : Fin n, 2 ^ r ∣ α i) := by
    intro hall
    obtain ⟨i, hi⟩ := hodd
    have h2 : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
    exact hi (dvd_trans h2 (hall i))
  simp [hndiv]

theorem hasseDeriv_sq_mixed_zero {n : ℕ} (C : MvPolynomial (Fin n) (ZMod 2))
    {i j : Fin n} (hij : i ≠ j) :
    hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) (C ^ 2) = 0 := by
  have h := hasseDeriv_pow_two_pow_eq_zero_of_odd C (r := 1) (le_refl 1)
    (Finsupp.single i 1 + Finsupp.single j 1)
    ⟨i, by simp [Finsupp.single_eq_of_ne hij]⟩
  simpa using h

theorem hasseDeriv_sq_diag_eval {n : ℕ} (C : MvPolynomial (Fin n) (ZMod 2))
    (i : Fin n) (b : Fin n → ZMod 2) :
    MvPolynomial.eval b (hasseDeriv (Finsupp.single i 2) (C ^ 2)) =
      MvPolynomial.eval b (hasseDeriv (Finsupp.single i 1) C) := by
  have h := hasseDeriv_pow_two_pow C 1 (Finsupp.single i 2)
  have hdiv : ∀ j : Fin n, 2 ^ 1 ∣ (Finsupp.single i 2 : Fin n →₀ ℕ) j := by
    intro j
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  have hmap : (Finsupp.single i 2 : Fin n →₀ ℕ).mapRange (· / 2 ^ 1) (Nat.zero_div _) =
      Finsupp.single i 1 := by
    ext j
    simp only [Finsupp.mapRange_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have h' : hasseDeriv (Finsupp.single i 2) (C ^ 2) = (hasseDeriv (Finsupp.single i 1) C) ^ 2 := by
    have h1 := h
    rw [pow_one] at h1
    split_ifs at h1 with hcond
    · rw [← hmap]; simpa [pow_one] using h1
    · exfalso; exact hcond (by simpa [pow_one] using hdiv)
  rw [h', map_pow]
  rcases zmod2_eq_zero_or_one (MvPolynomial.eval b (hasseDeriv (Finsupp.single i 1) C)) with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ### Part 3C: Discrete Differences, `evalTaylor`, & Exact 1mm / 2mm Curvature Recovery (Theorem 5) -/

/-- Flip coordinates in subset `S` of a Boolean vector `b : Fin n → ZMod 2`. -/
def flipSubset {n : ℕ} (b : Fin n → ZMod 2) (S : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ S then b i + 1 else b i

/-- Subset discrete difference `(Δ_S p)(b) = ∑_{T ⊆ S} p(b ⊕ e_T)` over `𝔽₂`. -/
noncomputable def discreteDiff {n : ℕ} (S : Finset (Fin n))
    (p : MvPolynomial (Fin n) (ZMod 2)) (b : Fin n → ZMod 2) : ZMod 2 :=
  ∑ T ∈ S.powerset, MvPolynomial.eval (flipSubset b T) p

lemma discreteDiff_empty {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2)) (b : Fin n → ZMod 2) :
    discreteDiff ∅ p b = MvPolynomial.eval b p := by
  have hf : flipSubset b ∅ = b := by ext i; simp [flipSubset]
  simp [discreteDiff, hf]

lemma discreteDiff_singleton {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) :
    discreteDiff {i} p b = MvPolynomial.eval (flipSubset b {i}) p + MvPolynomial.eval b p := by
  unfold discreteDiff
  have hp : ({i} : Finset (Fin n)).powerset = {∅, {i}} := by
    ext T; simp [Finset.subset_singleton_iff]
  have hf : flipSubset b ∅ = b := by ext j; simp [flipSubset]
  rw [hp, Finset.sum_pair (Finset.empty_ne_singleton i), hf, add_comm]

lemma discreteDiff_add {n : ℕ} (S : Finset (Fin n)) (p q : MvPolynomial (Fin n) (ZMod 2))
    (b : Fin n → ZMod 2) :
    discreteDiff S (p + q) b = discreteDiff S p b + discreteDiff S q b := by
  simp [discreteDiff, map_add, Finset.sum_add_distrib]

/-- Specialized Taylor shift at a Boolean corner `b : Fin n → ZMod 2`: `C(X) ↦ C(b + ε)`. -/
noncomputable def evalTaylor {n : ℕ} (b : Fin n → ZMod 2) :
    MvPolynomial (Fin n) (ZMod 2) →+* MvPolynomial (Fin n) (ZMod 2) :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C (b i) + MvPolynomial.X i)

lemma coeff_evalTaylor {n : ℕ} (b : Fin n → ZMod 2) (α : Fin n →₀ ℕ)
    (p : MvPolynomial (Fin n) (ZMod 2)) :
    (evalTaylor b p).coeff α = MvPolynomial.eval b (hasseDeriv α p) := by
  unfold hasseDeriv
  have hcomp : evalTaylor b = (MvPolynomial.map (MvPolynomial.eval b)).comp (taylorMap n) := by
    ext i <;> simp [evalTaylor, taylorMap]
  have hp := congrFun (congrArg DFunLike.coe hcomp) p
  simp only [RingHom.comp_apply] at hp
  rw [hp, MvPolynomial.coeff_map]

lemma evalTaylor_uVar {n : ℕ} (b : Fin n → ZMod 2) (i : Fin n) :
    evalTaylor b (uVar i) = uVar i := by
  unfold uVar evalTaylor
  simp only [map_add, map_pow, MvPolynomial.eval₂Hom_X']
  have hbi : b i ^ 2 + b i = 0 := by
    rcases zmod2_eq_zero_or_one (b i) with h | h
    · simp [h]
    · rw [h]; decide
  have hsq : (MvPolynomial.C (b i) + MvPolynomial.X i) ^ 2 =
      MvPolynomial.C (b i ^ 2) + MvPolynomial.X i ^ 2 := by
    have h := char2_add_pow_two_pow 1 (MvPolynomial.C (b i)) (MvPolynomial.X (R := ZMod 2) i)
    rw [pow_one] at h
    rw [h, map_pow]
  rw [hsq]
  calc MvPolynomial.C (b i ^ 2) + MvPolynomial.X i ^ 2 + (MvPolynomial.C (b i) + MvPolynomial.X i)
      = MvPolynomial.C (b i ^ 2 + b i) + (MvPolynomial.X i ^ 2 + MvPolynomial.X i) := by
          rw [map_add]; ring
    _ = MvPolynomial.X i ^ 2 + MvPolynomial.X i := by rw [hbi, map_zero, zero_add]

lemma evalTaylor_uPow {n : ℕ} (b : Fin n → ZMod 2) (γ : Fin n →₀ ℕ) :
    evalTaylor b (uPow γ) = uPow γ := by
  unfold uPow
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => by rw [map_pow, evalTaylor_uVar]

/-- Exact multilinear Taylor expansion at a Boolean corner `b`:
`g(b + ε) = ∑_S (Δ_S g)(b) · ε^S` for every multilinear `g`! -/
lemma evalTaylor_multilinear {n : ℕ} (b : Fin n → ZMod 2)
    {g : MvPolynomial (Fin n) (ZMod 2)} (hg : IsMultilinear g) :
    evalTaylor b g = ∑ S : Finset (Fin n), MvPolynomial.C (discreteDiff S g b) * xSubset S := by
  have hmon : ∀ A : Finset (Fin n),
      evalTaylor b (xSubset A) =
        ∑ S : Finset (Fin n), MvPolynomial.C (discreteDiff S (xSubset A) b) * xSubset S := by
    intro A
    have hexp : evalTaylor b (xSubset A) =
        ∑ S ∈ A.powerset, MvPolynomial.C (∏ i ∈ A \ S, b i) * xSubset S := by
      unfold xSubset evalTaylor
      rw [map_prod]
      simp only [MvPolynomial.eval₂Hom_X']
      have hcomm : (∏ i ∈ A, (MvPolynomial.C (b i) + MvPolynomial.X i)) =
          ∏ i ∈ A, (MvPolynomial.X i + MvPolynomial.C (b i)) :=
        Finset.prod_congr rfl fun i _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [mul_comm, map_prod]
    have hdiff : ∀ S : Finset (Fin n),
        discreteDiff S (xSubset A) b = if S ⊆ A then ∏ i ∈ A \ S, b i else 0 := by
      intro S
      unfold discreteDiff
      by_cases hSA : S ⊆ A
      · simp only [hSA, ↓reduceIte]
        have hfactor : ∀ T ∈ S.powerset,
            MvPolynomial.eval (flipSubset b T) (xSubset A) =
              (∏ i ∈ A \ S, b i) * (∏ i ∈ S, if i ∈ T then b i + 1 else b i) := by
          intro T hT
          unfold xSubset
          rw [map_prod]
          have hdisj : Disjoint (A \ S) S := Finset.sdiff_disjoint
          have hunion : (A \ S) ∪ S = A := Finset.sdiff_union_of_subset hSA
          conv_lhs => rw [← hunion, Finset.prod_union hdisj]
          congr 1
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hiT : i ∉ T := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_powerset.mp hT h)
            simp [flipSubset, hiT]
          · refine Finset.prod_congr rfl fun i _ => by simp [flipSubset]
        rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
        have hsum1 : ∑ T ∈ S.powerset, ∏ i ∈ S, (if i ∈ T then b i + 1 else b i) = 1 := by
          have hprod_add : ∏ i ∈ S, ((b i + 1) + b i) =
              ∑ T ∈ S.powerset, (∏ i ∈ T, (b i + 1)) * (∏ i ∈ S \ T, b i) := Finset.prod_add _ _ _
          have hlhs : ∏ i ∈ S, ((b i + 1) + b i) = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            calc (b i + 1) + b i = (b i + b i) + 1 := by ring
              _ = 0 + 1 := by rw [char2_add_self]
              _ = 1 := zero_add _
          have hEq_sum : ∑ T ∈ S.powerset, ∏ i ∈ S, (if i ∈ T then b i + 1 else b i) =
              ∑ T ∈ S.powerset, (∏ i ∈ T, (b i + 1)) * (∏ i ∈ S \ T, b i) := by
            refine Finset.sum_congr rfl fun T hT => ?_
            have hTS : T ⊆ S := Finset.mem_powerset.mp hT
            calc ∏ i ∈ S, (if i ∈ T then b i + 1 else b i)
                = ∏ i ∈ T ∪ (S \ T), (if i ∈ T then b i + 1 else b i) := by
                    rw [Finset.union_sdiff_of_subset hTS]
              _ = (∏ i ∈ T, (if i ∈ T then b i + 1 else b i)) *
                  (∏ i ∈ S \ T, (if i ∈ T then b i + 1 else b i)) :=
                    Finset.prod_union Finset.disjoint_sdiff
              _ = (∏ i ∈ T, (b i + 1)) * (∏ i ∈ S \ T, b i) := by
                    congr 1
                    · refine Finset.prod_congr rfl fun i hi => by simp [hi]
                    · refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
          rw [hEq_sum, ← hprod_add, hlhs]
        rw [hsum1, mul_one]
      · simp only [hSA, ↓reduceIte]
        have hex_j : ∃ j ∈ S, j ∉ A := by
          by_contra hall; push Not at hall; exact hSA hall
        obtain ⟨j, hjS, hjA⟩ := hex_j
        have hpart : S.powerset =
            (S.erase j).powerset ∪ ((S.erase j).powerset.image (insert j)) := by
          ext T
          simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hTS
            by_cases hjT : j ∈ T
            · right
              refine ⟨T.erase j, fun u hu => ?_, Finset.insert_erase hjT⟩
              have ⟨hne, huT⟩ := Finset.mem_erase.mp hu
              exact Finset.mem_erase.mpr ⟨hne, hTS huT⟩
            · left
              intro u hu
              exact Finset.mem_erase.mpr ⟨fun h => hjT (h ▸ hu), hTS hu⟩
          · rintro (hT | ⟨E, hE, rfl⟩)
            · exact hT.trans (Finset.erase_subset _ _)
            · exact Finset.insert_subset hjS (hE.trans (Finset.erase_subset _ _))
        have hdisj : Disjoint (S.erase j).powerset ((S.erase j).powerset.image (insert j)) := by
          rw [Finset.disjoint_left]
          intro T hT1 hT2
          obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp hT2
          exact (Finset.notMem_erase j S) (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self j E))
        rw [hpart, Finset.sum_union hdisj, Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun E _ => ?_
          have heq : MvPolynomial.eval (flipSubset b (insert j E)) (xSubset A) =
              MvPolynomial.eval (flipSubset b E) (xSubset A) := by
            unfold xSubset
            rw [map_prod, map_prod]
            refine Finset.prod_congr rfl fun i hiA => ?_
            have hij : i ≠ j := fun h => hjA (h ▸ hiA)
            simp [flipSubset, hij]
          rw [heq, char2_add_self]
        · intro E₁ hE₁ E₂ hE₂ hEq
          have h1 : j ∉ E₁ := fun h => (Finset.notMem_erase j S) (Finset.mem_powerset.mp hE₁ h)
          have h2 : j ∉ E₂ := fun h => (Finset.notMem_erase j S) (Finset.mem_powerset.mp hE₂ h)
          have := congrArg (fun U => U.erase j) hEq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hexp]
    have hsum_split : ∑ S : Finset (Fin n), MvPolynomial.C (discreteDiff S (xSubset A) b) * xSubset S =
        ∑ S ∈ A.powerset, MvPolynomial.C (∏ i ∈ A \ S, b i) * xSubset S := by
      rw [← Finset.sum_subset (Finset.subset_univ A.powerset)]
      · refine Finset.sum_congr rfl fun S hS => by
          have hSA : S ⊆ A := Finset.mem_powerset.mp hS
          simp [hdiff S, hSA]
      · intro S _ hS
        have hNSA : ¬ S ⊆ A := by simpa using hS
        simp [hdiff S, hNSA]
    exact hsum_split.symm
  conv_lhs => rw [isMultilinear_iff_sum_xSubset g hg]
  rw [map_sum]
  have h1 : ∀ A : Finset (Fin n),
      evalTaylor b (MvPolynomial.C (g.coeff (indFinsupp A)) * xSubset A) =
      ∑ S : Finset (Fin n),
        MvPolynomial.C (g.coeff (indFinsupp A) * discreteDiff S (xSubset A) b) * xSubset S := by
    intro A
    rw [map_mul, evalTaylor, MvPolynomial.eval₂Hom_C, ← evalTaylor, hmon A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by rw [map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun A _ => h1 A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  conv_rhs => rw [isMultilinear_iff_sum_xSubset g hg]
  unfold discreteDiff
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => by rw [← Finset.mul_sum]

lemma coeff_evalTaylor_multilinear {n : ℕ} (b : Fin n → ZMod 2)
    {g : MvPolynomial (Fin n) (ZMod 2)} (hg : IsMultilinear g) (α : Fin n →₀ ℕ) :
    (evalTaylor b g).coeff α =
      if ∀ i : Fin n, α i ≤ 1 then
        discreteDiff (Finset.univ.filter fun i => α i = 1) g b
      else 0 := by
  rw [evalTaylor_multilinear b hg, MvPolynomial.coeff_sum]
  have hterm : ∀ S : Finset (Fin n),
      (MvPolynomial.C (discreteDiff S g b) * xSubset S).coeff α =
      if indFinsupp S = α then discreteDiff S g b else 0 := by
    intro S
    rw [xSubset_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl fun S _ => hterm S]
  split_ifs with hml
  · let Sα : Finset (Fin n) := Finset.univ.filter fun i => α i = 1
    have hind : indFinsupp Sα = α := by
      ext i
      rw [indFinsupp_apply]
      have hle := hml i
      simp only [Sα, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : α i = 1
      · simp [h1]
      · simp [h1]; omega
    have hrew : ∀ S : Finset (Fin n),
        (if indFinsupp S = α then discreteDiff S g b else 0) =
        if S = Sα then discreteDiff Sα g b else 0 := by
      intro S
      by_cases h : S = Sα
      · subst h; simp [hind]
      · have hne : indFinsupp S ≠ α := by
          intro hEq
          apply h
          ext i
          have hi := congrFun (congrArg DFunLike.coe hEq) i
          rw [indFinsupp_apply] at hi
          simp only [Sα, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hS : i ∈ S <;> simp [hS] at hi ⊢ <;> omega
        simp [h, hne]
    rw [Finset.sum_congr rfl fun S _ => hrew S]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  · refine Finset.sum_eq_zero fun S _ => ?_
    have hne : indFinsupp S ≠ α := by
      intro hEq
      apply hml
      intro i
      rw [← hEq, indFinsupp_apply]
      split_ifs <;> omega
    simp [hne]

/-- Lower bound on every exponent of `uPow γ`: every monomial `μ` in `u^γ` satisfies `γ i ≤ μ i`
for every coordinate `i`. -/
lemma uPow_support_ge {n : ℕ} (γ : Fin n →₀ ℕ) :
    ∀ μ ∈ (uPow γ).support, ∀ i : Fin n, γ i ≤ μ i := by
  have hsingle : ∀ (i : Fin n) (k : ℕ),
      ∀ μ ∈ (uVar (n := n) i ^ k).support, k ≤ μ i := by
    intro i k
    induction k with
    | zero => intro μ _ ; exact Nat.zero_le _
    | succ k ih =>
      have hstep : uVar (n := n) i ^ (k + 1) = uVar i ^ k * MvPolynomial.X i ^ 2 + uVar i ^ k * MvPolynomial.X i := by
        unfold uVar; ring
      rw [hstep]
      intro μ hμ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
      · have hm := MvPolynomial.support_mul _ _ h1
        rw [Finset.mem_add] at hm
        obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := hm
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hμ₂
        have hEq : Finsupp.single i 2 = μ₂ := by by_contra h; simp [h] at hμ₂
        have hk := ih μ₁ hμ₁
        rw [← hEq, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      · have hm := MvPolynomial.support_mul _ _ h2
        rw [Finset.mem_add] at hm
        obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hμ₂
        have hEq : Finsupp.single i 1 = μ₂ := by by_contra h; simp [h] at hμ₂
        have hk := ih μ₁ hμ₁
        rw [← hEq, Finsupp.add_apply, Finsupp.single_eq_same]; omega
  have hprod : ∀ I : Finset (Fin n), ∀ μ ∈ (∏ i ∈ I, uVar i ^ (γ i)).support,
      ∀ i ∈ I, γ i ≤ μ i := by
    intro I
    induction I using Finset.induction_on with
    | empty => intro _ _ _ hi; simp at hi
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro μ hμ i hi
      have hm := MvPolynomial.support_mul _ _ hμ
      rw [Finset.mem_add] at hm
      obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := hm
      rw [Finsupp.add_apply]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_trans (hsingle i (γ i) μ₁ hμ₁) (Nat.le_add_right _ _)
      · exact le_trans (ih μ₂ hμ₂ i his) (Nat.le_add_left _ _)
  intro μ hμ i
  exact hprod Finset.univ μ hμ i (Finset.mem_univ i)

/-- Coefficient of `uPow (indFinsupp T)` at any squarefree exponent `μ`: equals `1` iff `μ = indFinsupp T`! -/
lemma coeff_uPow_indFinsupp_of_le_one {n : ℕ} (T : Finset (Fin n)) (μ : Fin n →₀ ℕ)
    (hμ : ∀ i : Fin n, μ i ≤ 1) :
    (uPow (indFinsupp T)).coeff μ = if μ = indFinsupp T then 1 else 0 := by
  have hprod : uPow (indFinsupp T) = ∏ i ∈ T, (MvPolynomial.X i + MvPolynomial.X i ^ 2) := by
    unfold uPow uVar
    have hterm : ∀ i : Fin n, (MvPolynomial.X (R := ZMod 2) i ^ 2 + MvPolynomial.X i) ^ (indFinsupp T i) =
        if i ∈ T then MvPolynomial.X i + MvPolynomial.X i ^ 2 else 1 := by
      intro i; rw [indFinsupp_apply]
      split_ifs
      · simp [add_comm]
      · simp
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp
  rw [hprod, Finset.prod_add, MvPolynomial.coeff_sum]
  have hterm : ∀ A ∈ T.powerset,
      ((∏ i ∈ A, MvPolynomial.X (R := ZMod 2) i) *
        ∏ i ∈ T \ A, MvPolynomial.X i ^ 2).coeff μ =
      if A = T ∧ μ = indFinsupp T then 1 else 0 := by
    intro A hA
    have hAT : A ⊆ T := Finset.mem_powerset.mp hA
    have hmon1 : (∏ i ∈ A, MvPolynomial.X (R := ZMod 2) i) = MvPolynomial.monomial (indFinsupp A) 1 :=
      xSubset_eq_monomial A
    have hmon2 : (∏ i ∈ T \ A, MvPolynomial.X (R := ZMod 2) i ^ 2) =
        MvPolynomial.monomial (2 • indFinsupp (T \ A)) 1 := by
      clear hmon1
      induction (T \ A) using Finset.induction_on with
      | empty => simp [indFinsupp]
      | insert a s has ih =>
        rw [Finset.prod_insert has, ih, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
        congr 1
        have hind : indFinsupp (insert a s) = Finsupp.single a 1 + indFinsupp s := by
          unfold indFinsupp; exact Finset.sum_insert has
        rw [hind, smul_add, Finsupp.smul_single]
        simp
    rw [hmon1, hmon2, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    by_cases hEqA : A = T
    · subst hEqA
      simp only [Finset.sdiff_self, indFinsupp, Finset.sum_empty, smul_zero, add_zero, true_and]
      by_cases hμT : μ = ∑ i ∈ A, Finsupp.single i 1
      · simp [hμT]
      · simp [hμT, Ne.symm hμT]
    · simp only [hEqA, false_and, ↓reduceIte]
      obtain ⟨j, hj⟩ := Finset.sdiff_nonempty.mpr (fun h => hEqA (hAT.antisymm h))
      have hne : indFinsupp A + 2 • indFinsupp (T \ A) ≠ μ := by
        intro hEq
        have hjval := congrFun (congrArg DFunLike.coe hEq) j
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, indFinsupp_apply, hj,
          ↓reduceIte] at hjval
        have := hμ j
        omega
      simp [hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hμT : μ = indFinsupp T <;> simp [hμT]

/-- **`[ADVANCE 3B]` Theorem 5(4) (General Squarefree Subset Hasse Recursion):**
For `C = g.sum (fun γ p => p * uPow γ)` with every `g γ` multilinear, every subset `S : Finset (Fin n)`,
and every Boolean corner `b : Fin n → ZMod 2`:
`(D^{(e_S)} C)(b) = ∑_{T ⊆ S} (Δ_{S \ T} g_{e_T})(b)`! -/
theorem hasseDeriv_squarefree_ibool {n : ℕ}
    (g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) (ZMod 2))
    (hg : ∀ γ, IsMultilinear (g γ))
    (S : Finset (Fin n)) (b : Fin n → ZMod 2) :
    let C := g.sum (fun γ p => p * uPow γ)
    MvPolynomial.eval b (hasseDeriv (indFinsupp S) C) =
      ∑ T ∈ S.powerset, discreteDiff (S \ T) (g (indFinsupp T)) b := by
  intro C
  rw [← coeff_evalTaylor]
  dsimp only [C, Finsupp.sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hgamma : ∀ γ : Fin n →₀ ℕ,
      (evalTaylor b (g γ * uPow γ)).coeff (indFinsupp S) =
      if ∀ i : Fin n, γ i ≤ indFinsupp S i then
        discreteDiff (S \ (Finset.univ.filter fun i => γ i = 1)) (g γ) b
      else 0 := by
    intro γ
    rw [map_mul, evalTaylor_uPow, MvPolynomial.coeff_mul]
    split_ifs with hγS
    · let T : Finset (Fin n) := Finset.univ.filter fun i => γ i = 1
      have hγ_eq : γ = indFinsupp T := by
        ext i
        rw [indFinsupp_apply]
        have hi := hγS i
        rw [indFinsupp_apply] at hi
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs at hi ⊢ <;> omega
      have hTS : T ⊆ S := by
        intro i hi
        have h1 : γ i = 1 := (Finset.mem_filter.mp hi).2
        have hle := hγS i
        rw [indFinsupp_apply] at hle
        by_contra hni; simp [hni] at hle; omega
      have hsum_ind : indFinsupp (S \ T) + indFinsupp T = indFinsupp S := by
        ext i
        simp only [Finsupp.add_apply, indFinsupp_apply, Finset.mem_sdiff]
        by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT]
        exact absurd (hTS hiT) hiS
      have hterm : ∀ xy ∈ Finset.antidiagonal (indFinsupp S),
          (evalTaylor b (g γ)).coeff xy.1 * (uPow γ).coeff xy.2 =
          if xy = (indFinsupp (S \ T), indFinsupp T) then discreteDiff (S \ T) (g γ) b else 0 := by
        intro ⟨α₁, α₂⟩ hxy
        rw [Finset.mem_antidiagonal] at hxy
        dsimp only at hxy
        have hα₂_le1 : ∀ i : Fin n, α₂ i ≤ 1 := by
          intro i
          have hi := congrFun (congrArg DFunLike.coe hxy) i
          rw [Finsupp.add_apply, indFinsupp_apply] at hi
          split_ifs at hi <;> omega
        rw [hγ_eq, coeff_uPow_indFinsupp_of_le_one T α₂ hα₂_le1, ← hγ_eq]
        by_cases h2 : α₂ = indFinsupp T
        · subst h2
          have h1 : α₁ = indFinsupp (S \ T) := add_right_cancel (hxy.trans hsum_ind.symm)
          subst h1
          have hcond_u : (if indFinsupp T = γ then (1 : ZMod 2) else 0) = 1 := by
            simp [hγ_eq]
          have hcond_rhs : (if (indFinsupp (S \ T), indFinsupp T) = (indFinsupp (S \ T), γ) then
              discreteDiff (S \ T) (g γ) b else 0) = discreteDiff (S \ T) (g γ) b := by
            simp [hγ_eq]
          rw [hcond_u, mul_one, hcond_rhs, coeff_evalTaylor_multilinear b (hg γ)]
          have hle1 : ∀ i : Fin n, indFinsupp (S \ T) i ≤ 1 := fun i => by
            rw [indFinsupp_apply]; split_ifs <;> omega
          split_ifs with hcheck
          · have hfeq : (Finset.univ.filter fun i : Fin n => indFinsupp (S \ T) i = 1) = S \ T := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, indFinsupp_apply]
              by_cases h : i ∈ S \ T <;> simp [h]
            rw [hfeq]
          · exact absurd hle1 hcheck
        · have h2' : α₂ ≠ γ := by rwa [hγ_eq]
          simp [h2']
      rw [Finset.sum_congr rfl hterm]
      have hmem : (indFinsupp (S \ T), indFinsupp T) ∈ Finset.antidiagonal (indFinsupp S) :=
        Finset.mem_antidiagonal.mpr hsum_ind
      simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
      rfl
    · refine Finset.sum_eq_zero fun ⟨α₁, α₂⟩ hxy => ?_
      rw [Finset.mem_antidiagonal] at hxy
      dsimp only at hxy
      have hzero : (uPow γ).coeff α₂ = 0 := by
        by_contra hnz
        have hmem := MvPolynomial.mem_support_iff.mpr hnz
        apply hγS
        intro i
        have h1 := uPow_support_ge γ α₂ hmem i
        have h2 := congrFun (congrArg DFunLike.coe hxy) i
        rw [Finsupp.add_apply] at h2
        omega
      rw [hzero, mul_zero]
  have hsub_inj : ∀ T₁ T₂ : Finset (Fin n), indFinsupp T₁ = indFinsupp T₂ → T₁ = T₂ := by
    intro T₁ T₂ hEq
    ext i
    have hi := congrFun (congrArg DFunLike.coe hEq) i
    rw [indFinsupp_apply, indFinsupp_apply] at hi
    by_cases h1 : i ∈ T₁ <;> by_cases h2 : i ∈ T₂ <;> simp [h1, h2] at hi ⊢
  calc ∑ γ ∈ g.support, (evalTaylor b (g γ * uPow γ)).coeff (indFinsupp S)
      = ∑ γ ∈ g.support.filter (fun γ => ∀ i, γ i ≤ indFinsupp S i),
          discreteDiff (S \ (Finset.univ.filter fun i => γ i = 1)) (g γ) b := by
          rw [← Finset.sum_filter_add_sum_filter_not g.support (fun γ => ∀ i, γ i ≤ indFinsupp S i)]
          have h1 : ∑ γ ∈ g.support.filter (fun γ => ∀ i, γ i ≤ indFinsupp S i),
              (evalTaylor b (g γ * uPow γ)).coeff (indFinsupp S) =
              ∑ γ ∈ g.support.filter (fun γ => ∀ i, γ i ≤ indFinsupp S i),
                discreteDiff (S \ (Finset.univ.filter fun i => γ i = 1)) (g γ) b := by
            refine Finset.sum_congr rfl fun γ hγ => by
              rw [hgamma γ]
              have hle := (Finset.mem_filter.mp hγ).2
              simp [hle]
          have h2 : ∑ γ ∈ g.support.filter (fun γ => ¬ ∀ i, γ i ≤ indFinsupp S i),
              (evalTaylor b (g γ * uPow γ)).coeff (indFinsupp S) = 0 := by
            refine Finset.sum_eq_zero fun γ hγ => by
              rw [hgamma γ]
              have hnle := (Finset.mem_filter.mp hγ).2
              simp [hnle]
          rw [h1, h2, add_zero]
    _ = ∑ T ∈ S.powerset.filter (fun T => indFinsupp T ∈ g.support),
          discreteDiff (S \ T) (g (indFinsupp T)) b := by
          symm
          refine Finset.sum_bij (fun T _ => indFinsupp T) ?_ ?_ ?_ ?_
          · intro T hT
            simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
            refine ⟨hT.2, fun i => ?_⟩
            rw [indFinsupp_apply, indFinsupp_apply]
            by_cases hi : i ∈ T
            · simp [hi, hT.1 hi]
            · simp [hi]
          · intro T₁ _ T₂ _ hEq; exact hsub_inj T₁ T₂ hEq
          · intro γ hγ
            simp only [Finset.mem_filter] at hγ
            let T : Finset (Fin n) := Finset.univ.filter fun i => γ i = 1
            have hγ_eq : indFinsupp T = γ := by
              ext i
              rw [indFinsupp_apply]
              have hi := hγ.2 i
              rw [indFinsupp_apply] at hi
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs at hi ⊢ <;> omega
            refine ⟨T, ?_, hγ_eq⟩
            simp only [Finset.mem_filter, Finset.mem_powerset, hγ_eq]
            refine ⟨fun i hi => ?_, hγ.1⟩
            have h1 : γ i = 1 := (Finset.mem_filter.mp hi).2
            have hle := hγ.2 i
            rw [indFinsupp_apply] at hle
            by_contra hni; simp [hni] at hle; omega
          · intro T _
            congr 2
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, indFinsupp_apply]
            by_cases hT : i ∈ T <;> simp [hT]
    _ = ∑ T ∈ S.powerset, discreteDiff (S \ T) (g (indFinsupp T)) b := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun T _ hT => ?_
          have h0 : g (indFinsupp T) = 0 := by
            have hn : indFinsupp T ∉ g.support := fun hs => hT (Finset.mem_filter.mpr ⟨‹_›, hs⟩)
            exact Finsupp.notMem_support_iff.mp hn
          simp [h0, discreteDiff]

/-- **`[ADVANCE 3B]` Theorem 5(1) (1mm Tangent Recovery Identity):**
`H_i(b) = (D^{(e_i)} C)(b) + (Δ_i f)(b)`. -/
theorem hasse_1mm_tangent_recovery {n : ℕ}
    (g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) (ZMod 2))
    (hg : ∀ γ, IsMultilinear (g γ)) (i : Fin n) (b : Fin n → ZMod 2) :
    let C := g.sum (fun γ p => p * uPow γ)
    MvPolynomial.eval b (g (Finsupp.single i 1)) =
      MvPolynomial.eval b (hasseDeriv (Finsupp.single i 1) C) + discreteDiff {i} (g 0) b := by
  intro C
  have h := hasseDeriv_squarefree_ibool g hg {i} b
  have hind : indFinsupp {i} = Finsupp.single i 1 := by simp [indFinsupp]
  have hpow : ({i} : Finset (Fin n)).powerset = {∅, {i}} := by
    ext T; simp [Finset.subset_singleton_iff]
  rw [hind, hpow, Finset.sum_pair (Finset.empty_ne_singleton i)] at h
  simp only [Finset.sdiff_empty, Finset.sdiff_self, indFinsupp, Finset.sum_empty,
    Finset.sum_singleton, discreteDiff_empty] at h
  change MvPolynomial.eval b (hasseDeriv (Finsupp.single i 1) C) =
    discreteDiff {i} (g 0) b + MvPolynomial.eval b (g (Finsupp.single i 1)) at h
  rw [h]
  calc MvPolynomial.eval b (g (Finsupp.single i 1))
      = (discreteDiff {i} (g 0) b + discreteDiff {i} (g 0) b) +
          MvPolynomial.eval b (g (Finsupp.single i 1)) := by rw [char2_add_self, zero_add]
    _ = (discreteDiff {i} (g 0) b + MvPolynomial.eval b (g (Finsupp.single i 1))) +
          discreteDiff {i} (g 0) b := by ring

/-- **`[ADVANCE 3B]` Theorem 5(2) (2mm Mixed-Curvature Curl Identity):**
For `i ≠ j`:
`q_{ij}(b) = (D^{(e_i + e_j)} C)(b) + (Δ_{i,j} f)(b) + (Δ_j H_i)(b) + (Δ_i H_j)(b)`! -/
theorem hasse_2mm_mixed_curvature_curl {n : ℕ}
    (g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) (ZMod 2))
    (hg : ∀ γ, IsMultilinear (g γ)) {i j : Fin n} (hij : i ≠ j) (b : Fin n → ZMod 2) :
    let C := g.sum (fun γ p => p * uPow γ)
    MvPolynomial.eval b (g (Finsupp.single i 1 + Finsupp.single j 1)) =
      MvPolynomial.eval b (hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) C) +
        discreteDiff {i, j} (g 0) b +
        discreteDiff {j} (g (Finsupp.single i 1)) b +
        discreteDiff {i} (g (Finsupp.single j 1)) b := by
  intro C
  have h := hasseDeriv_squarefree_ibool g hg {i, j} b
  have hind : indFinsupp {i, j} = Finsupp.single i 1 + Finsupp.single j 1 := by
    rw [indFinsupp, Finset.sum_pair hij]
  have hpow : ({i, j} : Finset (Fin n)).powerset = {∅, {i}, {j}, {i, j}} := by
    ext T
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hT
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
      · right; right; right
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx => Finset.mem_insert.mp (hT hx) |>.imp id Finset.mem_singleton.mp,
               fun hx => hx.elim (· ▸ hi) (· ▸ hj)⟩
      · right; left
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx => ?_, fun hx => hx ▸ hi⟩
        rcases Finset.mem_insert.mp (hT hx) with rfl | hx'
        · rfl
        · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hj
      · right; right; left
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx => ?_, fun hx => hx ▸ hj⟩
        rcases Finset.mem_insert.mp (hT hx) with rfl | hx'
        · exact absurd hx hi
        · exact Finset.mem_singleton.mp hx'
      · left
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases Finset.mem_insert.mp (hT hx) with rfl | hx'
        · exact hi hx
        · exact hj (Finset.mem_singleton.mp hx' ▸ hx)
    · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all
  have hne1 : (∅ : Finset (Fin n)) ∉ ({({i} : Finset (Fin n)), {j}, {i, j}} : Finset (Finset (Fin n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨Finset.empty_ne_singleton i, Finset.empty_ne_singleton j, ?_⟩
    intro h
    exact Finset.notMem_empty i (h ▸ Finset.mem_insert_self i {j})
  have hne2 : ({i} : Finset (Fin n)) ∉ ({({j} : Finset (Fin n)), {i, j}} : Finset (Finset (Fin n))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun hEq => hij (Finset.singleton_injective hEq), fun hEq => ?_⟩
    have hj_in : j ∈ ({i} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    exact hij (Finset.mem_singleton.mp hj_in).symm
  have hne3 : ({j} : Finset (Fin n)) ≠ ({i, j} : Finset (Fin n)) := by
    intro hEq
    have hi_in : i ∈ ({j} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self i {j}
    exact hij (Finset.mem_singleton.mp hi_in)
  rw [hind, hpow, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_pair hne3] at h
  have hs1 : ({i, j} : Finset (Fin n)) \ {i} = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun h => ⟨Or.inr h, h ▸ hij.symm⟩⟩
  have hs2 : ({i, j} : Finset (Fin n)) \ {j} = {i} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hij⟩⟩
  have hind0 : indFinsupp (∅ : Finset (Fin n)) = 0 := by simp [indFinsupp]
  have hindi : indFinsupp ({i} : Finset (Fin n)) = Finsupp.single i 1 := by simp [indFinsupp]
  have hindj : indFinsupp ({j} : Finset (Fin n)) = Finsupp.single j 1 := by simp [indFinsupp]
  rw [Finset.sdiff_empty, hs1, hs2, Finset.sdiff_self, hind0, hindi, hindj, hind,
    discreteDiff_empty] at h
  change MvPolynomial.eval b (hasseDeriv (Finsupp.single i 1 + Finsupp.single j 1) C) =
    discreteDiff {i, j} (g 0) b +
      (discreteDiff {j} (g (Finsupp.single i 1)) b +
        (discreteDiff {i} (g (Finsupp.single j 1)) b +
          MvPolynomial.eval b (g (Finsupp.single i 1 + Finsupp.single j 1)))) at h
  rw [h]
  set a := discreteDiff {i, j} (g 0) b
  set c := discreteDiff {j} (g (Finsupp.single i 1)) b
  set d := discreteDiff {i} (g (Finsupp.single j 1)) b
  set q := MvPolynomial.eval b (g (Finsupp.single i 1 + Finsupp.single j 1))
  calc q = (a + a) + (c + c) + (d + d) + q := by
            rw [char2_add_self a, char2_add_self c, char2_add_self d]; ring
    _ = a + (c + (d + q)) + a + c + d := by ring

/-- **`[ADVANCE 3B]` Theorem 5(3) (2mm Diagonal Recovery Identity):**
`r_i(b) = (D^{(2 e_i)} C)(b) + H_i(b) + (Δ_i H_i)(b)`! -/
theorem hasse_2mm_diagonal_recovery {n : ℕ}
    (g : (Fin n →₀ ℕ) →₀ MvPolynomial (Fin n) (ZMod 2))
    (hg : ∀ γ, IsMultilinear (g γ)) (i : Fin n) (b : Fin n → ZMod 2) :
    let C := g.sum (fun γ p => p * uPow γ)
    MvPolynomial.eval b (g (Finsupp.single i 2)) =
      MvPolynomial.eval b (hasseDeriv (Finsupp.single i 2) C) +
        MvPolynomial.eval b (g (Finsupp.single i 1)) +
        discreteDiff {i} (g (Finsupp.single i 1)) b := by
  intro C
  have hC : MvPolynomial.eval b (hasseDeriv (Finsupp.single i 2) C) =
      MvPolynomial.eval b (g (Finsupp.single i 1)) +
        discreteDiff {i} (g (Finsupp.single i 1)) b +
        MvPolynomial.eval b (g (Finsupp.single i 2)) := by
    rw [← coeff_evalTaylor]
    dsimp only [C, Finsupp.sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hgamma : ∀ γ : Fin n →₀ ℕ,
        (evalTaylor b (g γ * uPow γ)).coeff (Finsupp.single i 2) =
        if γ = Finsupp.single i 1 then
          MvPolynomial.eval b (g (Finsupp.single i 1)) + discreteDiff {i} (g (Finsupp.single i 1)) b
        else if γ = Finsupp.single i 2 then
          MvPolynomial.eval b (g (Finsupp.single i 2))
        else 0 := by
      intro γ
      rw [map_mul, evalTaylor_uPow]
      by_cases h1 : γ = Finsupp.single i 1
      · subst h1
        simp only [↓reduceIte]
        have hu1 : uPow (Finsupp.single i 1) = MvPolynomial.X i ^ 2 + MvPolynomial.X i := by
          unfold uPow uVar
          have hterm : ∀ j : Fin n,
              (MvPolynomial.X (R := ZMod 2) j ^ 2 + MvPolynomial.X j) ^ ((Finsupp.single i 1 : Fin n →₀ ℕ) j) =
              if j = i then MvPolynomial.X i ^ 2 + MvPolynomial.X i else 1 := by
            intro j
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji, Finsupp.single_eq_of_ne hji]
          rw [Finset.prod_congr rfl fun j _ => hterm j]
          simp
        rw [hu1, mul_add, mvCoeff_add]
        have hc2 : (evalTaylor b (g (Finsupp.single i 1)) * MvPolynomial.X i ^ 2).coeff
            (Finsupp.single i 2) = MvPolynomial.eval b (g (Finsupp.single i 1)) := by
          rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
          simp only [le_refl, ↓reduceIte, tsub_self, one_mul]
          rw [coeff_evalTaylor, hasseDeriv_zero]
        have hc1 : (evalTaylor b (g (Finsupp.single i 1)) * MvPolynomial.X i).coeff
            (Finsupp.single i 2) = discreteDiff {i} (g (Finsupp.single i 1)) b := by
          rw [MvPolynomial.X, mul_comm, MvPolynomial.coeff_monomial_mul']
          have hle : Finsupp.single i 1 ≤ (Finsupp.single i 2 : Fin n →₀ ℕ) := by
            intro j; rw [Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> omega
          have hsub : (Finsupp.single i 2 : Fin n →₀ ℕ) - Finsupp.single i 1 = Finsupp.single i 1 := by
            ext j; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
          simp only [hle, ↓reduceIte, hsub, one_mul]
          rw [coeff_evalTaylor_multilinear b (hg _)]
          have hml1 : ∀ j : Fin n, (Finsupp.single i 1 : Fin n →₀ ℕ) j ≤ 1 := fun j => by
            rw [Finsupp.single_apply]; split_ifs <;> omega
          split_ifs
          have hfeq : (Finset.univ.filter fun j : Fin n => (Finsupp.single i 1 : Fin n →₀ ℕ) j = 1) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.single_apply,
              Finset.mem_singleton]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji, Ne.symm hji]
          rw [hfeq]
        rw [hc2, hc1]
      · by_cases h2 : γ = Finsupp.single i 2
        · subst h2
          simp only [h1, ↓reduceIte]
          have hu2 : uPow (Finsupp.single i 2) = MvPolynomial.X i ^ 4 + MvPolynomial.X i ^ 2 := by
            unfold uPow uVar
            have hterm : ∀ j : Fin n,
                (MvPolynomial.X (R := ZMod 2) j ^ 2 + MvPolynomial.X j) ^ ((Finsupp.single i 2 : Fin n →₀ ℕ) j) =
                if j = i then MvPolynomial.X i ^ 4 + MvPolynomial.X i ^ 2 else 1 := by
              intro j
              by_cases hji : j = i
              · subst hji
                simp only [Finsupp.single_eq_same, ↓reduceIte]
                have hsq := char2_add_pow_two_pow 1 (MvPolynomial.X (R := ZMod 2) j ^ 2) (MvPolynomial.X j)
                rw [pow_one] at hsq
                rw [hsq]; ring
              · simp [hji, Finsupp.single_eq_of_ne hji]
            rw [Finset.prod_congr rfl fun j _ => hterm j]
            simp
          rw [hu2, mul_add, mvCoeff_add]
          have hc4 : (evalTaylor b (g (Finsupp.single i 2)) * MvPolynomial.X i ^ 4).coeff
              (Finsupp.single i 2) = 0 := by
            rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
            have hnl : ¬ (Finsupp.single i 4 ≤ (Finsupp.single i 2 : Fin n →₀ ℕ)) := by
              intro h; have := h i; simp at this
            simp [hnl]
          have hc2 : (evalTaylor b (g (Finsupp.single i 2)) * MvPolynomial.X i ^ 2).coeff
              (Finsupp.single i 2) = MvPolynomial.eval b (g (Finsupp.single i 2)) := by
            rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
            simp only [le_refl, ↓reduceIte, tsub_self, one_mul]
            rw [coeff_evalTaylor, hasseDeriv_zero]
          rw [hc4, hc2, zero_add]
        · simp only [h1, h2, ↓reduceIte]
          by_cases h0 : γ = 0
          · subst h0
            have hu0 : uPow (0 : Fin n →₀ ℕ) = 1 := by simp [uPow]
            rw [hu0, mul_one, coeff_evalTaylor_multilinear b (hg 0)]
            have hnot : ¬ (∀ j : Fin n, (Finsupp.single i 2 : Fin n →₀ ℕ) j ≤ 1) := by
              intro hall; have := hall i; simp at this
            simp [hnot]
          · have hnotle : ¬ (∀ j : Fin n, γ j ≤ (Finsupp.single i 2 : Fin n →₀ ℕ) j) := by
              intro hle
              have hj0 : ∀ j ≠ i, γ j = 0 := by
                intro j hj
                have := hle j
                simp [Finsupp.single_eq_of_ne hj] at this
                exact this
              have hi2 : γ i ≤ 2 := by simpa using hle i
              interval_cases hgi : γ i
              · apply h0; ext j
                by_cases hji : j = i
                · subst hji; simp [hgi]
                · simp [hj0 j hji]
              · apply h1; ext j
                by_cases hji : j = i
                · subst hji; simp [hgi]
                · simp [hj0 j hji, Finsupp.single_eq_of_ne hji]
              · apply h2; ext j
                by_cases hji : j = i
                · subst hji; simp [hgi]
                · simp [hj0 j hji, Finsupp.single_eq_of_ne hji]
            rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ⟨α₁, α₂⟩ hxy => ?_
            rw [Finset.mem_antidiagonal] at hxy
            dsimp only at hxy
            have hzero : (uPow γ).coeff α₂ = 0 := by
              by_contra hnz
              have hmem := MvPolynomial.mem_support_iff.mpr hnz
              apply hnotle
              intro j
              have hg1 := uPow_support_ge γ α₂ hmem j
              have hg2 := congrFun (congrArg DFunLike.coe hxy) j
              rw [Finsupp.add_apply] at hg2
              omega
            rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl fun γ _ => hgamma γ]
    have hne12 : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ Finsupp.single i 2 := by
      intro h; have := congrFun (congrArg DFunLike.coe h) i; simp at this
    have hsplit : ∀ γ ∈ g.support,
        (if γ = Finsupp.single i 1 then
            MvPolynomial.eval b (g (Finsupp.single i 1)) + discreteDiff {i} (g (Finsupp.single i 1)) b
          else if γ = Finsupp.single i 2 then
            MvPolynomial.eval b (g (Finsupp.single i 2))
          else 0) =
        (if γ = Finsupp.single i 1 then
            MvPolynomial.eval b (g (Finsupp.single i 1)) + discreteDiff {i} (g (Finsupp.single i 1)) b
          else 0) +
        (if γ = Finsupp.single i 2 then
            MvPolynomial.eval b (g (Finsupp.single i 2))
          else 0) := by
      intro γ _
      by_cases h1 : γ = Finsupp.single i 1
      · subst h1; simp [hne12]
      · simp [h1]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ γ ∈ g.support,
        (if γ = Finsupp.single i 1 then
          MvPolynomial.eval b (g (Finsupp.single i 1)) + discreteDiff {i} (g (Finsupp.single i 1)) b
        else 0) =
        MvPolynomial.eval b (g (Finsupp.single i 1)) + discreteDiff {i} (g (Finsupp.single i 1)) b := by
      by_cases hmem : Finsupp.single i 1 ∈ g.support
      · simp [hmem]
      · simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
        have h0 : g (Finsupp.single i 1) = 0 := Finsupp.notMem_support_iff.mp hmem
        simp [h0, discreteDiff]
    have hsum2 : ∑ γ ∈ g.support,
        (if γ = Finsupp.single i 2 then MvPolynomial.eval b (g (Finsupp.single i 2)) else 0) =
        MvPolynomial.eval b (g (Finsupp.single i 2)) := by
      by_cases hmem : Finsupp.single i 2 ∈ g.support
      · simp [hmem]
      · simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
        have h0 : g (Finsupp.single i 2) = 0 := Finsupp.notMem_support_iff.mp hmem
        simp [h0]
    rw [hsum1, hsum2]
  rw [hC]
  set h1 := MvPolynomial.eval b (g (Finsupp.single i 1))
  set h2 := discreteDiff {i} (g (Finsupp.single i 1)) b
  set r := MvPolynomial.eval b (g (Finsupp.single i 2))
  calc r = (h1 + h1) + (h2 + h2) + r := by rw [char2_add_self, char2_add_self]; ring
    _ = h1 + h2 + r + h1 + h2 := by ring

/-- **`[ADVANCE 3C]` Theorem 6(2) (Exact Multilinear Square Expansion in `u_i = X_i² + X_i`):**
For every multilinear `f ∈ 𝔽₂[X₁, …, Xₙ]`,
`f² = ∑_{S : Finset (Fin n)} (D^{(e_S)} f) * u^{e_S}`! -/
theorem multilinear_sq_expansion {n : ℕ} {f : MvPolynomial (Fin n) (ZMod 2)}
    (hf : IsMultilinear f) :
    f ^ 2 = ∑ S : Finset (Fin n), hasseDeriv (indFinsupp S) f * uPow (indFinsupp S) := by
  have hmon : ∀ A : Finset (Fin n),
      (xSubset A) ^ 2 =
        ∑ S : Finset (Fin n), hasseDeriv (indFinsupp S) (xSubset A) * uPow (indFinsupp S) := by
    intro A
    have hsq : (xSubset A) ^ 2 = ∑ S ∈ A.powerset, xSubset (A \ S) * uPow (indFinsupp S) := by
      unfold xSubset
      rw [← Finset.prod_pow]
      have hx2 : ∀ i ∈ A, (MvPolynomial.X (R := ZMod 2) i) ^ 2 = uVar i + MvPolynomial.X i := by
        intro i _
        unfold uVar
        calc (MvPolynomial.X (R := ZMod 2) i) ^ 2
            = MvPolynomial.X i ^ 2 + (MvPolynomial.X i + MvPolynomial.X i) := by
                rw [char2_add_self, add_zero]
          _ = (MvPolynomial.X i ^ 2 + MvPolynomial.X i) + MvPolynomial.X i := by ring
      rw [Finset.prod_congr rfl hx2, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [mul_comm]
      congr 1
      unfold uPow
      have hterm : ∀ i : Fin n, uVar i ^ (indFinsupp S i) = if i ∈ S then uVar i else 1 := by
        intro i; rw [indFinsupp_apply]; split_ifs <;> simp
      rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext i; simp
    have hhd : ∀ S : Finset (Fin n),
        hasseDeriv (indFinsupp S) (xSubset A) = if S ⊆ A then xSubset (A \ S) else 0 := by
      intro S
      unfold hasseDeriv
      have ht : taylorMap n (xSubset A) =
          ∑ T ∈ A.powerset, MvPolynomial.C (xSubset (A \ T)) *
            MvPolynomial.monomial (indFinsupp T) (1 : MvPolynomial (Fin n) (ZMod 2)) := by
        have hprodX : ∀ U : Finset (Fin n),
            (∏ i ∈ U, (MvPolynomial.X i : MvPolynomial (Fin n) (MvPolynomial (Fin n) (ZMod 2)))) =
            MvPolynomial.monomial (indFinsupp U) (1 : MvPolynomial (Fin n) (ZMod 2)) := by
          intro U
          induction U using Finset.induction_on with
          | empty => simp [indFinsupp]
          | insert a t hat ih =>
            rw [Finset.prod_insert hat, ih]
            have hind : indFinsupp (insert a t) = Finsupp.single a 1 + indFinsupp t := by
              unfold indFinsupp; exact Finset.sum_insert hat
            rw [hind, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        unfold xSubset taylorMap
        rw [map_prod]
        simp only [MvPolynomial.eval₂Hom_X']
        have hcomm : (∏ i ∈ A, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X i :
            MvPolynomial (Fin n) (MvPolynomial (Fin n) (ZMod 2)))) =
            ∏ i ∈ A, (MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X i)) :=
          Finset.prod_congr rfl fun i _ => add_comm _ _
        rw [hcomm, Finset.prod_add]
        refine Finset.sum_congr rfl fun T _ => ?_
        have hprodC : (∏ i ∈ A \ T, (MvPolynomial.C (MvPolynomial.X i) :
            MvPolynomial (Fin n) (MvPolynomial (Fin n) (ZMod 2)))) =
            MvPolynomial.C (∏ i ∈ A \ T, MvPolynomial.X i) := (map_prod MvPolynomial.C _ _).symm
        rw [mul_comm, hprodC, hprodX T]
      rw [ht, MvPolynomial.coeff_sum]
      have hterm : ∀ T ∈ A.powerset,
          (MvPolynomial.C (xSubset (A \ T)) *
            MvPolynomial.monomial (indFinsupp T) (1 : MvPolynomial (Fin n) (ZMod 2))).coeff (indFinsupp S) =
          if T = S then xSubset (A \ S) else 0 := by
        intro T _
        rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        by_cases h : T = S
        · subst h; simp
        · have hne : indFinsupp T ≠ indFinsupp S := by
            intro hEq; apply h; ext i
            have hi := congrFun (congrArg DFunLike.coe hEq) i
            rw [indFinsupp_apply, indFinsupp_apply] at hi
            by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ S <;> simp [h1, h2] at hi ⊢
          simp [h, hne]
      rw [Finset.sum_congr rfl hterm]
      by_cases hSA : S ⊆ A <;> simp [hSA]
    rw [hsq]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ A.powerset)]
    · refine Finset.sum_congr rfl fun S hS => by
        have hSA : S ⊆ A := Finset.mem_powerset.mp hS
        simp [hhd S, hSA]
    · intro S _ hS
      have hNSA : ¬ S ⊆ A := by simpa using hS
      simp [hhd S, hNSA]
  conv_lhs => rw [isMultilinear_iff_sum_xSubset f hf]
  have hpow2 : (∑ A : Finset (Fin n),
      MvPolynomial.C (f.coeff (indFinsupp A)) * xSubset A) ^ 2 =
      ∑ A : Finset (Fin n),
        MvPolynomial.C (f.coeff (indFinsupp A)) * (xSubset A) ^ 2 := by
    have h := char2_sum_pow_two_pow 1 (Finset.univ : Finset (Finset (Fin n)))
      (fun A => MvPolynomial.C (f.coeff (indFinsupp A)) * xSubset A)
    simp only [pow_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mul_pow, ← map_pow]
    rcases zmod2_eq_zero_or_one (f.coeff (indFinsupp A)) with h0 | h1'
    · simp [h0]
    · simp [h1']
  rw [hpow2]
  have h1 : ∀ A : Finset (Fin n),
      MvPolynomial.C (f.coeff (indFinsupp A)) * (xSubset A) ^ 2 =
      ∑ S : Finset (Fin n),
        (MvPolynomial.C (f.coeff (indFinsupp A)) * hasseDeriv (indFinsupp S) (xSubset A)) *
          uPow (indFinsupp S) := by
    intro A
    rw [hmon A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [Finset.sum_congr rfl fun A _ => h1 A, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [isMultilinear_iff_sum_xSubset f hf]
  unfold hasseDeriv
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_mul, taylorMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.coeff_C_mul]

end Section3IBoolAdicHasseAndFrobenius

/-! ## Section 4 `[ADVANCE 4]` — Pure Mod-2 Integer-Lift Cut-Rank Rigidity (OpenAI Act II "Weight Doesn't Die") -/

section Section4Mod2IntegerLiftRigidity

/-- Over any field `K`, any matrix `M : Matrix (Fin m) (Fin n) K` of rank `r` contains `r`
linearly independent columns `colIdx : Fin r → Fin n`. -/
private lemma exists_linIndep_cols {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) :
    ∃ colIdx : Fin M.rank → Fin n, LinearIndependent K (fun j : Fin M.rank => fun i : Fin m => M i (colIdx j)) := by
  obtain ⟨S, hSsub, hSspan, hSlin⟩ := exists_linearIndependent K (Set.range M.col)
  have hSfin : S.Finite := (Set.finite_range M.col).subset hSsub
  let : Fintype S := hSfin.fintype
  have hcard : Fintype.card S = M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hSspan]
    have h := finrank_span_eq_card (R := K) hSlin
    rw [Subtype.range_coe] at h
    exact h.symm
  let e : Fin M.rank ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  have hcol : ∀ k : Fin M.rank, ∃ j : Fin n, M.col j = (e k).1 := fun k => hSsub (e k).2
  choose colIdx hcolIdx using hcol
  refine ⟨colIdx, ?_⟩
  have hfun : (fun k : Fin M.rank => fun i : Fin m => M i (colIdx k)) = (Subtype.val ∘ e) := by
    ext k i
    have hk := congrFun (hcolIdx k) i
    simpa [Matrix.col] using hk
  rw [hfun]
  exact hSlin.comp e e.injective

/-- Over any field `K`, any matrix `M : Matrix (Fin m) (Fin n) K` admits an `M.rank × M.rank`
submatrix with nonzero determinant. -/
theorem exists_full_rank_square_submatrix {K : Type*} [Field K] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) K) :
    ∃ (rowIdx : Fin M.rank → Fin m) (colIdx : Fin M.rank → Fin n),
      (M.submatrix rowIdx colIdx).det ≠ 0 := by
  obtain ⟨colIdx, hcolLin⟩ := exists_linIndep_cols M
  let M₁ : Matrix (Fin m) (Fin M.rank) K := M.submatrix id colIdx
  have hM₁_rank : M₁.rank = M.rank := by
    have hinj : Function.Injective M₁.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have hcomb : ∑ j : Fin M.rank, v j • (fun i : Fin m => M i (colIdx j)) = 0 := by
        ext i
        have hi := congrFun hv i
        simpa [M₁, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
      have h0 := Fintype.linearIndependent_iff.mp hcolLin v hcomb
      ext j; exact h0 j
    change Module.finrank K (LinearMap.range M₁.mulVecLin) = M.rank
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
    simp
  have hM₁T_rank : M₁ᵀ.rank = M.rank := by
    rw [Matrix.rank_transpose, hM₁_rank]
  obtain ⟨rowIdx', hrowLin'⟩ := exists_linIndep_cols M₁ᵀ
  let rowIdx : Fin M.rank → Fin m := fun k => rowIdx' (Fin.cast hM₁T_rank.symm k)
  let B : Matrix (Fin M.rank) (Fin M.rank) K := M.submatrix rowIdx colIdx
  have hBT_lin : LinearIndependent K (fun k : Fin M.rank => fun j : Fin M.rank => Bᵀ j k) := by
    have hfun : (fun k : Fin M.rank => fun j : Fin M.rank => Bᵀ j k) =
        (fun k : Fin M₁ᵀ.rank => fun j : Fin M.rank => M₁ᵀ j (rowIdx' k)) ∘ (Fin.cast hM₁T_rank.symm) := by
      ext k j; rfl
    rw [hfun]
    exact hrowLin'.comp _ (Fin.cast_injective _)
  -- Injective `Bᵀ.mulVecLin` on a finite-dimensional square space implies `det Bᵀ ≠ 0`, hence `det B ≠ 0`.
  have hBT_inj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hcomb : ∑ k : Fin M.rank, v k • (fun j : Fin M.rank => Bᵀ j k) = 0 := by
      ext j
      have hj : ∑ k : Fin M.rank, Bᵀ j k * v k = 0 := congrFun hv j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [mul_comm] using hj
    have h0 := Fintype.linearIndependent_iff.mp hBT_lin v hcomb
    ext k; exact h0 k
  have hBdet : B.det ≠ 0 := by
    intro h0
    have hBT0 : Bᵀ.det = 0 := by rw [Matrix.det_transpose, h0]
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hBT0
    have hlin0 : Bᵀ.mulVecLin v = Bᵀ.mulVecLin 0 := by
      rw [Matrix.mulVecLin_apply, hv_zero, map_zero]
    exact hv_ne (hBT_inj hlin0)
  exact ⟨rowIdx, colIdx, hBdet⟩

/-- **`[ADVANCE 4]` Unconditional Pure Mod-2 Integer-Lift Cut-Rank Rigidity (OpenAI Act II
"Weight Doesn't Die" Theorem):**
For ANY integer matrix `Z : Matrix (Fin m) (Fin n) ℤ` and ANY binary matrix
`Y : Matrix (Fin m) (Fin n) (ZMod 2)` satisfying `∀ i j, (Z i j : ZMod 2) = Y i j`
(equivalently `Z = Y_lift + 2 • G` for ANY arbitrarily huge integer "even 4D ghost" `G`!):
`Y.rank ≤ (Z.map (Int.cast : ℤ → ℚ)).rank`! -/
theorem mod2_integer_lift_rank_rigidity {m n : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℤ) (Y : Matrix (Fin m) (Fin n) (ZMod 2))
    (hmod : ∀ i j, (Z i j : ZMod 2) = Y i j) :
    Y.rank ≤ (Z.map (Int.cast : ℤ → ℚ)).rank := by
  obtain ⟨rowIdx, colIdx, hdetY⟩ := exists_full_rank_square_submatrix Y
  let BZ : Matrix (Fin Y.rank) (Fin Y.rank) ℤ := Z.submatrix rowIdx colIdx
  have hBZ_mod : BZ.map (Int.castRingHom (ZMod 2)) = Y.submatrix rowIdx colIdx := by
    ext i j
    simp [BZ, hmod]
  have hdetZ_ne : BZ.det ≠ 0 := by
    intro h0
    have hmod_det : (BZ.map (Int.castRingHom (ZMod 2))).det = 0 := by
      have hmapdet := RingHom.map_det (Int.castRingHom (ZMod 2)) BZ
      simpa [h0] using hmapdet.symm
    rw [hBZ_mod] at hmod_det
    exact hdetY hmod_det
  have hdetQ_ne : ((Z.map (Int.cast : ℤ → ℚ)).submatrix rowIdx colIdx).det ≠ 0 := by
    have hmap : (Z.map (Int.cast : ℤ → ℚ)).submatrix rowIdx colIdx =
        BZ.map (Int.castRingHom ℚ) := by
      ext i j; simp [BZ]
    rw [hmap]
    have hmapdet := RingHom.map_det (Int.castRingHom ℚ) BZ
    change (RingHom.mapMatrix (Int.castRingHom ℚ) BZ).det ≠ 0
    rw [← hmapdet]
    exact Int.cast_ne_zero.mpr hdetZ_ne
  have hsub_rank : ((Z.map (Int.cast : ℤ → ℚ)).submatrix rowIdx colIdx).rank = Y.rank := by
    have := Matrix.rank_of_det_ne_zero hdetQ_ne
    simpa using this
  rw [← hsub_rank]
  exact Matrix.rank_submatrix_le (Z.map (Int.cast : ℤ → ℚ)) rowIdx colIdx

/-- **`[ADVANCE 4]` Corollary ("Even 4D Ghosts Cannot Lower Cut Rank"):**
Adding ANY integer multiple `2 • G` of ANY integer matrix `G` to ANY integer matrix `Y` can
never push its rational rank below the `𝔽₂`-rank of `Y mod 2`! -/
theorem even_4d_ghost_rank_rigidity {m n : ℕ}
    (Y G : Matrix (Fin m) (Fin n) ℤ) :
    (Y.map (Int.cast : ℤ → ZMod 2)).rank ≤ ((Y + (2 : ℤ) • G).map (Int.cast : ℤ → ℚ)).rank := by
  apply mod2_integer_lift_rank_rigidity (Y + (2 : ℤ) • G) (Y.map (Int.cast : ℤ → ZMod 2))
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Matrix.map_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero]

end Section4Mod2IntegerLiftRigidity

/-! ## Section 5 `[WALL 1]` — Astra's Acyclic `IP_h` Raw-Rank Wall (Exponential `ℚ`-vs-`𝔽₂` Gap in Linear Size!) -/

section Section5AcyclicIPRawRankWall

/-- The `2^h × 2^h` inner-product truth-table matrix over `𝔽₂`: `M_{x,y} = ⟨x, y⟩ mod 2`. -/
def ipMatrixF2 (h : ℕ) : Matrix (Fin h → ZMod 2) (Fin h → ZMod 2) (ZMod 2) :=
  fun x y => ∑ i : Fin h, x i * y i

/-- The `2^h × 2^h` `0/1` inner-product truth-table matrix over `ℚ`. -/
def ipMatrixQ (h : ℕ) : Matrix (Fin h → ZMod 2) (Fin h → ZMod 2) ℚ :=
  fun x y => if (∑ i : Fin h, x i * y i) = 1 then 1 else 0

/-- The `2^h × 2^h` `±1` Walsh–Hadamard matrix over `ℚ`: `W_{x,y} = (-1)^{⟨x, y⟩}`. -/
def walshMatrixQ (h : ℕ) : Matrix (Fin h → ZMod 2) (Fin h → ZMod 2) ℚ :=
  fun x y => if (∑ i : Fin h, x i * y i) = 1 then -1 else 1

/-- Subadditivity of matrix rank over any field `K`: `(A + B).rank ≤ A.rank + B.rank`. -/
private lemma matrix_rank_add_le {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β K) :
    (A + B).rank ≤ A.rank + B.rank := by
  change Module.finrank K (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank K (LinearMap.range A.mulVecLin) + Module.finrank K (LinearMap.range B.mulVecLin)
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨v, rfl⟩
    have hadd : (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := by
      ext i; simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have h1 := Submodule.finrank_mono hsub
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  omega

/-- **`[WALL 1A]` Exact `𝔽₂`-Rank of `IP_h`:** `(ipMatrixF2 h).rank = h` for every `h : ℕ`. -/
theorem ipMatrixF2_rank (h : ℕ) : (ipMatrixF2 h).rank = h := by
  apply le_antisymm
  · -- Upper bound `≤ h`: `ipMatrixF2 h = X * Xᵀ` where `X : (Fin h → 𝔽₂) × Fin h → 𝔽₂` is evaluation.
    let X : Matrix (Fin h → ZMod 2) (Fin h) (ZMod 2) := fun x i => x i
    have hfac : ipMatrixF2 h = X * Xᵀ := by
      ext x y; rfl
    rw [hfac]
    have h1 := Matrix.rank_mul_le_left X Xᵀ
    have h2 := Matrix.rank_le_card_width X
    simpa using h1.trans h2
  · -- Lower bound `≥ h`: the `h × h` submatrix on standard basis vectors `Pi.single i 1` is `1`.
    let e : Fin h → (Fin h → ZMod 2) := fun i => Pi.single i 1
    have hsub : (ipMatrixF2 h).submatrix e e = (1 : Matrix (Fin h) (Fin h) (ZMod 2)) := by
      ext i j
      simp only [Matrix.submatrix_apply, ipMatrixF2, e, Matrix.one_apply]
      have hterm : ∀ k : Fin h,
          (Pi.single (M := fun _ => ZMod 2) i 1 k) * (Pi.single (M := fun _ => ZMod 2) j 1 k) =
          if k = i ∧ i = j then 1 else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          by_cases hij : k = j
          · subst hij; simp
          · simp [hij]
        · simp [hki]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hle := Matrix.rank_submatrix_le (ipMatrixF2 h) e e
    rw [hsub, Matrix.rank_one] at hle
    simpa using hle

/-- Exact Walsh–Hadamard orthogonality over `ℚ`: `W_h * W_hᵀ = 2^h • 1`. -/
theorem walshMatrixQ_mul_transpose (h : ℕ) :
    walshMatrixQ h * (walshMatrixQ h)ᵀ = (2 ^ h : ℚ) • (1 : Matrix (Fin h → ZMod 2) (Fin h → ZMod 2) ℚ) := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hprod : ∀ y : Fin h → ZMod 2,
      walshMatrixQ h x y * walshMatrixQ h z y = walshMatrixQ h (x + z) y := by
    intro y
    unfold walshMatrixQ
    have hsum : (∑ i : Fin h, (x + z) i * y i) =
        (∑ i : Fin h, x i * y i) + (∑ i : Fin h, z i * y i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, add_mul]
    rw [hsum]
    rcases zmod2_eq_zero_or_one (∑ i : Fin h, x i * y i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (∑ i : Fin h, z i * y i) with hz | hz
    · simp [hx, hz]
    · simp [hx, hz]
    · simp [hx, hz]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hx, hz, h11]
  rw [Finset.sum_congr rfl fun y _ => hprod y]
  by_cases hxz : x = z
  · subst hxz
    simp only [↓reduceIte, mul_one]
    have hxx : x + x = 0 := by ext i; exact char2_add_self (x i)
    rw [hxx]
    have h1 : ∀ y : Fin h → ZMod 2, walshMatrixQ h 0 y = 1 := fun y => by
      simp [walshMatrixQ]
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  · simp only [hxz, ↓reduceIte, mul_zero]
    -- Since `x ≠ z`, `∃ i₀, (x + z) i₀ = 1`; pair `y` with `y + e_{i₀}` to cancel the sum to `0`!
    have hex : ∃ i₀ : Fin h, (x + z) i₀ = 1 := by
      by_contra hall
      push Not at hall
      apply hxz
      ext i
      have hi0 : (x + z) i = 0 := (zmod2_eq_zero_or_one _).resolve_right (hall i)
      have hadd := congrArg (· + z i) hi0
      have hlhs : x i + z i + z i = x i := by
        calc x i + z i + z i = x i + (z i + z i) := by ring
          _ = x i + 0 := by rw [char2_add_self]
          _ = x i := add_zero _
      simpa [Pi.add_apply, hlhs] using hadd
    obtain ⟨i₀, hi₀⟩ := hex
    let flip : (Fin h → ZMod 2) → (Fin h → ZMod 2) := fun y => y + Pi.single i₀ 1
    have hinv : Function.Involutive flip := by
      intro y; ext i
      simp only [flip, Pi.add_apply]
      calc y i + Pi.single (M := fun _ => ZMod 2) i₀ 1 i + Pi.single (M := fun _ => ZMod 2) i₀ 1 i
          = y i + (Pi.single (M := fun _ => ZMod 2) i₀ 1 i + Pi.single (M := fun _ => ZMod 2) i₀ 1 i) := by ring
        _ = y i + 0 := by rw [char2_add_self]
        _ = y i := add_zero _
    have hneg : ∀ y : Fin h → ZMod 2, walshMatrixQ h (x + z) (flip y) = - walshMatrixQ h (x + z) y := by
      intro y
      unfold walshMatrixQ
      have hdot : (∑ i : Fin h, (x + z) i * flip y i) = (∑ i : Fin h, (x + z) i * y i) + 1 := by
        have h1 : ∀ i : Fin h, (x + z) i * flip y i =
            (x + z) i * y i + (if i = i₀ then 1 else 0) := by
          intro i
          simp only [flip, Pi.add_apply, mul_add]
          congr 1
          by_cases h : i = i₀
          · subst h
            rw [Pi.single_eq_same, mul_one]
            simp only [↓reduceIte]
            exact hi₀
          · simp [h]
        rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
        simp
      rw [hdot]
      rcases zmod2_eq_zero_or_one (∑ i : Fin h, (x + z) i * y i) with h0 | h1
      · rw [h0]; simp
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h1, h11]; simp
    have hS : ∑ y : Fin h → ZMod 2, walshMatrixQ h (x + z) y =
        ∑ y : Fin h → ZMod 2, walshMatrixQ h (x + z) (flip y) := by
      symm
      exact Fintype.sum_equiv hinv.toPerm _ _ (fun _ => rfl)
    have hSneg : ∑ y : Fin h → ZMod 2, walshMatrixQ h (x + z) (flip y) =
        - ∑ y : Fin h → ZMod 2, walshMatrixQ h (x + z) y := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => hneg y
    linarith

/-- **`[WALL 1B]` Exact `ℚ`-Rank of Walsh–Hadamard Matrix:** `(walshMatrixQ h).rank = 2^h`. -/
theorem walshMatrixQ_rank (h : ℕ) : (walshMatrixQ h).rank = 2 ^ h := by
  have hcard : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by
    rw [Fintype.card_pi]; simp [ZMod.card]
  have hle : (walshMatrixQ h).rank ≤ 2 ^ h := by
    simpa [hcard] using Matrix.rank_le_card_width (walshMatrixQ h)
  have hge : 2 ^ h ≤ (walshMatrixQ h).rank := by
    have hmul := walshMatrixQ_mul_transpose h
    have hrank_rhs : ((2 ^ h : ℚ) • (1 : Matrix (Fin h → ZMod 2) (Fin h → ZMod 2) ℚ)).rank = 2 ^ h := by
      have hne : (2 ^ h : ℚ) ∈ nonZeroDivisors ℚ := by
        rw [mem_nonZeroDivisors_iff_ne_zero]; positivity
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ hne, Matrix.rank_one, hcard]
    rw [← hrank_rhs, ← hmul]
    exact Matrix.rank_mul_le_left (walshMatrixQ h) (walshMatrixQ h)ᵀ
  exact le_antisymm hle hge

/-- **`[WALL 1C]` Exact `ℚ`-Rank of the `0/1` `IP_h` Truth-Table Matrix:**
`(ipMatrixQ h).rank = 2^h - 1` for EVERY `h : ℕ`!
(Combined with `ipMatrixF2_rank`, this certifies the exponential raw rank gap
`rank_ℚ - rank_{𝔽₂} = 2^h - 1 - h` for all `h ≥ 1`!) -/
theorem ipMatrixQ_rank (h : ℕ) : (ipMatrixQ h).rank = 2 ^ h - 1 := by
  have hcard : Fintype.card (Fin h → ZMod 2) = 2 ^ h := by
    rw [Fintype.card_pi]; simp [ZMod.card]
  apply le_antisymm
  · -- Upper bound `≤ 2^h - 1`: every vector in `range (ipMatrixQ h).mulVecLin` has `0`-th coordinate `= 0`!
    let Z0 : Submodule ℚ ((Fin h → ZMod 2) → ℚ) :=
      LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin h → ZMod 2 => ℚ) (0 : Fin h → ZMod 2))
    have hrange_le : LinearMap.range (ipMatrixQ h).mulVecLin ≤ Z0 := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.proj_apply]
      change ∑ y : Fin h → ZMod 2, ipMatrixQ h 0 y * v y = 0
      refine Finset.sum_eq_zero fun y _ => by simp [ipMatrixQ]
    have hZ0_dim : Module.finrank ℚ Z0 = 2 ^ h - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker
        (LinearMap.proj (R := ℚ) (φ := fun _ : Fin h → ZMod 2 => ℚ) (0 : Fin h → ZMod 2))
      have hsurj : Function.Surjective
          (LinearMap.proj (R := ℚ) (φ := fun _ : Fin h → ZMod 2 => ℚ) (0 : Fin h → ZMod 2)) :=
        fun q => ⟨fun _ => q, rfl⟩
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, hcard, Module.finrank_self, smul_eq_mul, mul_one] at hrn
      change 1 + Module.finrank ℚ Z0 = 2 ^ h at hrn
      omega
    change Module.finrank ℚ (LinearMap.range (ipMatrixQ h).mulVecLin) ≤ 2 ^ h - 1
    rw [← hZ0_dim]
    exact Submodule.finrank_mono hrange_le
  · -- Lower bound `≥ 2^h - 1`: `W_h = J + (-2) • M_h`, so `2^h = rank W_h ≤ rank J + rank M_h ≤ 1 + rank M_h`!
    let J : Matrix (Fin h → ZMod 2) (Fin h → ZMod 2) ℚ := Matrix.vecMulVec (fun _ => 1) (fun _ => 1)
    have hJ_rank : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have hrel : walshMatrixQ h = J + (-2 : ℚ) • ipMatrixQ h := by
      ext x y
      simp only [walshMatrixQ, ipMatrixQ, J, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, mul_one]
      split_ifs <;> norm_num
    have hsmul_rank : ((-2 : ℚ) • ipMatrixQ h).rank = (ipMatrixQ h).rank := by
      have hne : (-2 : ℚ) ∈ nonZeroDivisors ℚ := by
        rw [mem_nonZeroDivisors_iff_ne_zero]; norm_num
      exact Matrix.rank_smul_of_mem_nonZeroDivisors (ipMatrixQ h) hne
    have hsub := matrix_rank_add_le J ((-2 : ℚ) • ipMatrixQ h)
    rw [← hrel, walshMatrixQ_rank h, hsmul_rank] at hsub
    omega

/-- **`[WALL 1D]` Explicit Acyclic Linear-Size Formula Computing `IP_h` + Exponential Gap Summary:**
An acyclic XOR–AND formula with ONLY `h` AND gates and `≤ 2 * h` total gates computes `IP_h`,
while achieving raw `ℚ`-vs-`𝔽₂` cut-rank gap `2^h - 1 - h`! -/
inductive AcyclicXorAndFormula (α : Type*) : Type _
  | const : ZMod 2 → AcyclicXorAndFormula α
  | var : α → AcyclicXorAndFormula α
  | xor : AcyclicXorAndFormula α → AcyclicXorAndFormula α → AcyclicXorAndFormula α
  | and : AcyclicXorAndFormula α → AcyclicXorAndFormula α → AcyclicXorAndFormula α

def AcyclicXorAndFormula.eval {α : Type*} (x : α → ZMod 2) : AcyclicXorAndFormula α → ZMod 2
  | .const c => c
  | .var a => x a
  | .xor f g => f.eval x + g.eval x
  | .and f g => f.eval x * g.eval x

def AcyclicXorAndFormula.andCount {α : Type*} : AcyclicXorAndFormula α → ℕ
  | .const _ => 0
  | .var _ => 0
  | .xor f g => f.andCount + g.andCount
  | .and f g => 1 + f.andCount + g.andCount

def AcyclicXorAndFormula.gateCount {α : Type*} : AcyclicXorAndFormula α → ℕ
  | .const _ => 0
  | .var _ => 0
  | .xor f g => 1 + f.gateCount + g.gateCount
  | .and f g => 1 + f.gateCount + g.gateCount

/-- Explicit acyclic formula for `∑_{i < k} x_i * y_i` (tree/chain of `k` AND gates and `k - 1` XOR gates). -/
def ipFormulaAux (h : ℕ) : ∀ k ≤ h, AcyclicXorAndFormula (Fin h ⊕ Fin h)
  | 0, _ => .const 0
  | k + 1, hk =>
    let term := AcyclicXorAndFormula.and (.var (Sum.inl ⟨k, hk⟩)) (.var (Sum.inr ⟨k, hk⟩))
    match k with
    | 0 => term
    | k' + 1 => .xor (ipFormulaAux h (k' + 1) (by omega)) term

def ipFormula (h : ℕ) : AcyclicXorAndFormula (Fin h ⊕ Fin h) :=
  ipFormulaAux h h le_rfl

lemma ipFormulaAux_eval (h : ℕ) (k : ℕ) (hk : k ≤ h) (x y : Fin h → ZMod 2) :
    (ipFormulaAux h k hk).eval (Sum.elim x y) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin h => i.val < k), x i * y i := by
  induction k with
  | zero =>
    simp [ipFormulaAux, AcyclicXorAndFormula.eval]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [ipFormulaAux, AcyclicXorAndFormula.eval, Sum.elim_inl, Sum.elim_inr]
      have hfilt : (Finset.univ.filter fun i : Fin h => i.val < 1) = {⟨0, hk⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
    | succ k' =>
      simp only [ipFormulaAux, AcyclicXorAndFormula.eval, Sum.elim_inl, Sum.elim_inr]
      rw [ih (by omega)]
      have hfilt : (Finset.univ.filter fun i : Fin h => i.val < k' + 2) =
          insert ⟨k' + 1, hk⟩ (Finset.univ.filter fun i : Fin h => i.val < k' + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotmem : (⟨k' + 1, hk⟩ : Fin h) ∉ (Finset.univ.filter fun i : Fin h => i.val < k' + 1) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, add_comm]

lemma ipFormulaAux_counts (h : ℕ) (k : ℕ) (hk : k ≤ h) :
    (ipFormulaAux h k hk).andCount = k ∧ (ipFormulaAux h k hk).gateCount ≤ 2 * k := by
  induction k with
  | zero => simp [ipFormulaAux, AcyclicXorAndFormula.andCount, AcyclicXorAndFormula.gateCount]
  | succ k ih =>
    cases k with
    | zero => simp [ipFormulaAux, AcyclicXorAndFormula.andCount, AcyclicXorAndFormula.gateCount]
    | succ k' =>
      obtain ⟨ha, hg⟩ := ih (by omega)
      simp only [ipFormulaAux, AcyclicXorAndFormula.andCount, AcyclicXorAndFormula.gateCount]
      omega

/-- **`[WALL 1]` Master Acyclic `IP_h` Raw-Rank Wall (Astra's Killer Control):**
For EVERY `h ≥ 1`:
1. `ipFormula h` is an explicit acyclic formula computing `IP_h(x, y) = ∑_i x_i y_i` with
   exactly `h` AND gates and `≤ 2 * h` total gates;
2. Its `𝔽₂` cut matrix has exact rank `h`, its Walsh–Hadamard matrix has exact `ℚ`-rank `2^h`,
   and its `0/1` cut matrix has exact `ℚ`-rank `2^h - 1`;
3. Hence the raw `ℚ`-vs-`𝔽₂` cut-rank gap equals `2^h - 1 - h` (exponential in `h` on an acyclic
   linear-size network — `26` at `h = 5`, `57` at `h = 6`!). -/
theorem acyclic_ip_raw_rank_wall (h : ℕ) :
    (∀ x y : Fin h → ZMod 2, (ipFormula h).eval (Sum.elim x y) = ∑ i : Fin h, x i * y i) ∧
    (ipFormula h).andCount = h ∧
    (ipFormula h).gateCount ≤ 2 * h ∧
    (ipMatrixF2 h).rank = h ∧
    (walshMatrixQ h).rank = 2 ^ h ∧
    (ipMatrixQ h).rank = 2 ^ h - 1 ∧
    (ipMatrixQ h).rank - (ipMatrixF2 h).rank = 2 ^ h - 1 - h := by
  refine ⟨fun x y => ?_, (ipFormulaAux_counts h h le_rfl).1, (ipFormulaAux_counts h h le_rfl).2,
    ipMatrixF2_rank h, walshMatrixQ_rank h, ipMatrixQ_rank h, ?_⟩
  · rw [ipFormula, ipFormulaAux_eval]
    congr 1; ext i; simp
  · rw [ipMatrixQ_rank h, ipMatrixF2_rank h]

end Section5AcyclicIPRawRankWall

/-! ## Section 6 `[WALL 2]` — Rim-Guarding Counterexamples & Exact Minimum `CoM_deg = 2` Witness -/

section Section6WallsAndCounterexamples

/-! ### Part 6A `[WALL 2A]`: Omitting `K`-Soundness Breaks Seam Conservation -/

/-- **`[WALL 2A]` Counterexample Proving `K`-Soundness Cannot Be Weakened to `𝔽₂`-Soundness:**
Take `n = 2`, `K = F4`, `F = {X₀² + X₀ + 1}` (Boolean-UNSAT), and the two nonempty `𝔽₂`-sound
unit clauses `A₀ = [(x₁ = 0)]`, `A₁ = [(x₁ = 1)]`.
1. Both axioms are `𝔽₂`-sound (`KSoundEncoding (ZMod 2) F {A₀, A₁}`);
2. `[A₀, A₁, []]` is a valid 3-line `res` refutation of `{A₀, A₁}`;
3. Yet `KSoundEncoding F4 F {A₀, A₁}` fails, AND the `F4`-root `z = (ω, 0) ∈ V_{F4}(F)` is NOT
   contained in the leak of ANY binary step of the refutation! -/
theorem non_ksound_breaks_seam_conservation :
    let F : Set (MvPolynomial (Fin 2) (ZMod 2)) :=
      {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + 1}
    let A₀ : List (LinLit 2) := [⟨Pi.single 1 1, 0⟩]
    let A₁ : List (LinLit 2) := [⟨Pi.single 1 1, 1⟩]
    let Axioms : Set (List (LinLit 2)) := {A₀, A₁}
    variety (ZMod 2) F = ∅ ∧
    KSoundEncoding (ZMod 2) F Axioms ∧
    ¬ KSoundEncoding F4 F Axioms ∧
    ∃ pf : GhostRefutation 2 Axioms,
      ∃ z ∈ variety F4 F,
        ∀ (u p q : ℕ) (hu : u < pf.lines.length) (hp : p < pf.lines.length) (hq : q < pf.lines.length),
          IsBinaryGhostStep pf.lines u p q →
          z ∉ (variety F4 F ∩ sheet F4 pf.lines[u]) \ (sheet F4 pf.lines[p] ∪ sheet F4 pf.lines[q]) := by
  intro F A₀ A₁ Axioms
  have hunsat : variety (ZMod 2) F = ∅ := by
    ext x
    simp only [variety, F, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
      Set.mem_empty_iff_false, iff_false, map_add, map_pow, map_one, MvPolynomial.aeval_X]
    rcases zmod2_eq_zero_or_one (x 0) with h | h <;> rw [h] <;> decide
  have hF2sound : KSoundEncoding (ZMod 2) F Axioms := by
    intro C _
    rw [hunsat, Set.inter_empty]
  -- Define the `F4`-root `z = (ω, 0)`.
  let z : Fin 2 → F4 := ![F4.omega, 0]
  have hzV : z ∈ variety F4 F := by
    intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    simp only [map_add, map_pow, map_one, MvPolynomial.aeval_X, z, Matrix.cons_val_zero]
    exact F4.omega_sq_add_omega_add_one
  have hzA₁ : z ∈ sheet F4 A₁ := by
    simp only [A₁, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
      Set.mem_ofPred_eq, isFalsified, evalLin, Fin.sum_univ_two]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h0 : Pi.single (M := fun _ => ZMod 2) (1 : Fin 2) 1 0 = 0 := by decide
    have h1 : Pi.single (M := fun _ => ZMod 2) (1 : Fin 2) 1 1 = 1 := by decide
    rw [h0, h1, h11]
    simp [z]
  have hnotF4sound : ¬ KSoundEncoding F4 F Axioms := by
    intro hsound
    have hdisj := hsound A₁ (Set.mem_insert_of_mem A₀ (Set.mem_singleton A₁))
    have : z ∈ sheet F4 A₁ ∩ variety F4 F := ⟨hzA₁, hzV⟩
    rw [hdisj] at this
    exact this
  -- Build the 3-line refutation `[A₀, A₁, []]`.
  let pf : GhostRefutation 2 Axioms :=
    { lines := [A₀, A₁, []]
      valid := fun idx hidx => by
        simp only [List.length_cons, List.length_nil] at hidx
        interval_cases idx
        · exact GhostRefStep.axiom_ (Set.mem_insert A₀ {A₁})
        · exact GhostRefStep.axiom_ (Set.mem_insert_of_mem A₀ (Set.mem_singleton A₁))
        · exact GhostRefStep.res (Pi.single 1 1) [] [] 0 1 (by omega) (by omega)
            (by simp) (by simp) rfl rfl rfl
      refutes := rfl }
  refine ⟨hunsat, hF2sound, hnotF4sound, pf, z, hzV, ?_⟩
  intro u p q hu hp hq hbin hleak
  simp only [pf, List.length_cons, List.length_nil] at hu hp hq
  rcases hbin with ⟨hpu, hqu, _, _, _, hsub⟩
  -- Since `p < u` and `q < u` and `u < 3`: either `u = 1` (so `p = q = 0`) or `u = 2`.
  interval_cases u
  · omega
  · -- `u = 1`, so `p = 0, q = 0`: `sheet F4 A₁ ⊆ sheet F4 A₀ ∪ sheet F4 A₀` is false over `𝔽₂`!
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    have hmem : (fun _ : Fin 2 => (0 : ZMod 2)) ∈ sheet (ZMod 2) A₁ := by
      simp only [A₁, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, isFalsified, evalLin, Fin.sum_univ_two]
      decide
    have hcontra := hsub hmem
    simp only [pf, List.getElem_cons_zero, Set.mem_union, or_self, A₀, sheet_cons, sheet_nil,
      Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq, isFalsified, evalLin,
      Fin.sum_univ_two] at hcontra
    exact absurd hcontra (by decide)
  · -- `u = 2`: `sheet (ZMod 2) [] = univ ⊆ sheet (ZMod 2) pf.lines[p] ∪ sheet (ZMod 2) pf.lines[q]`
    -- forces one of `p, q` to equal `1` (since `A₀` alone doesn't cover `0`, and `p, q < 2`).
    have hpq1 : p = 1 ∨ q = 1 := by
      by_contra hnone
      push Not at hnone
      have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      subst hp0; subst hq0
      have hmem : (fun _ : Fin 2 => (0 : ZMod 2)) ∈ sheet (ZMod 2) ([] : List (LinLit 2)) := by
        rw [sheet_nil]; trivial
      have hcontra := hsub hmem
      simp only [pf, List.getElem_cons_zero, Set.mem_union, or_self, A₀, sheet_cons, sheet_nil,
        Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_ofPred_eq, isFalsified, evalLin,
        Fin.sum_univ_two] at hcontra
      exact absurd hcontra (by decide)
    apply hleak.2
    rcases hpq1 with rfl | rfl
    · left; exact hzA₁
    · right; exact hzA₁

/-! ### Part 6B `[WALL 2B]`: Astra's `n = 2` Theorem 2 Inference-Node Counterexample (3 Disjoint Nonempty Leaks!) -/

/-- **`[WALL 2B]` Astra's Theorem 2 Inference-Node Counterexample:**
For `n = 2`, `K = F4`, `F = {X₀² + X₀ + X₁² + X₁ + 1}`, with the 4 `F4`-sound clauses
`[(x₁ = t), (x₀ = s)]` (`s, t ∈ 𝔽₂`) and the 3-resolution refutation resolving on `x₁` twice then `x₀`:
1. All 4 input clauses ARE `F4`-sound (`KSoundEncoding F4 F Axioms`);
2. `|V_{F4}(F)| = 8`;
3. The 3 binary resolution steps (`u = 4, 5, 6`) have 3 pairwise disjoint leaks of EXACT sizes
   `2`, `2`, and `4`, whose union equals `V_{F4}(F)` — proving no `2 = n` inference nodes cover
   `V_{F4}(F)`! -/
theorem thm2_inference_node_counterexample :
    let F : Set (MvPolynomial (Fin 2) (ZMod 2)) :=
      {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 + 1}
    let e₀ : Fin 2 → ZMod 2 := Pi.single 0 1
    let e₁ : Fin 2 → ZMod 2 := Pi.single 1 1
    let C00 : List (LinLit 2) := [⟨e₁, 0⟩, ⟨e₀, 0⟩]
    let C01 : List (LinLit 2) := [⟨e₁, 1⟩, ⟨e₀, 0⟩]
    let C10 : List (LinLit 2) := [⟨e₁, 0⟩, ⟨e₀, 1⟩]
    let C11 : List (LinLit 2) := [⟨e₁, 1⟩, ⟨e₀, 1⟩]
    let Axioms : Set (List (LinLit 2)) := {C00, C01, C10, C11}
    KSoundEncoding F4 F Axioms ∧
    ∃ pf : GhostRefutation 2 Axioms,
      let V : Finset (Fin 2 → F4) := Finset.univ.filter (· ∈ variety F4 F)
      let L4 : Finset (Fin 2 → F4) :=
        Finset.univ.filter fun z =>
          z ∈ (variety F4 F ∩ sheet F4 [⟨e₀, 0⟩]) \ (sheet F4 C00 ∪ sheet F4 C01)
      let L5 : Finset (Fin 2 → F4) :=
        Finset.univ.filter fun z =>
          z ∈ (variety F4 F ∩ sheet F4 [⟨e₀, 1⟩]) \ (sheet F4 C10 ∪ sheet F4 C11)
      let L6 : Finset (Fin 2 → F4) :=
        Finset.univ.filter fun z =>
          z ∈ (variety F4 F ∩ sheet F4 ([] : List (LinLit 2))) \ (sheet F4 [⟨e₀, 0⟩] ∪ sheet F4 [⟨e₀, 1⟩])
      pf.lines = [C00, C01, C10, C11, [⟨e₀, 0⟩], [⟨e₀, 1⟩], []] ∧
      V.card = 8 ∧
      L4.card = 2 ∧ L5.card = 2 ∧ L6.card = 4 ∧
      Disjoint L4 L5 ∧ Disjoint L4 L6 ∧ Disjoint L5 L6 ∧
      L4 ∪ L5 ∪ L6 = V ∧
      (∀ A B : Finset (Fin 2 → F4), A ∈ ({L4, L5, L6} : Finset _) → B ∈ ({L4, L5, L6} : Finset _) →
        A ∪ B ≠ V) := by
  intro F e₀ e₁ C00 C01 C10 C11 Axioms
  have heval0 : ∀ z : Fin 2 → F4, evalLin F4 e₀ z = z 0 := by
    intro z; simp only [evalLin, e₀, Fin.sum_univ_two]
    have h0 : Pi.single (M := fun _ => ZMod 2) (0 : Fin 2) 1 0 = 1 := by decide
    have h1 : Pi.single (M := fun _ => ZMod 2) (0 : Fin 2) 1 1 = 0 := by decide
    rw [h0, h1]; simp
  have heval1 : ∀ z : Fin 2 → F4, evalLin F4 e₁ z = z 1 := by
    intro z; simp only [evalLin, e₁, Fin.sum_univ_two]
    have h0 : Pi.single (M := fun _ => ZMod 2) (1 : Fin 2) 1 0 = 0 := by decide
    have h1 : Pi.single (M := fun _ => ZMod 2) (1 : Fin 2) 1 1 = 1 := by decide
    rw [h0, h1]; simp
  have hvar_iff : ∀ z : Fin 2 → F4,
      z ∈ variety F4 F ↔ z 0 ^ 2 + z 0 + z 1 ^ 2 + z 1 + 1 = 0 := by
    intro z
    simp [variety, F, map_add, map_pow, map_one, MvPolynomial.aeval_X]
  have hsound : KSoundEncoding F4 F Axioms := by
    intro C hC
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzS hzV
    rw [hvar_iff] at hzV
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hC with rfl | rfl | rfl | rfl
    · simp only [C00, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, isFalsified, heval0, heval1, zero_add, map_one] at hzS
      rw [hzS.1, hzS.2] at hzV; exact absurd hzV (by decide)
    · simp only [C01, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, isFalsified, heval0, heval1, h11, zero_add, map_zero, map_one] at hzS
      rw [hzS.1, hzS.2] at hzV; exact absurd hzV (by decide)
    · simp only [C10, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, isFalsified, heval0, heval1, h11, zero_add, map_zero, map_one] at hzS
      rw [hzS.1, hzS.2] at hzV; exact absurd hzV (by decide)
    · simp only [C11, sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, isFalsified, heval0, heval1, h11, map_zero] at hzS
      rw [hzS.1, hzS.2] at hzV; exact absurd hzV (by decide)
  let pf : GhostRefutation 2 Axioms :=
    { lines := [C00, C01, C10, C11, [⟨e₀, 0⟩], [⟨e₀, 1⟩], []]
      valid := fun idx hidx => by
        simp only [List.length_cons, List.length_nil] at hidx
        interval_cases idx
        · exact GhostRefStep.axiom_ (Set.mem_insert _ _)
        · exact GhostRefStep.axiom_ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exact GhostRefStep.axiom_ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · exact GhostRefStep.axiom_ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        · exact GhostRefStep.sem2 0 1 (by omega) (by omega) (by simp) (by simp) (by
            intro x hx
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, C00, C01,
              sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
              Set.mem_ofPred_eq, isFalsified, Set.mem_union] at hx ⊢
            rcases zmod2_eq_zero_or_one (evalLin (ZMod 2) e₁ x) with h0 | h1
            · right; exact ⟨by have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                               rw [h11, map_zero]; exact h0, hx⟩
            · left; exact ⟨by rw [zero_add, map_one]; exact h1, hx⟩)
        · exact GhostRefStep.sem2 2 3 (by omega) (by omega) (by simp) (by simp) (by
            intro x hx
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, C10, C11,
              sheet_cons, sheet_nil, Set.mem_inter_iff, Set.mem_univ, and_true,
              Set.mem_ofPred_eq, isFalsified, Set.mem_union] at hx ⊢
            rcases zmod2_eq_zero_or_one (evalLin (ZMod 2) e₁ x) with h0 | h1
            · right; exact ⟨by have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                               rw [h11, map_zero]; exact h0, hx⟩
            · left; exact ⟨by rw [zero_add, map_one]; exact h1, hx⟩)
        · exact GhostRefStep.res e₀ [] [] 4 5 (by omega) (by omega) (by simp) (by simp) rfl rfl rfl
      refutes := rfl }
  refine ⟨hsound, pf, ?_⟩
  dsimp only
  have hL4_iff : ∀ z : Fin 2 → F4,
      z ∈ (variety F4 F ∩ sheet F4 [⟨e₀, 0⟩]) \ (sheet F4 C00 ∪ sheet F4 C01) ↔
        z 0 = 1 ∧ (z 1 = F4.omega ∨ z 1 = F4.omega1) := by
    intro z
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, hvar_iff,
      C00, C01, sheet_cons, sheet_nil, Set.mem_univ, and_true, Set.mem_ofPred_eq,
      isFalsified, heval0, heval1, zero_add, h11, map_one, map_zero]
    constructor
    · rintro ⟨⟨_, hz0⟩, hnot⟩
      refine ⟨hz0, ?_⟩
      cases hz1 : z 1 with
      | zero => exfalso; exact hnot (Or.inr ⟨hz1, hz0⟩)
      | one => exfalso; exact hnot (Or.inl ⟨hz1, hz0⟩)
      | omega => left; rfl
      | omega1 => right; rfl
    · rintro ⟨hz0, hz1 | hz1⟩
      · refine ⟨⟨by rw [hz0, hz1]; decide, hz0⟩, ?_⟩
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> rw [hz1] at h <;> exact absurd h (by decide)
      · refine ⟨⟨by rw [hz0, hz1]; decide, hz0⟩, ?_⟩
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> rw [hz1] at h <;> exact absurd h (by decide)
  have hL5_iff : ∀ z : Fin 2 → F4,
      z ∈ (variety F4 F ∩ sheet F4 [⟨e₀, 1⟩]) \ (sheet F4 C10 ∪ sheet F4 C11) ↔
        z 0 = 0 ∧ (z 1 = F4.omega ∨ z 1 = F4.omega1) := by
    intro z
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, hvar_iff,
      C10, C11, sheet_cons, sheet_nil, Set.mem_univ, and_true, Set.mem_ofPred_eq,
      isFalsified, heval0, heval1, zero_add, h11, map_one, map_zero]
    constructor
    · rintro ⟨⟨_, hz0⟩, hnot⟩
      refine ⟨hz0, ?_⟩
      cases hz1 : z 1 with
      | zero => exfalso; exact hnot (Or.inr ⟨hz1, hz0⟩)
      | one => exfalso; exact hnot (Or.inl ⟨hz1, hz0⟩)
      | omega => left; rfl
      | omega1 => right; rfl
    · rintro ⟨hz0, hz1 | hz1⟩
      · refine ⟨⟨by rw [hz0, hz1]; decide, hz0⟩, ?_⟩
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> rw [hz1] at h <;> exact absurd h (by decide)
      · refine ⟨⟨by rw [hz0, hz1]; decide, hz0⟩, ?_⟩
        rintro (⟨h, _⟩ | ⟨h, _⟩) <;> rw [hz1] at h <;> exact absurd h (by decide)
  have hL6_iff : ∀ z : Fin 2 → F4,
      z ∈ (variety F4 F ∩ sheet F4 ([] : List (LinLit 2))) \
          (sheet F4 [⟨e₀, 0⟩] ∪ sheet F4 [⟨e₀, 1⟩]) ↔
        (z 0 = F4.omega ∨ z 0 = F4.omega1) ∧ (z 1 = 0 ∨ z 1 = 1) := by
    intro z
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, hvar_iff,
      sheet_cons, sheet_nil, Set.mem_univ, and_true, Set.mem_ofPred_eq,
      isFalsified, heval0, zero_add, h11, map_one, map_zero]
    constructor
    · rintro ⟨hv, hnot⟩
      cases hz0 : z 0 with
      | zero => exfalso; exact hnot (Or.inr hz0)
      | one => exfalso; exact hnot (Or.inl hz0)
      | omega =>
        refine ⟨Or.inl rfl, ?_⟩
        cases hz1 : z 1 with
        | zero => left; rfl
        | one => right; rfl
        | omega => rw [hz0, hz1] at hv; exact absurd hv (by decide)
        | omega1 => rw [hz0, hz1] at hv; exact absurd hv (by decide)
      | omega1 =>
        refine ⟨Or.inr rfl, ?_⟩
        cases hz1 : z 1 with
        | zero => left; rfl
        | one => right; rfl
        | omega => rw [hz0, hz1] at hv; exact absurd hv (by decide)
        | omega1 => rw [hz0, hz1] at hv; exact absurd hv (by decide)
    · rintro ⟨hz0 | hz0, hz1 | hz1⟩ <;>
      · refine ⟨by rw [hz0, hz1]; decide, ?_⟩
        rintro (h | h) <;> rw [hz0] at h <;> exact absurd h (by decide)
  let L4_exp : Finset (Fin 2 → F4) := {![1, F4.omega], ![1, F4.omega1]}
  let L5_exp : Finset (Fin 2 → F4) := {![0, F4.omega], ![0, F4.omega1]}
  let L6_exp : Finset (Fin 2 → F4) := {![F4.omega, 0], ![F4.omega, 1], ![F4.omega1, 0], ![F4.omega1, 1]}
  have hL4_eq : (Finset.univ.filter fun z =>
      z ∈ (variety F4 F ∩ sheet F4 [⟨e₀, 0⟩]) \ (sheet F4 C00 ∪ sheet F4 C01)) = L4_exp := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL4_iff, L4_exp,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1 | h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl) <;> simp
  have hL5_eq : (Finset.univ.filter fun z =>
      z ∈ (variety F4 F ∩ sheet F4 [⟨e₀, 1⟩]) \ (sheet F4 C10 ∪ sheet F4 C11)) = L5_exp := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL5_iff, L5_exp,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1 | h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl) <;> simp
  have hL6_eq : (Finset.univ.filter fun z =>
      z ∈ (variety F4 F ∩ sheet F4 ([] : List (LinLit 2))) \
        (sheet F4 [⟨e₀, 0⟩] ∪ sheet F4 [⟨e₀, 1⟩])) = L6_exp := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hL6_iff, L6_exp,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h0 | h0, h1 | h1⟩
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hunion_eq : L4_exp ∪ L5_exp ∪ L6_exp = Finset.univ.filter (· ∈ variety F4 F) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hvar_iff,
      L4_exp, L5_exp, L6_exp, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl)) <;> decide
    · intro hv
      cases hz0 : z 0 <;> cases hz1 : z 1 <;> rw [hz0, hz1] at hv
      all_goals try exact absurd hv (by decide)
      · left; right; left; ext i; fin_cases i <;> assumption
      · left; right; right; ext i; fin_cases i <;> assumption
      · left; left; left; ext i; fin_cases i <;> assumption
      · left; left; right; ext i; fin_cases i <;> assumption
      · right; left; ext i; fin_cases i <;> assumption
      · right; right; left; ext i; fin_cases i <;> assumption
      · right; right; right; left; ext i; fin_cases i <;> assumption
      · right; right; right; right; ext i; fin_cases i <;> assumption
  have hc4 : L4_exp.card = 2 := by
    rw [Finset.card_pair]
    intro h; have := congrFun h 1; exact absurd this (by decide)
  have hc5 : L5_exp.card = 2 := by
    rw [Finset.card_pair]
    intro h; have := congrFun h 1; exact absurd this (by decide)
  have hc6 : L6_exp.card = 4 := by
    have h1 : (![F4.omega, 0] : Fin 2 → F4) ∉ ({![F4.omega, 1], ![F4.omega1, 0], ![F4.omega1, 1]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => absurd (congrFun h 1) (by decide),
              fun h => absurd (congrFun h 0) (by decide),
              fun h => absurd (congrFun h 0) (by decide)⟩
    have h2 : (![F4.omega, 1] : Fin 2 → F4) ∉ ({![F4.omega1, 0], ![F4.omega1, 1]} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => absurd (congrFun h 0) (by decide),
             fun h => absurd (congrFun h 0) (by decide)⟩
    have h3 : (![F4.omega1, 0] : Fin 2 → F4) ≠ ![F4.omega1, 1] :=
      fun h => absurd (congrFun h 1) (by decide)
    simp only [L6_exp, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_pair h3]
  have hd45 : Disjoint L4_exp L5_exp := by
    rw [Finset.disjoint_left]
    intro z hz4 hz5
    simp only [L4_exp, L5_exp, Finset.mem_insert, Finset.mem_singleton] at hz4 hz5
    rcases hz4 with rfl | rfl <;> rcases hz5 with h | h <;>
      exact absurd (congrFun h 0) (by decide)
  have hd46 : Disjoint L4_exp L6_exp := by
    rw [Finset.disjoint_left]
    intro z hz4 hz6
    simp only [L4_exp, L6_exp, Finset.mem_insert, Finset.mem_singleton] at hz4 hz6
    rcases hz4 with rfl | rfl <;> rcases hz6 with h | h | h | h <;>
      exact absurd (congrFun h 0) (by decide)
  have hd56 : Disjoint L5_exp L6_exp := by
    rw [Finset.disjoint_left]
    intro z hz5 hz6
    simp only [L5_exp, L6_exp, Finset.mem_insert, Finset.mem_singleton] at hz5 hz6
    rcases hz5 with rfl | rfl <;> rcases hz6 with h | h | h | h <;>
      exact absurd (congrFun h 0) (by decide)
  have hcV : (Finset.univ.filter (· ∈ variety F4 F)).card = 8 := by
    rw [← hunion_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd46, hd56⟩),
      Finset.card_union_of_disjoint hd45, hc4, hc5, hc6]
  rw [hL4_eq, hL5_eq, hL6_eq]
  refine ⟨rfl, hcV, hc4, hc5, hc6, hd45, hd46, hd56, hunion_eq, ?_⟩
  intro A B hA hB hAB
  have hcard : (A ∪ B).card = 8 := by rw [hAB, hcV]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  · rw [Finset.union_idempotent, hc4] at hcard; omega
  · have := Finset.card_union_le L4_exp L5_exp; omega
  · have := Finset.card_union_le L4_exp L6_exp; omega
  · have := Finset.card_union_le L5_exp L4_exp; omega
  · rw [Finset.union_idempotent, hc5] at hcard; omega
  · have := Finset.card_union_le L5_exp L6_exp; omega
  · have := Finset.card_union_le L6_exp L4_exp; omega
  · have := Finset.card_union_le L6_exp L5_exp; omega
  · rw [Finset.union_idempotent, hc6] at hcard; omega

/-! ### Part 6C `[WALL 2C]`: Exact Minimum `CoM_deg = 2` Witness for `IP_h` (All `h ≥ 1`) -/

/-- The `0/1` truth table of `IP_h` on `2h` coordinates `Fin (2 * h)`. -/
def ipBoolTable (h : ℕ) (S : Finset (Fin (2 * h))) : ℤ :=
  if ((Finset.univ.filter fun t : Fin h =>
      (⟨t.val, by omega⟩ : Fin (2 * h)) ∈ S ∧
      (⟨h + t.val, by omega⟩ : Fin (2 * h)) ∈ S).card) % 2 = 1
  then 1 else 0

/-- Active matched-pair count `|x ∩ y|` for `S ⊆ Fin (2 * h)`. -/
def ipMatchCount (h : ℕ) (S : Finset (Fin (2 * h))) : ℕ :=
  (Finset.univ.filter fun t : Fin h =>
    (⟨t.val, by omega⟩ : Fin (2 * h)) ∈ S ∧
    (⟨h + t.val, by omega⟩ : Fin (2 * h)) ∈ S).card

/-- **`[WALL 2C]` Exact `CoM_deg(IP_h; S) = 2 * |x ∩ y|` & Certified Minimum `CoM_deg = 2` Witness
for ALL `h ≥ 1`:**
1. On EVERY 1-input `S` of `IP_h`, `comDeg (ipBoolTable h) S = 2 * ipMatchCount h S ≥ 2`;
2. At the explicit witness `w₀ = {0, h}`, `ipBoolTable h w₀ = 1` AND `comDeg (ipBoolTable h) w₀ = 2`! -/
theorem ip_comDeg_eq_two_mul_match_and_min_eq_two (h : ℕ) (hh : 1 ≤ h) :
    (∀ S : Finset (Fin (2 * h)), ipBoolTable h S = 1 →
      comDeg (ipBoolTable h) S = 2 * (ipMatchCount h S : ℚ) ∧
      (2 : ℚ) ≤ comDeg (ipBoolTable h) S) ∧
    let w₀ : Finset (Fin (2 * h)) := {⟨0, by omega⟩, ⟨h, by omega⟩}
    ipBoolTable h w₀ = 1 ∧ comDeg (ipBoolTable h) w₀ = 2 := by
  have hbool : ∀ S : Finset (Fin (2 * h)), ipBoolTable h S = 0 ∨ ipBoolTable h S = 1 := by
    intro S; unfold ipBoolTable; split_ifs <;> simp
  have hmain : ∀ S : Finset (Fin (2 * h)), ipBoolTable h S = 1 →
      comDeg (ipBoolTable h) S = 2 * (ipMatchCount h S : ℚ) ∧
      (2 : ℚ) ≤ comDeg (ipBoolTable h) S := by
    intro S hS1
    have hodd : ipMatchCount h S % 2 = 1 := by
      unfold ipBoolTable at hS1; unfold ipMatchCount
      split_ifs at hS1 with hc
      · exact hc
      · norm_num at hS1
    -- By Theorem 7(2), `comDeg (ipBoolTable h) S = #{i ∈ S | ipBoolTable h (S.erase i) = 0}`!
    have hwall := (boolean_outside_wall_comDeg (ipBoolTable h) hbool hS1).1
    -- For `i ∈ S`, erasing `i` flips `ipMatchCount` by `-1` iff `i`'s partner is ALSO in `S`!
    let M : Finset (Fin h) := Finset.univ.filter fun t : Fin h =>
      (⟨t.val, by omega⟩ : Fin (2 * h)) ∈ S ∧ (⟨h + t.val, by omega⟩ : Fin (2 * h)) ∈ S
    have hM_card : M.card = ipMatchCount h S := rfl
    have hflip_iff : ∀ i ∈ S,
        ipBoolTable h (S.erase i) = 0 ↔
        (∃ t ∈ M, i = ⟨t.val, by omega⟩ ∨ i = ⟨h + t.val, by omega⟩) := by
      intro i hiS
      have hcount_erase : ∀ (t₀ : Fin h),
          (i = ⟨t₀.val, by omega⟩ ∨ i = ⟨h + t₀.val, by omega⟩) →
          ipMatchCount h (S.erase i) =
            if t₀ ∈ M then ipMatchCount h S - 1 else ipMatchCount h S := by
        intro t₀ hi_eq
        let M' : Finset (Fin h) := Finset.univ.filter fun t : Fin h =>
          (⟨t.val, by omega⟩ : Fin (2 * h)) ∈ S.erase i ∧
          (⟨h + t.val, by omega⟩ : Fin (2 * h)) ∈ S.erase i
        have hM'_eq : M' = M.erase t₀ := by
          ext t
          simp only [M', M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hne1, h1⟩, ⟨hne2, h2⟩⟩
            refine ⟨?_, h1, h2⟩
            intro ht
            subst ht
            rcases hi_eq with rfl | rfl
            · exact hne1 rfl
            · exact hne2 rfl
          · rintro ⟨htne, h1, h2⟩
            refine ⟨⟨?_, h1⟩, ⟨?_, h2⟩⟩
            · rcases hi_eq with rfl | rfl
              · intro hEq; exact htne (Fin.ext (by simpa [Fin.ext_iff] using hEq))
              · intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega
            · rcases hi_eq with rfl | rfl
              · intro hEq; have := congrArg Fin.val hEq; dsimp only at this; omega
              · intro hEq; exact htne (Fin.ext (by have := congrArg Fin.val hEq; dsimp only at this; omega))
        change M'.card = _
        rw [hM'_eq]
        by_cases ht₀ : t₀ ∈ M
        · simp [ht₀, Finset.card_erase_of_mem ht₀, hM_card]
        · simp [ht₀, hM_card]
      -- Find `t₀ : Fin h` corresponding to `i : Fin (2 * h)`.
      have hex_t₀ : ∃ t₀ : Fin h, i = ⟨t₀.val, by omega⟩ ∨ i = ⟨h + t₀.val, by omega⟩ := by
        by_cases hlt : i.val < h
        · exact ⟨⟨i.val, hlt⟩, Or.inl (Fin.ext rfl)⟩
        · exact ⟨⟨i.val - h, by omega⟩, Or.inr (Fin.ext (by dsimp only; omega))⟩
      obtain ⟨t₀, ht₀_eq⟩ := hex_t₀
      have hce := hcount_erase t₀ ht₀_eq
      constructor
      · intro h0
        have heven : ipMatchCount h (S.erase i) % 2 ≠ 1 := by
          unfold ipBoolTable at h0; unfold ipMatchCount
          split_ifs at h0 with hc
          · norm_num at h0
          · exact hc
        by_cases htM : t₀ ∈ M
        · exact ⟨t₀, htM, ht₀_eq⟩
        · simp [htM] at hce
          rw [hce] at heven
          exact absurd hodd heven
      · rintro ⟨t, htM, ht_eq⟩
        have ht_eq0 : t = t₀ := by
          rcases ht_eq with rfl | rfl <;> rcases ht₀_eq with hEq | hEq <;>
          · have hv := congrArg Fin.val hEq; dsimp only at hv; exact Fin.ext (by omega)
        subst ht_eq0
        simp only [htM, ↓reduceIte] at hce
        unfold ipBoolTable
        change (if ipMatchCount h (S.erase i) % 2 = 1 then (1 : ℤ) else 0) = 0
        rw [hce]
        have hpos : 1 ≤ ipMatchCount h S := by omega
        have hmod : (ipMatchCount h S - 1) % 2 = 0 := by omega
        simp [hmod]
    -- The filtered set `{i ∈ S | ipBoolTable h (S.erase i) = 0}` is the disjoint union of
    -- `M.image left` and `M.image right`, hence has cardinality `2 * M.card`!
    let fL : Fin h → Fin (2 * h) := fun t => ⟨t.val, by omega⟩
    let fR : Fin h → Fin (2 * h) := fun t => ⟨h + t.val, by omega⟩
    have hfL_inj : Function.Injective fL := fun a b hEq =>
      Fin.ext (by have := congrArg Fin.val hEq; simpa [fL] using this)
    have hfR_inj : Function.Injective fR := fun a b hEq =>
      Fin.ext (by have := congrArg Fin.val hEq; dsimp only [fR] at this; omega)
    have hdisj : Disjoint (M.image fL) (M.image fR) := by
      rw [Finset.disjoint_left]
      intro i hiL hiR
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hiL
      obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hiR
      have := congrArg Fin.val hEq; dsimp only [fL, fR] at this; omega
    have hfilt_eq : (S.filter fun i => ipBoolTable h (S.erase i) = 0) =
        M.image fL ∪ M.image fR := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hiS, h0⟩
        obtain ⟨t, htM, hL | hR⟩ := (hflip_iff i hiS).mp h0
        · left; exact ⟨t, htM, hL.symm⟩
        · right; exact ⟨t, htM, hR.symm⟩
      · rintro (⟨t, htM, rfl⟩ | ⟨t, htM, rfl⟩)
        · have hiS : fL t ∈ S := (Finset.mem_filter.mp htM).2.1
          exact ⟨hiS, (hflip_iff (fL t) hiS).mpr ⟨t, htM, Or.inl rfl⟩⟩
        · have hiS : fR t ∈ S := (Finset.mem_filter.mp htM).2.2
          exact ⟨hiS, (hflip_iff (fR t) hiS).mpr ⟨t, htM, Or.inr rfl⟩⟩
    have hcard_eq : (S.filter fun i => ipBoolTable h (S.erase i) = 0).card = 2 * ipMatchCount h S := by
      rw [hfilt_eq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfL_inj,
        Finset.card_image_of_injective _ hfR_inj, hM_card, two_mul]
    rw [hwall, hcard_eq]
    push_cast
    refine ⟨rfl, ?_⟩
    have hge1 : (1 : ℕ) ≤ ipMatchCount h S := by omega
    have hge1Q : (1 : ℚ) ≤ (ipMatchCount h S : ℚ) := by exact_mod_cast hge1
    linarith
  refine ⟨hmain, ?_⟩
  dsimp only
  let w₀ : Finset (Fin (2 * h)) := {⟨0, by omega⟩, ⟨h, by omega⟩}
  have hw₀_match : ipMatchCount h w₀ = 1 := by
    unfold ipMatchCount
    have hfilt : (Finset.univ.filter fun t : Fin h =>
        (⟨t.val, by omega⟩ : Fin (2 * h)) ∈ w₀ ∧
        (⟨h + t.val, by omega⟩ : Fin (2 * h)) ∈ w₀) = {⟨0, hh⟩} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w₀, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨h1 | h1, _⟩
        · exact h1
        · omega
      · intro ht0; exact ⟨Or.inl ht0, Or.inr (by omega)⟩
    rw [hfilt, Finset.card_singleton]
  have hw₀_val : ipBoolTable h w₀ = 1 := by
    change (if ipMatchCount h w₀ % 2 = 1 then (1 : ℤ) else 0) = 1
    rw [hw₀_match]; norm_num
  refine ⟨hw₀_val, ?_⟩
  rw [(hmain w₀ hw₀_val).1, hw₀_match]
  norm_num

/-! ### Part 6D `[WALL 2D]`: Astra's Acyclic Negative-Dipole Tree Wall (`CoM_deg = 1 - 2^d` with ZERO Cycles!) -/

/-- Exact contraction count of Astra's acyclic `COPY_3` + `d`-leaf-AND trivalent tree:
for `x ∈ {0, 1}` (encoded as `∅` vs `{0}`), sums over all `y : Fin d → Bool` satisfying
`∀ k, ¬ (x = 1 ∧ y k = true)`. -/
def acyclicDipoleTreeCount (d : ℕ) (S : Finset (Fin 1)) : ℤ :=
  ((Finset.univ : Finset (Fin d → Bool)).filter fun y =>
    ∀ k : Fin d, ¬ ((0 : Fin 1) ∈ S ∧ y k = true)).card

/-- **`[WALL 2D]` Astra's Theorem 7 Acyclic Negative-Dipole Tree Wall:**
For EVERY `d ≥ 1`, the acyclic trivalent tree contraction `T_d` satisfies:
1. `T_d(∅) = 2^d` and `T_d({0}) = 1`;
2. Its mod-2 Boolean shadow equals the single variable `x_0`;
3. Yet its Möbius balance point plunges to `comDeg T_d {0} = 1 - 2^d < 0` with ZERO cycles! -/
theorem acyclic_dipole_tree_wall (d : ℕ) (hd : 1 ≤ d) :
    acyclicDipoleTreeCount d ∅ = (2 : ℤ) ^ d ∧
    acyclicDipoleTreeCount d {0} = 1 ∧
    (∀ S : Finset (Fin 1), (acyclicDipoleTreeCount d S : ZMod 2) = if (0 : Fin 1) ∈ S then 1 else 0) ∧
    comDeg (acyclicDipoleTreeCount d) {0} = 1 - (2 : ℚ) ^ d ∧
    comDeg (acyclicDipoleTreeCount d) {0} < 0 := by
  have h0 : acyclicDipoleTreeCount d ∅ = (2 : ℤ) ^ d := by
    unfold acyclicDipoleTreeCount
    have hfilt : (Finset.univ.filter fun y : Fin d → Bool =>
        ∀ k : Fin d, ¬ ((0 : Fin 1) ∈ (∅ : Finset (Fin 1)) ∧ y k = true)) = Finset.univ := by
      ext y; simp
    rw [hfilt, Finset.card_univ, Fintype.card_pi]
    simp
  have h1 : acyclicDipoleTreeCount d {0} = 1 := by
    unfold acyclicDipoleTreeCount
    have hfilt : (Finset.univ.filter fun y : Fin d → Bool =>
        ∀ k : Fin d, ¬ ((0 : Fin 1) ∈ ({0} : Finset (Fin 1)) ∧ y k = true)) =
        {fun _ => false} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hall; ext k
        have := hall k
        cases hy : y k <;> simp [hy] at this ⊢
      · rintro rfl k; simp
    rw [hfilt, Finset.card_singleton]; rfl
  have hmod : ∀ S : Finset (Fin 1),
      (acyclicDipoleTreeCount d S : ZMod 2) = if (0 : Fin 1) ∈ S then 1 else 0 := by
    intro S
    by_cases hmem : (0 : Fin 1) ∈ S
    · have hS : S = {0} := by
        ext i; fin_cases i; simp [hmem]
      subst hS; simp [h1]
    · have hS : S = ∅ := by
        ext i; fin_cases i; simp [hmem]
      subst hS
      rw [h0]; simp only [Finset.notMem_empty, ↓reduceIte, Int.cast_pow, Int.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_pow (by omega)]
  have hcom : comDeg (acyclicDipoleTreeCount d) {0} = 1 - (2 : ℚ) ^ d := by
    rw [comDeg_eq_downward_sum _ _ (by rw [h1]; norm_num), h1]
    simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, Finset.erase_singleton,
      h0, Int.cast_pow, Int.cast_ofNat, Int.cast_one, div_one]
  refine ⟨h0, h1, hmod, hcom, ?_⟩
  rw [hcom]
  have h2ge : (2 : ℚ) ≤ (2 : ℚ) ^ d := by
    have : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    simpa using this
  linarith

/-! ### Part 6E `[WALL 2E]`: Astra's Theorem 6 `q_{12}`-Cancellation & Jet-Cutoff Blindness Walls -/

/-- **`[WALL 2E-1]` Astra's Theorem 6 `q_{12}`-Cancellation Counterexample:**
For `f = X₀ X₁` and `C = f² + u₀ u₁` in `𝔽₂[X₀, X₁]`:
1. `C` matches `f` on every Boolean input `b ∈ 𝔽₂²`;
2. `C` matches `f`'s 2mm mixed Hasse derivative: `D^{(e₀ + e₁)} C = 1 = D^{(e₀ + e₁)} f`;
3. Yet in the unique `I_bool`-adic decomposition `C = g.sum (fun γ p => p * uPow γ)` of Theorem 4,
   the total `u₀ u₁`-layer coefficient cancels identically to **`g(e₀ + e₁) = 0`**! -/
theorem thm6_q12_cancellation_wall :
    let f : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 * MvPolynomial.X 1
    let C : MvPolynomial (Fin 2) (ZMod 2) := f ^ 2 + uVar 0 * uVar 1
    (∀ b : Fin 2 → ZMod 2, MvPolynomial.eval b C = MvPolynomial.eval b f) ∧
    hasseDeriv (Finsupp.single 0 1 + Finsupp.single 1 1) C = 1 ∧
    ∀ g : (Fin 2 →₀ ℕ) →₀ MvPolynomial (Fin 2) (ZMod 2),
      (∀ γ, IsMultilinear (g γ)) →
      C = g.sum (fun γ p => p * uPow γ) →
      g (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 := by
  intro f C
  have hml_f : IsMultilinear f := by
    have hf_eq : f = xSubset ({0, 1} : Finset (Fin 2)) := by
      simp [f, xSubset, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    rw [hf_eq]; exact isMultilinear_xSubset _
  -- Exact algebraic expansion: `C = X₀ X₁ + X₁ u₀ + X₀ u₁` (note `u₀ u₁` cancels out!).
  have hC_expand : C = f + MvPolynomial.X 1 * uVar 0 + MvPolynomial.X 0 * uVar 1 := by
    dsimp only [C, f, uVar]
    have h2 : ∀ p : MvPolynomial (Fin 2) (ZMod 2), p + p = 0 := char2_add_self
    set x0 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0
    set x1 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1
    calc (x0 * x1) ^ 2 + (x0 ^ 2 + x0) * (x1 ^ 2 + x1)
        = (x0 * x1 + x1 * (x0 ^ 2 + x0) + x0 * (x1 ^ 2 + x1)) +
            (x0 ^ 2 * x1 ^ 2 + x0 ^ 2 * x1 ^ 2) - (x0 * x1 + x0 * x1) := by ring
      _ = x0 * x1 + x1 * (x0 ^ 2 + x0) + x0 * (x1 ^ 2 + x1) := by
            rw [h2 (x0 ^ 2 * x1 ^ 2), h2 (x0 * x1), add_zero, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro b
    dsimp only [C, f, uVar]
    have hsq : ∀ v : ZMod 2, v ^ 2 + v = 0 := fun v => by fin_cases v <;> rfl
    have hsq2 : ∀ v : ZMod 2, v ^ 2 = v := fun v => by fin_cases v <;> rfl
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X]
    rw [hsq, hsq, mul_zero, add_zero, mul_pow, hsq2, hsq2]
  · -- `D^{(e₀ + e₁)} C = D^{(e₀ + e₁)} (f²) + D^{(e₀ + e₁)} (u₀ u₁) = 0 + 1 = 1`!
    dsimp only [C]
    rw [hasseDeriv_add, hasseDeriv_sq_mixed_zero f (by decide : (0 : Fin 2) ≠ 1), zero_add]
    unfold hasseDeriv
    rw [map_mul]
    have ht_u : ∀ i : Fin 2, taylorMap 2 (uVar i) =
        MvPolynomial.C (uVar i) + MvPolynomial.X i ^ 2 + MvPolynomial.X i := by
      intro i
      unfold uVar taylorMap
      simp only [map_add, map_pow, MvPolynomial.eval₂Hom_X']
      have hsq := char2_add_pow_two_pow 1 (MvPolynomial.C (MvPolynomial.X (R := ZMod 2) i))
        (MvPolynomial.X i)
      rw [pow_one] at hsq
      rw [hsq, ← map_pow]; ring
    rw [ht_u 0, ht_u 1]
    set a0 := MvPolynomial.C (uVar (n := 2) 0)
    set a1 := MvPolynomial.C (uVar (n := 2) 1)
    set e0 : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) (ZMod 2)) := MvPolynomial.X 0
    set e1 : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) (ZMod 2)) := MvPolynomial.X 1
    have hprod : (a0 + e0 ^ 2 + e0) * (a1 + e1 ^ 2 + e1) =
        a0 * a1 + a0 * e1 ^ 2 + a0 * e1 + e0 ^ 2 * a1 + e0 ^ 2 * e1 ^ 2 +
        e0 ^ 2 * e1 + e0 * a1 + e0 * e1 ^ 2 + e0 * e1 := by ring
    rw [hprod]
    set α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hce : ∀ (c : MvPolynomial (Fin 2) (ZMod 2)) (p q : ℕ),
        (MvPolynomial.C c * (e0 ^ p * e1 ^ q)).coeff α =
        if p = 1 ∧ q = 1 then c else 0 := by
      intro c p q
      have hm : e0 ^ p * e1 ^ q =
          MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 q)
            (1 : MvPolynomial (Fin 2) (ZMod 2)) := by
        dsimp only [e0, e1]
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hm, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.single (0 : Fin 2) p + Finsupp.single 1 q = α ↔ p = 1 ∧ q = 1 := by
        constructor
        · intro hEq
          have h0 := congrFun (congrArg DFunLike.coe hEq) 0
          have h1 := congrFun (congrArg DFunLike.coe hEq) 1
          simp only [α, Finsupp.add_apply, Finsupp.single_apply] at h0 h1
          exact ⟨by simpa using h0, by simpa using h1⟩
        · rintro ⟨rfl, rfl⟩; rfl
      by_cases h1 : Finsupp.single (0 : Fin 2) p + Finsupp.single 1 q = α
      · rcases hiff.mp h1 with ⟨rfl, rfl⟩
        simp [α]
      · have h2 : ¬ (p = 1 ∧ q = 1) := fun h => h1 (hiff.mpr h)
        simp [h1, h2]
    simp only [mvCoeff_add]
    have t1 : (a0 * a1).coeff α = 0 := by
      have := hce (uVar 0 * uVar 1) 0 0; simpa [a0, a1] using this
    have t2 : (a0 * e1 ^ 2).coeff α = 0 := by
      have := hce (uVar 0) 0 2; simpa [a0] using this
    have t3 : (a0 * e1).coeff α = 0 := by
      have := hce (uVar 0) 0 1; simpa [a0] using this
    have t4 : (e0 ^ 2 * a1).coeff α = 0 := by
      have := hce (uVar 1) 2 0; simpa [a1, mul_comm] using this
    have t5 : (e0 ^ 2 * e1 ^ 2).coeff α = 0 := by
      have := hce 1 2 2; simpa using this
    have t6 : (e0 ^ 2 * e1).coeff α = 0 := by
      have := hce 1 2 1; simpa using this
    have t7 : (e0 * a1).coeff α = 0 := by
      have := hce (uVar 1) 1 0; simpa [a1, mul_comm] using this
    have t8 : (e0 * e1 ^ 2).coeff α = 0 := by
      have := hce 1 1 2; simpa using this
    have t9 : (e0 * e1).coeff α = 1 := by
      have := hce 1 1 1; simpa using this
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9]
    simp
  · -- By uniqueness in Theorem 4, `g` equals the explicit decomposition with `g (e₀ + e₁) = 0`!
    intro g hgml hC_eq
    let g0 : (Fin 2 →₀ ℕ) →₀ MvPolynomial (Fin 2) (ZMod 2) :=
      Finsupp.single 0 f +
      Finsupp.single (Finsupp.single 0 1) (MvPolynomial.X 1) +
      Finsupp.single (Finsupp.single 1 1) (MvPolynomial.X 0)
    have hg0_ml : ∀ γ, IsMultilinear (g0 γ) := by
      intro γ
      simp only [g0, Finsupp.add_apply]
      refine isMultilinear_add (isMultilinear_add ?_ ?_) ?_
      · rw [Finsupp.single_apply]; split_ifs
        · exact hml_f
        · exact isMultilinear_zero
      · rw [Finsupp.single_apply]; split_ifs
        · simpa [xSubset] using isMultilinear_xSubset ({1} : Finset (Fin 2))
        · exact isMultilinear_zero
      · rw [Finsupp.single_apply]; split_ifs
        · simpa [xSubset] using isMultilinear_xSubset ({0} : Finset (Fin 2))
        · exact isMultilinear_zero
    have hg0_eq : C = g0.sum (fun γ p => p * uPow γ) := by
      dsimp only [g0]
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
      have hu0 : uPow (0 : Fin 2 →₀ ℕ) = 1 := by simp [uPow]
      have hu_e0 : uPow (Finsupp.single (0 : Fin 2) 1) = uVar 0 := by
        simp [uPow, Fin.prod_univ_two]
      have hu_e1 : uPow (Finsupp.single (1 : Fin 2) 1) = uVar 1 := by
        simp [uPow, Fin.prod_univ_two]
      rw [hu0, hu_e0, hu_e1, mul_one]
      exact hC_expand
    obtain ⟨g_uniq, _, huniq⟩ := ibool_adic_decomposition_exists_unique C
    have hEq : g = g0 := (huniq g ⟨hgml, hC_eq⟩).trans (huniq g0 ⟨hg0_ml, hg0_eq⟩).symm
    rw [hEq]
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro h; have := congrFun (congrArg DFunLike.coe h) 1; simp at this
    have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := by
      intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    simp only [g0, Finsupp.add_apply, Finsupp.single_apply, hne0, hne1, hne2, ↓reduceIte, add_zero]

/-- **`[WALL 2E-2]` Astra's Theorem 6 Jet-Cutoff Blindness Wall:**
For ANY `n ≥ 1`, ANY fixed jet-order cutoff `k ≥ 1`, and ANY polynomial `f ∈ 𝔽₂[X₁, …, Xₙ]`,
let `C := f² + u₀^{2k+1}`. Then:
1. At EVERY Boolean corner `b ∈ 𝔽₂^n` and EVERY multi-index `α` of total order `∑_i α_i < k`,
   `(D^{(α)} C)(b) = (D^{(α)} (f²))(b)` (100% identical jets modulo `⟨ε⟩^k`!);
2. Yet `D^{(e₀)} C = u₀^{2k} ≠ 0`, so `C` is NOT a square (`∀ h, C ≠ h²`)! -/
theorem thm6_jet_cutoff_blindness_wall {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (f : MvPolynomial (Fin n) (ZMod 2)) :
    let i0 : Fin n := ⟨0, hn⟩
    let C : MvPolynomial (Fin n) (ZMod 2) := f ^ 2 + uVar i0 ^ (2 * k + 1)
    (∀ (b : Fin n → ZMod 2) (α : Fin n →₀ ℕ), (∑ i : Fin n, α i) < k →
      MvPolynomial.eval b (hasseDeriv α C) = MvPolynomial.eval b (hasseDeriv α (f ^ 2))) ∧
    hasseDeriv (Finsupp.single i0 1) C = uVar i0 ^ (2 * k) ∧
    hasseDeriv (Finsupp.single i0 1) C ≠ 0 ∧
    (∀ h : MvPolynomial (Fin n) (ZMod 2), C ≠ h ^ 2) := by
  intro i0 C
  have hu_pow_eq : ∀ m : ℕ, uVar i0 ^ m = uPow (Finsupp.single i0 m) := by
    intro m
    unfold uPow
    have hterm : ∀ j : Fin n, uVar j ^ ((Finsupp.single i0 m : Fin n →₀ ℕ) j) =
        if j = i0 then uVar i0 ^ m else 1 := by
      intro j
      by_cases h : j = i0
      · subst h; simp
      · simp [h, Finsupp.single_eq_of_ne h]
    rw [Finset.prod_congr rfl fun j _ => hterm j]
    simp
  -- Part 1: identical jets at every Boolean corner for all `∑ α < k`.
  have h1 : ∀ (b : Fin n → ZMod 2) (α : Fin n →₀ ℕ), (∑ i : Fin n, α i) < k →
      MvPolynomial.eval b (hasseDeriv α C) = MvPolynomial.eval b (hasseDeriv α (f ^ 2)) := by
    intro b α hα
    dsimp only [C]
    rw [hasseDeriv_add, map_add]
    have hzero : MvPolynomial.eval b (hasseDeriv α (uVar i0 ^ (2 * k + 1))) = 0 := by
      rw [← coeff_evalTaylor, map_pow, evalTaylor_uVar, hu_pow_eq]
      by_contra hnz
      have hmem := MvPolynomial.mem_support_iff.mpr hnz
      have hge := uPow_support_ge (Finsupp.single i0 (2 * k + 1)) α hmem i0
      simp only [Finsupp.single_eq_same] at hge
      have hle_sum : α i0 ≤ ∑ i : Fin n, α i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ i0)
      omega
    rw [hzero, add_zero]
  -- Part 2: `D^{(e₀)} C = u₀^{2k}`.
  have h2 : hasseDeriv (Finsupp.single i0 1) C = uVar i0 ^ (2 * k) := by
    dsimp only [C]
    have hsq0 : hasseDeriv (Finsupp.single i0 1) (f ^ 2) = 0 := by
      have h := hasseDeriv_pow_two_pow_eq_zero_of_odd f (r := 1) (le_refl 1)
        (Finsupp.single i0 1) ⟨i0, by simp⟩
      simpa using h
    rw [hasseDeriv_add, hsq0, zero_add]
    have hsplit : uVar i0 ^ (2 * k + 1) = (uVar i0 ^ k) ^ 2 * uVar i0 := by ring
    rw [hsplit]
    unfold hasseDeriv
    rw [map_mul, map_pow]
    set Q := taylorMap n (uVar i0 ^ k)
    have ht_u : taylorMap n (uVar i0) =
        MvPolynomial.C (uVar i0) + MvPolynomial.X i0 ^ 2 + MvPolynomial.X i0 := by
      unfold uVar taylorMap
      simp only [map_add, map_pow, MvPolynomial.eval₂Hom_X']
      have hsq := char2_add_pow_two_pow 1 (MvPolynomial.C (MvPolynomial.X (R := ZMod 2) i0))
        (MvPolynomial.X i0)
      rw [pow_one] at hsq
      rw [hsq, ← map_pow]; ring
    rw [ht_u, mul_add, mul_add, mvCoeff_add, mvCoeff_add]
    have hQ2_even : ∀ α : Fin n →₀ ℕ, ¬ (2 ∣ α i0) → (Q ^ 2).coeff α = 0 := by
      intro α hodd
      have h := hasseDeriv_pow_two_pow_eq_zero_of_odd (uVar i0 ^ k) (r := 1) (le_refl 1) α ⟨i0, hodd⟩
      simpa [hasseDeriv, Q, map_pow] using h
    have hc_a : (Q ^ 2 * MvPolynomial.C (uVar i0)).coeff (Finsupp.single i0 1) = 0 := by
      rw [mul_comm, MvPolynomial.coeff_C_mul, hQ2_even (Finsupp.single i0 1) (by simp), mul_zero]
    have hc_b : (Q ^ 2 * MvPolynomial.X i0 ^ 2).coeff (Finsupp.single i0 1) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.coeff_monomial_mul']
      have hnl : ¬ (Finsupp.single i0 2 ≤ (Finsupp.single i0 1 : Fin n →₀ ℕ)) := by
        intro h; have := h i0; simp at this
      simp [hnl]
    have hc_c : (Q ^ 2 * MvPolynomial.X i0).coeff (Finsupp.single i0 1) = uVar i0 ^ (2 * k) := by
      rw [MvPolynomial.X, mul_comm, MvPolynomial.coeff_monomial_mul']
      simp only [le_refl, ↓reduceIte, tsub_self, one_mul]
      have h0 : (Q ^ 2).coeff 0 = (uVar i0 ^ k) ^ 2 := by
        dsimp only [Q]
        rw [← map_pow]
        exact hasseDeriv_zero ((uVar i0 ^ k) ^ 2)
      rw [h0]; ring
    rw [hc_a, hc_b, hc_c, zero_add, zero_add]
  -- Part 3: `u₀^{2k} ≠ 0` by Theorem 4 leading coefficient `1 ≠ 0`!
  have h3 : hasseDeriv (Finsupp.single i0 1) C ≠ 0 := by
    rw [h2, hu_pow_eq]
    intro h0
    have hlead := (xSubset_mul_uPow_leading (∅ : Finset (Fin n)) (Finsupp.single i0 (2 * k))).2
    simp only [xSubset, Finset.prod_empty, one_mul, h0] at hlead
    exact zero_ne_one hlead
  -- Part 4: therefore `C ≠ h ^ 2` for every `h`!
  have h4 : ∀ h : MvPolynomial (Fin n) (ZMod 2), C ≠ h ^ 2 := by
    intro h hEq
    apply h3
    rw [hEq]
    have hz := hasseDeriv_pow_two_pow_eq_zero_of_odd h (r := 1) (le_refl 1)
      (Finsupp.single i0 1) ⟨i0, by simp⟩
    simpa using hz
  exact ⟨h1, h2, h3, h4⟩

end Section6WallsAndCounterexamples

end RhoFloor.Frontier.Track5
