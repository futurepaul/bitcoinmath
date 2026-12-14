import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Track 40 Core: Integer Backward-Expansion DP and Universal Bent Slack-4 Rigidity at `(n = 8, d ≥ 3, m = 4)`

Self-contained, pure-Mathlib4 Lean 4 core establishing:

1. **Boolean Functions, Polar Rank, Exact Bent Weyl-Squaring, `MCCircuit`, and Full 16-Gate `B2Circuit`:**
   - Standard `Vec n`, `BFun n`, `IsAffine`, `IsQuad`, `polarMat`, `wedgeMat`, `quadRank`, `chi`, `biasSum`.
   - `biasSum_sq_mul_two_pow_quadRank_le` (Weyl-squaring bound) and exact full-rank bent equality
     `biasSum_sq_eq_of_full_quadRank` (`IsQuad f → quadRank f = n → biasSum f ^ 2 = 2^n`).
   - `MCCircuit`, `HasDepth1QMC`, `hasDepth1QMC_iff_polarMat_span`, and full 16-gate `B2Circuit` with
     size-preserving nonlinear translations `b2Circuit_to_mcCircuit` and `mcCircuit_to_b2Circuit` (for `0 < n`).
2. **Elementary Fourier-Collapse Laws over `𝔽₂`:**
   - `deg2_product_polar_rank_le_2`, `nested_depth2_all_variants`, `strict_bias_colliding_rank_le_2`,
     `exists_affine_strict_bias_on_halfspace`, `bent_product_strict_bias`.
3. **Helper-Terminal Scan & Integer Backward-Expansion DP (`dp`):**
   - Clean rank-jump partition of any `MCCircuit` into `d` linearly independent terminals and `h = g - d`
     helpers with `W_k = V ⊔ span{H_{<k}} ⊔ span{q_{<k}}`.
   - 4-line integer DP `dp` upper-bounding the L1 character expansion of `q_i` and `q_i + q_j` into `W`.
   - Exact pure-kernel classification of all `1 × 2 × 5 × 15 = 150` canonical `h = 4` helper topologies
     under `(t1, t2)` triangles (`h4_m4_non_surviving_noTriangle`, `h4_m4_dim2_allTriCosetsDepth1`).
4. **Universal Bent Slack-4 Rigidity at `(n = 8, d ≥ 3, m = 4)`:**
   - `bent8_mc_ge_d_add_4`: `d + 4 ≤ C.mcSize` for any `d ≥ 3` bent quadratic map `F : Fin d → BFun 8`.
   - `bent8_slack4_rigidity`: `C.mcSize ≤ d + 4 → HasDepth1QMC F (d + 4)`.
   - `bent8_slack4_b2_rigidity`: `C.nlCount ≤ d + 4 → HasDepth1QMC F (d + 4)` for full 16-gate `B₂` circuits.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track40Core

open scoped BigOperators Matrix

/-! ## Section 1: Boolean Functions, Polar Rank, Weyl-Squaring, `MCCircuit`, and `B2Circuit` -/

abbrev Vec (n : ℕ) := Fin n → ZMod 2
abbrev BFun (n : ℕ) := Vec n → ZMod 2

/-- Discrete directional derivative over `𝔽₂`. -/
def f2Deriv {n : ℕ} (a : Vec n) (f : BFun n) : BFun n :=
  fun x => f (x + a) + f x

/-- Constant + linear functions `c + u ⬝ᵥ x`. -/
def IsAffine {n : ℕ} (f : BFun n) : Prop :=
  ∃ (c : ZMod 2) (u : Vec n), ∀ x, f x = c + dotProduct u x

/-- Semantic degree `≤ 2`: vanishing of all third directional derivatives. -/
def IsQuad {n : ℕ} (f : BFun n) : Prop :=
  ∀ a b c : Vec n, f2Deriv a (f2Deriv b (f2Deriv c f)) = 0

/-- Alternating polar form `B_f(x, y) = f(x + y) + f(x) + f(y) + f(0)`. -/
def polarForm {n : ℕ} (f : BFun n) (x y : Vec n) : ZMod 2 :=
  f (x + y) + f x + f y + f 0

/-- Alternating polar matrix `M_f(i, j) = polarForm f e_i e_j`. -/
def polarMat {n : ℕ} (f : BFun n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => polarForm f (Pi.single i 1) (Pi.single j 1)

/-- Rank-2 alternating wedge matrix `(u ∧ v)_{i,j} = u_i v_j + v_i u_j`. -/
def wedgeMat {n : ℕ} (u v : Vec n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => u i * v j + v i * u j

/-- Polar rank of a Boolean function (rank of its alternating polar matrix over `𝔽₂`). -/
noncomputable def quadRank {n : ℕ} (f : BFun n) : ℕ :=
  (polarMat f).rank

/-- Signed character `χ(0) = 1, χ(1) = -1` in `ℤ`. -/
def chi (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- Unnormalized Walsh/bias sum `S(f) = ∑_x χ(f x) ∈ ℤ`. -/
def biasSum {n : ℕ} (f : BFun n) : ℤ :=
  ∑ x : Vec n, chi (f x)

/-- Linear combination of `m` Boolean functions with coefficient mask `c : Fin m → ZMod 2`. -/
def linComb {n m : ℕ} (c : Fin m → ZMod 2) (F : Fin m → BFun n) : BFun n :=
  ∑ j : Fin m, c j • F j

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl
lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl
lemma zmod2_neg (a : ZMod 2) : -a = a := by fin_cases a <;> rfl
lemma zmod2_sub (a b : ZMod 2) : a - b = a + b := by rw [sub_eq_add_neg, zmod2_neg]

lemma vec_add_self {n : ℕ} (x : Vec n) : x + x = 0 := by ext i; exact zmod2_add_self (x i)
lemma bfun_add_self {n : ℕ} (f : BFun n) : f + f = 0 := by ext x; exact zmod2_add_self (f x)
lemma bfun_mul_self {n : ℕ} (f : BFun n) : f * f = f := by ext x; exact zmod2_mul_self (f x)

lemma chi_zero : chi 0 = 1 := rfl
lemma chi_one : chi 1 = -1 := by decide
lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by fin_cases a <;> fin_cases b <;> decide
lemma chi_sq (a : ZMod 2) : chi a * chi a = 1 := by fin_cases a <;> decide
lemma abs_chi (a : ZMod 2) : |chi a| = 1 := by fin_cases a <;> decide

lemma two_mul_chi_mul (a b : ZMod 2) :
    2 * chi (a * b) = 1 + chi a + chi b - chi (a + b) := by
  fin_cases a <;> fin_cases b <;> decide

lemma polarForm_zero_left {n : ℕ} (f : BFun n) (y : Vec n) : polarForm f 0 y = 0 := by
  unfold polarForm; rw [zero_add]
  calc f y + f 0 + f y + f 0 = (f y + f y) + (f 0 + f 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_zero_right {n : ℕ} (f : BFun n) (x : Vec n) : polarForm f x 0 = 0 := by
  unfold polarForm; rw [add_zero]
  calc f x + f x + f 0 + f 0 = (f x + f x) + (f 0 + f 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_self {n : ℕ} (f : BFun n) (x : Vec n) : polarForm f x x = 0 := by
  simp only [polarForm, vec_add_self]
  calc f 0 + f x + f x + f 0 = (f 0 + f 0) + (f x + f x) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_symm {n : ℕ} (f : BFun n) (x y : Vec n) : polarForm f x y = polarForm f y x := by
  simp only [polarForm, add_comm x y]; ring

lemma polarForm_add_fun {n : ℕ} (f g : BFun n) (x y : Vec n) :
    polarForm (f + g) x y = polarForm f x y + polarForm g x y := by
  simp only [polarForm, Pi.add_apply]; ring

lemma polarForm_smul_fun {n : ℕ} (c : ZMod 2) (f : BFun n) (x y : Vec n) :
    polarForm (c • f) x y = c * polarForm f x y := by
  simp only [polarForm, Pi.smul_apply, smul_eq_mul]; ring

lemma polarMat_add {n : ℕ} (f g : BFun n) : polarMat (f + g) = polarMat f + polarMat g := by
  ext i j; exact polarForm_add_fun f g _ _

lemma polarMat_smul {n : ℕ} (c : ZMod 2) (f : BFun n) : polarMat (c • f) = c • polarMat f := by
  ext i j; exact polarForm_smul_fun c f _ _

lemma polarMat_zero {n : ℕ} : polarMat (0 : BFun n) = 0 := by
  ext i j; simp [polarMat, polarForm]

lemma polarMat_diag {n : ℕ} (f : BFun n) (i : Fin n) : polarMat f i i = 0 :=
  polarForm_self f (Pi.single i 1)

lemma polarMat_transpose {n : ℕ} (f : BFun n) : (polarMat f)ᵀ = polarMat f := by
  ext i j; exact polarForm_symm f _ _

lemma matrix_rank_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  simp only [Matrix.rank]
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

lemma quadRank_add_le {n : ℕ} (f g : BFun n) : quadRank (f + g) ≤ quadRank f + quadRank g := by
  unfold quadRank; rw [polarMat_add]; exact matrix_rank_add_le _ _

lemma quadRank_smul_le {n : ℕ} (c : ZMod 2) (f : BFun n) : quadRank (c • f) ≤ quadRank f := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [quadRank, polarMat_zero]
  · simp [quadRank]

lemma isQuad_add {n : ℕ} {f g : BFun n} (hf : IsQuad f) (hg : IsQuad g) : IsQuad (f + g) := by
  intro a b c; ext x
  have h1 := congr_fun (hf a b c) x
  have h2 := congr_fun (hg a b c) x
  simp only [f2Deriv, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
  calc (f (x + a + b + c) + g (x + a + b + c) + (f (x + a + b) + g (x + a + b)) +
        (f (x + a + c) + g (x + a + c) + (f (x + a) + g (x + a))) +
        (f (x + b + c) + g (x + b + c) + (f (x + b) + g (x + b)) +
         (f (x + c) + g (x + c) + (f x + g x))))
      = (f (x + a + b + c) + f (x + a + b) + (f (x + a + c) + f (x + a)) +
         (f (x + b + c) + f (x + b) + (f (x + c) + f x))) +
        (g (x + a + b + c) + g (x + a + b) + (g (x + a + c) + g (x + a)) +
         (g (x + b + c) + g (x + b) + (g (x + c) + g x))) := by ring
    _ = 0 := by rw [h1, h2, add_zero]

lemma isQuad_smul {n : ℕ} (c : ZMod 2) {f : BFun n} (hf : IsQuad f) : IsQuad (c • f) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · rw [zero_smul]; intro a b c'; ext x; simp [f2Deriv]
  · rw [one_smul]; exact hf

lemma isQuad_zero {n : ℕ} : IsQuad (0 : BFun n) := by
  intro a b c; ext x; simp [f2Deriv]

lemma isQuad_const {n : ℕ} (c : ZMod 2) : IsQuad (fun _ : Vec n => c) := by
  intro a b d; ext x; simp [f2Deriv, zmod2_add_self]

lemma isQuad_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BFun n)
    (hf : ∀ i ∈ s, IsQuad (f i)) : IsQuad (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuad_zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isQuad_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isQuad_of_isAffine {n : ℕ} {f : BFun n} (hf : IsAffine f) : IsQuad f := by
  rcases hf with ⟨c₀, u, h⟩
  intro a b c; ext x
  simp only [f2Deriv, Pi.zero_apply, h, dotProduct_add]
  have hz : ∀ t : ZMod 2, t + t = 0 := zmod2_add_self
  have : c₀ + (u ⬝ᵥ x + u ⬝ᵥ a + u ⬝ᵥ b + u ⬝ᵥ c) + (c₀ + (u ⬝ᵥ x + u ⬝ᵥ a + u ⬝ᵥ b)) +
      (c₀ + (u ⬝ᵥ x + u ⬝ᵥ a + u ⬝ᵥ c) + (c₀ + (u ⬝ᵥ x + u ⬝ᵥ a))) +
      (c₀ + (u ⬝ᵥ x + u ⬝ᵥ b + u ⬝ᵥ c) + (c₀ + (u ⬝ᵥ x + u ⬝ᵥ b)) +
       (c₀ + (u ⬝ᵥ x + u ⬝ᵥ c) + (c₀ + u ⬝ᵥ x))) =
      ((c₀ + c₀) + (c₀ + c₀)) + ((c₀ + c₀) + (c₀ + c₀)) +
      (((u ⬝ᵥ x + u ⬝ᵥ x) + (u ⬝ᵥ x + u ⬝ᵥ x)) + ((u ⬝ᵥ x + u ⬝ᵥ x) + (u ⬝ᵥ x + u ⬝ᵥ x))) +
      ((u ⬝ᵥ a + u ⬝ᵥ a) + (u ⬝ᵥ a + u ⬝ᵥ a)) +
      ((u ⬝ᵥ b + u ⬝ᵥ b) + (u ⬝ᵥ b + u ⬝ᵥ b)) +
      ((u ⬝ᵥ c + u ⬝ᵥ c) + (u ⬝ᵥ c + u ⬝ᵥ c)) := by ring
  rw [this]; simp only [hz]

lemma isAffine_add {n : ℕ} {f g : BFun n} (hf : IsAffine f) (hg : IsAffine g) : IsAffine (f + g) := by
  rcases hf with ⟨c₁, u₁, h₁⟩; rcases hg with ⟨c₂, u₂, h₂⟩
  exact ⟨c₁ + c₂, u₁ + u₂, fun x => by simp only [Pi.add_apply, h₁, h₂, add_dotProduct]; ring⟩

lemma isAffine_smul {n : ℕ} (c : ZMod 2) {f : BFun n} (hf : IsAffine f) : IsAffine (c • f) := by
  rcases hf with ⟨c₀, u, h⟩
  exact ⟨c * c₀, c • u, fun x => by simp only [Pi.smul_apply, smul_eq_mul, h, smul_dotProduct]; ring⟩

lemma isAffine_const {n : ℕ} (c : ZMod 2) : IsAffine (fun _ : Vec n => c) :=
  ⟨c, 0, fun x => by simp⟩

lemma isAffine_mul_isQuad {n : ℕ} {L R : BFun n} (hL : IsAffine L) (hR : IsAffine R) :
    IsQuad (L * R) := by
  rcases hL with ⟨c₁, u₁, h₁⟩; rcases hR with ⟨c₂, u₂, h₂⟩
  intro a b c; ext x
  simp only [f2Deriv, Pi.mul_apply, Pi.zero_apply, h₁, h₂, dotProduct_add]
  have h2 : (2 : ZMod 2) = 0 := rfl
  set p0 := c₁ + u₁ ⬝ᵥ x; set pa := u₁ ⬝ᵥ a; set pb := u₁ ⬝ᵥ b; set pc := u₁ ⬝ᵥ c
  set q0 := c₂ + u₂ ⬝ᵥ x; set qa := u₂ ⬝ᵥ a; set qb := u₂ ⬝ᵥ b; set qc := u₂ ⬝ᵥ c
  have hL1 : c₁ + (u₁ ⬝ᵥ x + u₁ ⬝ᵥ a + u₁ ⬝ᵥ b + u₁ ⬝ᵥ c) = p0 + pa + pb + pc := by ring
  have hL2 : c₁ + (u₁ ⬝ᵥ x + u₁ ⬝ᵥ a + u₁ ⬝ᵥ b) = p0 + pa + pb := by ring
  have hL3 : c₁ + (u₁ ⬝ᵥ x + u₁ ⬝ᵥ a + u₁ ⬝ᵥ c) = p0 + pa + pc := by ring
  have hL4 : c₁ + (u₁ ⬝ᵥ x + u₁ ⬝ᵥ a) = p0 + pa := by ring
  have hL5 : c₁ + (u₁ ⬝ᵥ x + u₁ ⬝ᵥ b + u₁ ⬝ᵥ c) = p0 + pb + pc := by ring
  have hL6 : c₁ + (u₁ ⬝ᵥ x + u₁ ⬝ᵥ b) = p0 + pb := by ring
  have hL7 : c₁ + (u₁ ⬝ᵥ x + u₁ ⬝ᵥ c) = p0 + pc := by ring
  have hR1 : c₂ + (u₂ ⬝ᵥ x + u₂ ⬝ᵥ a + u₂ ⬝ᵥ b + u₂ ⬝ᵥ c) = q0 + qa + qb + qc := by ring
  have hR2 : c₂ + (u₂ ⬝ᵥ x + u₂ ⬝ᵥ a + u₂ ⬝ᵥ b) = q0 + qa + qb := by ring
  have hR3 : c₂ + (u₂ ⬝ᵥ x + u₂ ⬝ᵥ a + u₂ ⬝ᵥ c) = q0 + qa + qc := by ring
  have hR4 : c₂ + (u₂ ⬝ᵥ x + u₂ ⬝ᵥ a) = q0 + qa := by ring
  have hR5 : c₂ + (u₂ ⬝ᵥ x + u₂ ⬝ᵥ b + u₂ ⬝ᵥ c) = q0 + qb + qc := by ring
  have hR6 : c₂ + (u₂ ⬝ᵥ x + u₂ ⬝ᵥ b) = q0 + qb := by ring
  have hR7 : c₂ + (u₂ ⬝ᵥ x + u₂ ⬝ᵥ c) = q0 + qc := by ring
  rw [hL1, hL2, hL3, hL4, hL5, hL6, hL7, hR1, hR2, hR3, hR4, hR5, hR6, hR7]
  have key : ∀ (A B C D E F G H : ZMod 2),
      (A + B + C + D) * (E + F + G + H) + (A + B + C) * (E + F + G) +
      ((A + B + D) * (E + F + H) + (A + B) * (E + F)) +
      ((A + C + D) * (E + G + H) + (A + C) * (E + G) +
       ((A + D) * (E + H) + A * E)) = 0 := by
    intro A B C D E F G H
    have t : (A + B + C + D) * (E + F + G + H) + (A + B + C) * (E + F + G) +
        ((A + B + D) * (E + F + H) + (A + B) * (E + F)) +
        ((A + C + D) * (E + G + H) + (A + C) * (E + G) +
         ((A + D) * (E + H) + A * E)) =
        2 * (4 * A * E + 2 * A * F + 2 * A * G + 2 * A * H +
             2 * B * E + 2 * B * F + B * G + B * H +
             2 * C * E + C * F + 2 * C * G + C * H +
             2 * D * E + D * F + D * G + 2 * D * H) := by ring
    rw [t, h2, zero_mul]
  exact key p0 pa pb pc q0 qa qb qc

lemma polarMat_aff_mul {n : ℕ} (c₁ c₂ : ZMod 2) (u₁ u₂ : Vec n) :
    polarMat (fun x => (c₁ + dotProduct u₁ x) * (c₂ + dotProduct u₂ x)) = wedgeMat u₁ u₂ := by
  ext i j
  simp only [polarMat, polarForm, wedgeMat, dotProduct_add, dotProduct_single, dotProduct_zero,
    mul_one, add_zero]
  have h2 : (2 : ZMod 2) = 0 := rfl
  have key : ∀ (a b p q r s : ZMod 2),
      (a + (p + q)) * (b + (r + s)) + (a + p) * (b + r) + (a + q) * (b + s) + a * b =
      p * s + q * r := by
    intro a b p q r s
    have t : (a + (p + q)) * (b + (r + s)) + (a + p) * (b + r) + (a + q) * (b + s) + a * b =
        (p * s + q * r) + 2 * (2 * a * b + a * r + a * s + p * b + q * b + p * r + q * s) := by ring
    rw [t, h2, zero_mul, add_zero]
  simpa [mul_comm] using key c₁ c₂ (u₁ i) (u₁ j) (u₂ i) (u₂ j)

lemma polarForm_add_left {n : ℕ} {f : BFun n} (hf : IsQuad f) (x y z : Vec n) :
    polarForm f (x + y) z = polarForm f x z + polarForm f y z := by
  have h := congr_fun (hf x y z) 0
  simp only [f2Deriv, Pi.zero_apply, zero_add] at h
  have h2 : (2 : ZMod 2) = 0 := rfl
  have heq : polarForm f (x + y) z + (polarForm f x z + polarForm f y z) =
      (f (x + y + z) + f (x + y) + (f (x + z) + f x) + (f (y + z) + f y + (f z + f 0))) +
      2 * (f z + f 0) := by unfold polarForm; ring
  rw [h, h2, zero_mul, add_zero] at heq
  calc polarForm f (x + y) z
      = polarForm f (x + y) z + (polarForm f x z + polarForm f y z) +
          (polarForm f x z + polarForm f y z) := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = polarForm f x z + polarForm f y z := by rw [heq, zero_add]

lemma polarForm_add_right {n : ℕ} {f : BFun n} (hf : IsQuad f) (x y z : Vec n) :
    polarForm f x (y + z) = polarForm f x y + polarForm f x z := by
  rw [polarForm_symm, polarForm_add_left hf, polarForm_symm f y x, polarForm_symm f z x]

lemma polarForm_smul_left {n : ℕ} {f : BFun n} (c : ZMod 2) (x y : Vec n) :
    polarForm f (c • x) y = c * polarForm f x y := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [polarForm_zero_left]
  · simp

lemma polarForm_smul_right {n : ℕ} {f : BFun n} (c : ZMod 2) (x y : Vec n) :
    polarForm f x (c • y) = c * polarForm f x y := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [polarForm_zero_right]
  · simp

lemma vec_eq_sum_single {n : ℕ} (x : Vec n) :
    x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

lemma polarForm_sum_left {n : ℕ} {f : BFun n} (hf : IsQuad f) {ι : Type*} (s : Finset ι)
    (v : ι → Vec n) (y : Vec n) :
    polarForm f (∑ i ∈ s, v i) y = ∑ i ∈ s, polarForm f (v i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polarForm_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, polarForm_add_left hf, ih, Finset.sum_insert ha]

lemma polarForm_sum_right {n : ℕ} {f : BFun n} (hf : IsQuad f) {ι : Type*} (s : Finset ι)
    (x : Vec n) (v : ι → Vec n) :
    polarForm f x (∑ i ∈ s, v i) = ∑ i ∈ s, polarForm f x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polarForm_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, polarForm_add_right hf, ih, Finset.sum_insert ha]

lemma polarForm_eq_dotProduct_polarMat {n : ℕ} {f : BFun n} (hf : IsQuad f) (x y : Vec n) :
    polarForm f x y = dotProduct x ((polarMat f).mulVec y) := by
  conv_lhs => rw [vec_eq_sum_single x, vec_eq_sum_single y]
  rw [polarForm_sum_left hf]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polarForm_smul_left, polarForm_sum_right hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polarForm_smul_right]; unfold polarMat; ring

lemma isAffine_iff_isQuad_polarMat_zero {n : ℕ} (f : BFun n) :
    IsAffine f ↔ IsQuad f ∧ polarMat f = 0 := by
  constructor
  · intro hf
    refine ⟨isQuad_of_isAffine hf, ?_⟩
    rcases hf with ⟨c, u, h⟩
    ext i j
    simp only [polarMat, polarForm, Matrix.zero_apply, h, dotProduct_add, dotProduct_zero, add_zero]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have t : c + (u ⬝ᵥ Pi.single i 1 + u ⬝ᵥ Pi.single j 1) + (c + u ⬝ᵥ Pi.single i 1) +
        (c + u ⬝ᵥ Pi.single j 1) + c =
        2 * (2 * c + u ⬝ᵥ Pi.single i 1 + u ⬝ᵥ Pi.single j 1) := by ring
    rw [t, h2, zero_mul]
  · rintro ⟨hq, hM⟩
    refine ⟨f 0, fun i => f (Pi.single i 1) + f 0, fun x => ?_⟩
    have hadd : ∀ a b : Vec n, f (a + b) + f 0 = (f a + f 0) + (f b + f 0) := by
      intro a b
      have hp := polarForm_eq_dotProduct_polarMat hq a b
      rw [hM, Matrix.zero_mulVec, dotProduct_zero] at hp
      unfold polarForm at hp
      calc f (a + b) + f 0
          = (f (a + b) + f a + f b + f 0) + (f a + f 0) + (f b + f 0) := by
            have : (f (a + b) + f a + f b + f 0) + (f a + f 0) + (f b + f 0) =
                (f (a + b) + f 0) + (f a + f a) + (f b + f b) + (f 0 + f 0) := by ring
            rw [this, zmod2_add_self, zmod2_add_self, zmod2_add_self, add_zero, add_zero, add_zero]
        _ = (f a + f 0) + (f b + f 0) := by rw [hp, zero_add]
    have hsum : ∀ {ι : Type} (s : Finset ι) (v : ι → Vec n),
        f (∑ i ∈ s, v i) + f 0 = ∑ i ∈ s, (f (v i) + f 0) := by
      classical
      intro ι s v
      induction s using Finset.induction_on with
      | empty => simp [zmod2_add_self]
      | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
    have hx := hsum Finset.univ (fun i : Fin n => x i • Pi.single i (1 : ZMod 2))
    rw [← vec_eq_sum_single x] at hx
    have hterm : ∀ i : Fin n, f (x i • Pi.single i 1) + f 0 = (f (Pi.single i 1) + f 0) * x i := by
      intro i
      rcases zmod2_eq_zero_or_one (x i) with h0 | h1
      · simp [h0, zmod2_add_self]
      · simp [h1]
    simp_rw [hterm] at hx
    calc f x = (f x + f 0) + f 0 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = (∑ i : Fin n, (f (Pi.single i 1) + f 0) * x i) + f 0 := by rw [hx]
      _ = f 0 + dotProduct (fun i => f (Pi.single i 1) + f 0) x := by unfold dotProduct; ring

lemma matrix_rank_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M.rank = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    ext i j
    have hv : M.mulVec (Pi.single j 1) ∈ LinearMap.range M.mulVecLin :=
      LinearMap.mem_range_self _ (Pi.single j 1)
    rw [hbot, Submodule.mem_bot] at hv
    have := congr_fun hv i
    simpa [Matrix.mulVec_single] using this
  · rintro rfl
    have hbot : LinearMap.range (0 : Matrix (Fin n) (Fin n) (ZMod 2)).mulVecLin = ⊥ := by
      ext y; simp
    exact Submodule.finrank_eq_zero.mpr hbot

lemma wedgeMat_rank_le_two {n : ℕ} (u v : Vec n) : (wedgeMat u v).rank ≤ 2 := by
  unfold Matrix.rank
  have hle : LinearMap.range (wedgeMat u v).mulVecLin ≤ Submodule.span (ZMod 2) {u, v} := by
    rintro y ⟨x, rfl⟩
    have hy : (wedgeMat u v).mulVec x = (dotProduct v x) • u + (dotProduct u x) • v := by
      ext i
      simp only [Matrix.mulVec, wedgeMat, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    change (wedgeMat u v).mulVec x ∈ Submodule.span (ZMod 2) {u, v}
    rw [hy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set (Vec n))) ≤ 2 := by
    have hsp : Submodule.span (ZMod 2) ({u, v} : Set (Vec n)) =
        Submodule.span (ZMod 2) (Set.range ![u, v]) := by
      congr 1; ext w; simp [Set.range, Fin.exists_fin_two, eq_comm]
    rw [hsp]
    have hcard : (Set.range ![u, v]).toFinset.card ≤ 2 := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    exact (finrank_span_le_card (Set.range ![u, v])).trans hcard
  exact h1.trans h2

/-- Symplectic rank-2 peeling of any nonzero alternating matrix over `𝔽₂`. -/
lemma alternating_peel {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdiag : ∀ i, M i i = 0) (hsym : Mᵀ = M) (hne : M ≠ 0) :
    ∃ u v : Vec n, (∀ i, (M + wedgeMat u v) i i = 0) ∧ (M + wedgeMat u v)ᵀ = M + wedgeMat u v ∧
      M.rank = (M + wedgeMat u v).rank + 2 := by
  have hex : ∃ i j : Fin n, M i j = 1 := by
    by_contra hall; push Not at hall
    apply hne; ext i j
    rcases zmod2_eq_zero_or_one (M i j) with h0 | h1
    · exact h0
    · exact (hall i j h1).elim
  rcases hex with ⟨i₀, j₀, hij⟩
  let u : Vec n := fun k => M k i₀
  let v : Vec n := fun k => M k j₀
  have hu_i : u i₀ = 0 := hdiag i₀
  have hv_j : v j₀ = 0 := hdiag j₀
  have hv_i : v i₀ = 1 := hij
  have hu_j : u j₀ = 1 := by
    have h := congr_fun (congr_fun hsym j₀) i₀; simpa [u, Matrix.transpose_apply, hij] using h.symm
  let M' := M + wedgeMat u v
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro i
    change M i i + wedgeMat u v i i = 0
    simp only [wedgeMat, hdiag i, zero_add]
    rw [mul_comm (v i) (u i)]; exact zmod2_add_self _
  · ext i j
    have hs := congr_fun (congr_fun hsym i) j
    simp only [Matrix.transpose_apply, Matrix.add_apply, wedgeMat] at hs ⊢
    rw [hs]; ring
  · have hM'_i : ∀ x : Vec n, M'.mulVec x i₀ = 0 := by
      intro x
      have hsym_row : ∀ k : Fin n, M i₀ k = u k := fun k => by
        have := congr_fun (congr_fun hsym i₀) k; simpa [u, Matrix.transpose_apply] using this.symm
      rw [show M' = M + wedgeMat u v from rfl, Matrix.add_mulVec, Pi.add_apply]
      simp only [Matrix.mulVec, dotProduct, wedgeMat, hu_i, hv_i, zero_mul, zero_add, one_mul]
      simp_rw [hsym_row]; exact zmod2_add_self _
    have hM'_j : ∀ x : Vec n, M'.mulVec x j₀ = 0 := by
      intro x
      have hsym_row : ∀ k : Fin n, M j₀ k = v k := fun k => by
        have := congr_fun (congr_fun hsym j₀) k; simpa [v, Matrix.transpose_apply] using this.symm
      rw [show M' = M + wedgeMat u v from rfl, Matrix.add_mulVec, Pi.add_apply]
      simp only [Matrix.mulVec, dotProduct, wedgeMat, hu_j, hv_j, zero_mul, add_zero, one_mul]
      simp_rw [hsym_row]; exact zmod2_add_self _
    have hM_single_i : M.mulVec (Pi.single i₀ 1) = u := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, u]
    have hM_single_j : M.mulVec (Pi.single j₀ 1) = v := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, v]
    have hM'_mul : ∀ x : Vec n,
        M'.mulVec x = M.mulVec (x + (dotProduct v x) • Pi.single i₀ 1 + (dotProduct u x) • Pi.single j₀ 1) := by
      intro x
      rw [show M' = M + wedgeMat u v from rfl, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hM_single_i, hM_single_j]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, wedgeMat,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      congr 1; ext l; ring
    let S : Submodule (ZMod 2) (Vec n) := Submodule.span (ZMod 2) {u, v}
    have hrange_eq : LinearMap.range M.mulVecLin = LinearMap.range M'.mulVecLin ⊔ S := by
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        have hy : M.mulVec x = M'.mulVec x + ((dotProduct v x) • u + (dotProduct u x) • v) := by
          rw [hM'_mul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hM_single_i, hM_single_j]
          have h1 : ∀ a b : Vec n, a + b + b = a := fun a b => by rw [add_assoc, vec_add_self, add_zero]
          calc M.mulVec x = M.mulVec x + ((dotProduct v x) • u + (dotProduct u x) • v) +
                ((dotProduct v x) • u + (dotProduct u x) • v) := (h1 _ _).symm
            _ = _ := by abel
        rw [show M.mulVecLin x = M.mulVec x from rfl, hy]
        refine Submodule.add_mem_sup (LinearMap.mem_range_self _ x) ?_
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · refine sup_le ?_ ?_
        · rintro y ⟨x, rfl⟩
          refine ⟨x + (dotProduct v x) • Pi.single i₀ 1 + (dotProduct u x) • Pi.single j₀ 1, ?_⟩
          exact (hM'_mul x).symm
        · rw [Submodule.span_le]
          rintro y (rfl | rfl)
          · exact ⟨Pi.single i₀ 1, hM_single_i⟩
          · exact ⟨Pi.single j₀ 1, hM_single_j⟩
    have hdisj : LinearMap.range M'.mulVecLin ⊓ S = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨x, rfl⟩, hyS⟩
      change M'.mulVec x ∈ Submodule.span (ZMod 2) {u, v} at hyS
      rw [Submodule.mem_span_pair] at hyS
      rcases hyS with ⟨a, b, hab⟩
      have hi : a * u i₀ + b * v i₀ = 0 := by have := congr_fun hab i₀; simpa [hM'_i x] using this
      have hj : a * u j₀ + b * v j₀ = 0 := by have := congr_fun hab j₀; simpa [hM'_j x] using this
      rw [hu_i, hv_i, mul_zero, zero_add, mul_one] at hi
      rw [hu_j, hv_j, mul_one, mul_zero, add_zero] at hj
      rw [Submodule.mem_bot]; change M'.mulVec x = 0
      rw [← hab, hj, hi, zero_smul, zero_smul, add_zero]
    have hfinS : Module.finrank (ZMod 2) S = 2 := by
      have hli : LinearIndependent (ZMod 2) ![u, v] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hi := congr_fun hc i₀; have hj := congr_fun hc j₀
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          hu_i, hv_i, hu_j, hv_j, mul_zero, zero_add, add_zero, mul_one] at hi hj
        intro k; fin_cases k <;> assumption
      have hsp : Submodule.span (ZMod 2) (Set.range ![u, v]) = S := by
        congr 1; ext w; simp [Set.range, Fin.exists_fin_two, eq_comm]
      rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range M'.mulVecLin) S
    rw [← hrange_eq, hdisj, finrank_bot, add_zero, hfinS] at hsup
    exact hsup

lemma alternating_rank_even {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdiag : ∀ i, M i i = 0) (hsym : Mᵀ = M) : Even M.rank := by
  suffices ∀ k : ℕ, ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
      M.rank = k → (∀ i, M i i = 0) → Mᵀ = M → Even k from this M.rank M rfl hdiag hsym
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M hMk hd hs
    by_cases h0 : M = 0
    · rw [← hMk, h0, (matrix_rank_eq_zero_iff 0).mpr rfl]; exact ⟨0, rfl⟩
    · rcases alternating_peel M hd hs h0 with ⟨u, v, hd', hs', hrk⟩
      rcases ih _ (by omega) (M + wedgeMat u v) rfl hd' hs' with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

lemma quadRank_even {n : ℕ} (f : BFun n) : Even (quadRank f) :=
  alternating_rank_even (polarMat f) (polarMat_diag f) (polarMat_transpose f)

lemma quadRank_le_two_of_lt_four {n : ℕ} {f : BFun n} (h : quadRank f < 4) : quadRank f ≤ 2 := by
  rcases quadRank_even f with ⟨m, hm⟩; omega

lemma exists_aff_mul_of_quadRank_le_two {n : ℕ} {f : BFun n} (hf : IsQuad f) (hr : quadRank f ≤ 2) :
    ∃ (u v : Vec n) (g : BFun n), IsAffine g ∧ ∀ x, f x = (dotProduct u x) * (dotProduct v x) + g x := by
  by_cases h0 : polarMat f = 0
  · exact ⟨0, 0, f, (isAffine_iff_isQuad_polarMat_zero f).mpr ⟨hf, h0⟩, fun x => by simp⟩
  · rcases alternating_peel (polarMat f) (polarMat_diag f) (polarMat_transpose f) h0 with ⟨u, v, _, _, hrk⟩
    have hM : polarMat f + wedgeMat u v = 0 :=
      (matrix_rank_eq_zero_iff _).mp (by unfold quadRank at hr; omega)
    let p : BFun n := fun x => dotProduct u x * dotProduct v x
    have hp : IsQuad p := isAffine_mul_isQuad ⟨0, u, fun x => by simp⟩ ⟨0, v, fun x => by simp⟩
    have hMp : polarMat p = wedgeMat u v := by simpa [p] using polarMat_aff_mul (0 : ZMod 2) 0 u v
    have hg_aff : IsAffine (f + p) :=
      (isAffine_iff_isQuad_polarMat_zero (f + p)).mpr ⟨isQuad_add hf hp, by rw [polarMat_add, hMp, hM]⟩
    refine ⟨u, v, f + p, hg_aff, fun x => ?_⟩
    simp only [Pi.add_apply, p]
    calc f x = f x + (u ⬝ᵥ x * v ⬝ᵥ x + u ⬝ᵥ x * v ⬝ᵥ x) := by rw [zmod2_add_self, add_zero]
      _ = u ⬝ᵥ x * v ⬝ᵥ x + (f x + u ⬝ᵥ x * v ⬝ᵥ x) := by ring

lemma sum_chi_dotProduct' {n : ℕ} (v : Vec n) :
    (∑ x : Vec n, chi (dotProduct v x)) = if v = 0 then (2 : ℤ) ^ n else 0 := by
  split_ifs with hv
  · subst hv
    simp [chi_zero, Fintype.card_pi, ZMod.card]
  · have hex : ∃ i : Fin n, v i = 1 := by
      by_contra hall; push Not at hall
      apply hv; ext i
      rcases zmod2_eq_zero_or_one (v i) with h0 | h1
      · exact h0
      · exact (hall i h1).elim
    rcases hex with ⟨i, hi⟩
    let a : Vec n := Pi.single i 1
    have hva : dotProduct v a = 1 := by simp [a, dotProduct_single, hi]
    have hshift : (∑ x : Vec n, chi (dotProduct v x)) = ∑ x : Vec n, chi (dotProduct v (x + a)) :=
      (Equiv.sum_comp (Equiv.addRight a) (fun x => chi (dotProduct v x))).symm
    have hneg : (∑ x : Vec n, chi (dotProduct v (x + a))) = -(∑ x : Vec n, chi (dotProduct v x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dotProduct_add, hva, chi_add, chi_one]; ring
    linarith

/-- Weyl-squaring identity for any quadratic function `f`. -/
lemma biasSum_sq_eq_sum_ker {n : ℕ} {f : BFun n} (hf : IsQuad f) :
    biasSum f ^ 2 =
      ∑ a : Vec n, if (polarMat f).mulVec a = 0 then chi (f a + f 0) * (2 : ℤ) ^ n else 0 := by
  let M := polarMat f
  have hsq : biasSum f ^ 2 = ∑ a : Vec n, ∑ x : Vec n, chi (f (x + a) + f x) := by
    rw [sq, biasSum, Finset.sum_mul]
    have h1 : (∑ x : Vec n, chi (f x) * ∑ y : Vec n, chi (f y)) =
        ∑ x : Vec n, ∑ a : Vec n, chi (f (x + a) + f x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      have hs := (Equiv.sum_comp (Equiv.addLeft x) (fun y => chi (f x) * chi (f y))).symm
      rw [hs]
      refine Finset.sum_congr rfl fun a _ => ?_
      change chi (f x) * chi (f (x + a)) = chi (f (x + a) + f x)
      rw [chi_add]; ring
    rw [h1, Finset.sum_comm]
  rw [hsq]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hrew : ∀ x : Vec n, f (x + a) + f x = (f a + f 0) + dotProduct (M.mulVec a) x := by
    intro x
    have hp := polarForm_eq_dotProduct_polarMat hf x a
    rw [dotProduct_comm] at hp
    have hsum : (f (x + a) + f x) + ((f a + f 0) + dotProduct (M.mulVec a) x) = 0 := by
      rw [← hp]; unfold polarForm
      have : f (x + a) + f x + (f a + f 0 + (f (x + a) + f x + f a + f 0)) =
          (f (x + a) + f (x + a)) + (f x + f x) + (f a + f a) + (f 0 + f 0) := by ring
      rw [this]; simp [zmod2_add_self]
    calc f (x + a) + f x
        = ((f (x + a) + f x) + ((f a + f 0) + dotProduct (M.mulVec a) x)) +
            ((f a + f 0) + dotProduct (M.mulVec a) x) := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = (f a + f 0) + dotProduct (M.mulVec a) x := by rw [hsum, zero_add]
  simp_rw [hrew, chi_add]
  rw [← Finset.mul_sum, sum_chi_dotProduct']
  split_ifs <;> ring

/-- Weyl-squaring Dickson bias inequality: `S(f)^2 * 2^(quadRank f) ≤ 2^(2n)`. -/
lemma biasSum_sq_mul_two_pow_quadRank_le {n : ℕ} {f : BFun n} (hf : IsQuad f) :
    biasSum f ^ 2 * (2 : ℤ) ^ (quadRank f) ≤ (2 : ℤ) ^ (2 * n) := by
  classical
  let M := polarMat f
  rw [biasSum_sq_eq_sum_ker hf]
  have hle_ker : (∑ a : Vec n, if M.mulVec a = 0 then chi (f a + f 0) * (2 : ℤ) ^ n else 0) ≤
      (Fintype.card (LinearMap.ker M.mulVecLin) : ℤ) * (2 : ℤ) ^ n := by
    have h1 : (∑ a : Vec n, if M.mulVec a = 0 then chi (f a + f 0) * (2 : ℤ) ^ n else 0) ≤
        ∑ a : Vec n, if M.mulVec a = 0 then (2 : ℤ) ^ n else 0 := by
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs
      · have hchi : chi (f a + f 0) ≤ 1 := by
          rcases zmod2_eq_zero_or_one (f a + f 0) with h | h <;> simp [h, chi_zero, chi_one]
        have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
        nlinarith
      · exact le_rfl
    have h2 : (∑ a : Vec n, if M.mulVec a = 0 then (2 : ℤ) ^ n else 0) =
        ((Finset.univ.filter fun a : Vec n => M.mulVec a = 0).card : ℤ) * (2 : ℤ) ^ n := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun a : Vec n => M.mulVec a = 0).card =
        Fintype.card (LinearMap.ker M.mulVecLin) := by
      rw [Fintype.card_subtype]; congr 1; ext a; simp [LinearMap.mem_ker]
    rw [h2, hcard] at h1; exact h1
  have hker_card : Fintype.card (LinearMap.ker M.mulVecLin) =
      2 ^ (Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin)) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M.mulVecLin)
  have hrn : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) + quadRank f = n := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at this
    change Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) +
      Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = n
    omega
  have hpow : (Fintype.card (LinearMap.ker M.mulVecLin) : ℤ) * (2 : ℤ) ^ (quadRank f) = (2 : ℤ) ^ n := by
    rw [hker_card, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, hrn]
  have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (quadRank f) := by positivity
  calc (∑ a : Vec n, if M.mulVec a = 0 then chi (f a + f 0) * (2 : ℤ) ^ n else 0) * (2 : ℤ) ^ (quadRank f)
      ≤ ((Fintype.card (LinearMap.ker M.mulVecLin) : ℤ) * (2 : ℤ) ^ n) * (2 : ℤ) ^ (quadRank f) :=
        mul_le_mul_of_nonneg_right hle_ker hpos
    _ = ((Fintype.card (LinearMap.ker M.mulVecLin) : ℤ) * (2 : ℤ) ^ (quadRank f)) * (2 : ℤ) ^ n := by ring
    _ = (2 : ℤ) ^ n * (2 : ℤ) ^ n := by rw [hpow]
    _ = (2 : ℤ) ^ (2 * n) := by rw [← pow_add, two_mul]

/-- **Exact Bent Weyl-Squaring Equality:** if `IsQuad f` and `quadRank f = n`, then `biasSum f ^ 2 = 2^n`
(and in particular `biasSum f ≠ 0`)! -/
lemma biasSum_sq_eq_of_full_quadRank {n : ℕ} {f : BFun n} (hf : IsQuad f) (hr : quadRank f = n) :
    biasSum f ^ 2 = (2 : ℤ) ^ n := by
  let M := polarMat f
  have hker0 : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 0 := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at this
    change Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = n at hr
    omega
  have hker_bot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
  rw [biasSum_sq_eq_sum_ker hf]
  rw [Finset.sum_eq_single (0 : Vec n)]
  · simp [zmod2_add_self, chi_zero]
  · intro a _ ha
    have hne : (polarMat f).mulVec a ≠ 0 := by
      intro h0
      have hmem : a ∈ LinearMap.ker M.mulVecLin := h0
      rw [hker_bot, Submodule.mem_bot] at hmem
      exact ha hmem
    simp [hne]
  · intro h; exact (h (Finset.mem_univ 0)).elim

lemma biasSum_ne_zero_of_full_quadRank {n : ℕ} {f : BFun n} (hf : IsQuad f) (hr : quadRank f = n) :
    biasSum f ≠ 0 := by
  intro h0
  have hsq := biasSum_sq_eq_of_full_quadRank hf hr
  rw [h0] at hsq
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  linarith

lemma abs_biasSum_le_of_quadRank_ge {n m : ℕ} {f : BFun n} (hf : IsQuad f) (hr : 2 * m ≤ quadRank f) :
    (2 : ℤ) ^ m * |biasSum f| ≤ (2 : ℤ) ^ n := by
  have hsq := biasSum_sq_mul_two_pow_quadRank_le hf
  have hpow : ((2 : ℤ) ^ m) ^ 2 ≤ (2 : ℤ) ^ (quadRank f) := by
    rw [← pow_mul, mul_comm]
    exact_mod_cast Nat.pow_le_pow_right (by omega) hr
  have hbound : ((2 : ℤ) ^ m * |biasSum f|) ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 := by
    calc ((2 : ℤ) ^ m * |biasSum f|) ^ 2
        = biasSum f ^ 2 * ((2 : ℤ) ^ m) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ biasSum f ^ 2 * (2 : ℤ) ^ (quadRank f) := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ ≤ (2 : ℤ) ^ (2 * n) := hsq
      _ = ((2 : ℤ) ^ n) ^ 2 := by rw [sq, ← pow_add, two_mul]
  have hp1 : (0 : ℤ) ≤ (2 : ℤ) ^ m * |biasSum f| := by positivity
  have hp2 : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
  nlinarith

lemma four_mul_abs_biasSum_le_of_quadRank_ge_four {n : ℕ} {f : BFun n}
    (hf : IsQuad f) (hr : 4 ≤ quadRank f) :
    4 * |biasSum f| ≤ (2 : ℤ) ^ n := by
  simpa using abs_biasSum_le_of_quadRank_ge (m := 2) hf hr

lemma sixteen_mul_abs_biasSum_le_of_quadRank_ge_eight {n : ℕ} {f : BFun n}
    (hf : IsQuad f) (hr : 8 ≤ quadRank f) :
    16 * |biasSum f| ≤ (2 : ℤ) ^ n := by
  simpa using abs_biasSum_le_of_quadRank_ge (m := 4) hf hr

/-! ### Unrestricted XOR–AND Circuits (`MCCircuit`) and Full 16-Gate `B₂` Circuits (`B2Circuit`) -/

/-- Free affine linear combination of `k` Boolean wires over `𝔽₂`. -/
structure MCAffine (k : ℕ) where
  const : ZMod 2
  mask : Fin k → ZMod 2

def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → ZMod 2) : ZMod 2 :=
  a.const + ∑ i : Fin k, a.mask i * v i

/-- One 2-input `AND` gate whose inputs are arbitrary affine combinations of inputs and previous gates. -/
structure MCGate (n g : ℕ) where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

/-- Arbitrary-depth XOR–AND program with `n` input wires and `g` `AND` gates. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

/-- Unrestricted Boolean XOR–AND circuit computing `m` outputs from `n` inputs with `mcSize` `AND` gates. -/
structure MCCircuit (n m : ℕ) where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Vec n → Fin (n + g) → ZMod 2
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w * line.rhs.eval w)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Vec n) : Fin m → ZMod 2 :=
  fun j => (C.outputs j).eval (C.program.allWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : Fin m → BFun n) : Prop :=
  ∀ x j, C.eval x j = F j x

/-- A depth-1 quadratic circuit of size `k`: every `AND` gate multiplies two affine input forms. -/
def IsDepth1Program {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Prop
  | 0, .empty => True
  | g + 1, .gate prev line =>
      IsDepth1Program prev ∧
      (∀ u : Fin g, line.lhs.mask (Fin.natAdd n u) = 0 ∧ line.rhs.mask (Fin.natAdd n u) = 0)

def HasDepth1QMC {n m : ℕ} (F : Fin m → BFun n) (k : ℕ) : Prop :=
  ∃ C : MCCircuit n m, C.mcSize = k ∧ IsDepth1Program C.program ∧ C.computes F

/-- Full 16-gate `B₂` gate: any 2-input Boolean function `op` applied to two previously computed wires. -/
structure B2Gate (n g : ℕ) where
  op : ZMod 2 → ZMod 2 → ZMod 2
  lhs : Fin (n + g)
  rhs : Fin (n + g)

/-- Nonlinearity indicator of a `B₂` gate (`true` for the 8 degree-2 gates AND/NAND/OR/NOR/implications/inhibitions). -/
def B2Gate.isNonlinear {n g : ℕ} (line : B2Gate n g) : Bool :=
  decide (line.op 0 0 + line.op 0 1 + line.op 1 0 + line.op 1 1 = 1)

inductive B2Program (n : ℕ) : ℕ → Type where
  | empty : B2Program n 0
  | gate {g : ℕ} (prev : B2Program n g) (line : B2Gate n g) : B2Program n (g + 1)

def B2Program.nlCount {n : ℕ} : ∀ {g : ℕ}, B2Program n g → ℕ
  | 0, .empty => 0
  | _ + 1, .gate prev line => prev.nlCount + if line.isNonlinear then 1 else 0

def B2Program.allWires {n : ℕ} : ∀ {g : ℕ}, B2Program n g → Vec n → Fin (n + g) → ZMod 2
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.op (w line.lhs) (w line.rhs))

structure B2Circuit (n m : ℕ) where
  totalGates : ℕ
  program : B2Program n totalGates
  outputs : Fin m → Fin (n + totalGates)

def B2Circuit.nlCount {n m : ℕ} (C : B2Circuit n m) : ℕ :=
  C.program.nlCount

def B2Circuit.eval {n m : ℕ} (C : B2Circuit n m) (x : Vec n) : Fin m → ZMod 2 :=
  fun j => C.program.allWires x (C.outputs j)

def B2Circuit.computes {n m : ℕ} (C : B2Circuit n m) (F : Fin m → BFun n) : Prop :=
  ∀ x j, C.eval x j = F j x

def MCAffine.liftCastSucc {k : ℕ} (a : MCAffine k) : MCAffine (k + 1) where
  const := a.const
  mask := Fin.snoc a.mask 0

lemma MCAffine.eval_liftCastSucc {k : ℕ} (a : MCAffine k) (v : Fin k → ZMod 2) (z : ZMod 2) :
    a.liftCastSucc.eval (Fin.snoc v z) = a.eval v := by
  simp [MCAffine.eval, MCAffine.liftCastSucc, Fin.sum_univ_castSucc]

def MCAffine.add {k : ℕ} (a b : MCAffine k) : MCAffine k where
  const := a.const + b.const
  mask := fun i => a.mask i + b.mask i

def MCAffine.smul {k : ℕ} (c : ZMod 2) (a : MCAffine k) : MCAffine k where
  const := c * a.const
  mask := fun i => c * a.mask i

def MCAffine.addConst {k : ℕ} (c : ZMod 2) (a : MCAffine k) : MCAffine k where
  const := c + a.const
  mask := a.mask

def MCAffine.var {k : ℕ} (i : Fin k) : MCAffine k where
  const := 0
  mask := Pi.single i 1

lemma MCAffine.eval_add {k : ℕ} (a b : MCAffine k) (v : Fin k → ZMod 2) :
    (a.add b).eval v = a.eval v + b.eval v := by
  simp only [MCAffine.eval, MCAffine.add, add_mul, Finset.sum_add_distrib]; ring

lemma MCAffine.eval_smul {k : ℕ} (c : ZMod 2) (a : MCAffine k) (v : Fin k → ZMod 2) :
    (a.smul c).eval v = c * a.eval v := by
  simp only [MCAffine.eval, MCAffine.smul, mul_add, Finset.mul_sum, mul_assoc]

lemma MCAffine.eval_addConst {k : ℕ} (c : ZMod 2) (a : MCAffine k) (v : Fin k → ZMod 2) :
    (a.addConst c).eval v = c + a.eval v := by
  simp only [MCAffine.eval, MCAffine.addConst]; ring

lemma MCAffine.eval_var {k : ℕ} (i : Fin k) (v : Fin k → ZMod 2) :
    (MCAffine.var i).eval v = v i := by
  simp [MCAffine.eval, MCAffine.var, Pi.single_apply]

lemma b2_op_decomp (op : ZMod 2 → ZMod 2 → ZMod 2) :
    let c0 := op 0 0
    let c1 := op 0 0 + op 1 0
    let c2 := op 0 0 + op 0 1
    let d := op 0 0 + op 0 1 + op 1 0 + op 1 1
    ∀ a b : ZMod 2,
      (d = 0 → op a b = c0 + c1 * a + c2 * b) ∧
      (d = 1 → op a b = (a + c2) * (b + c1) + (c0 + c1 * c2)) := by
  have hgen : ∀ (t00 t01 t10 t11 a b : ZMod 2),
      let val := if a = 0 then (if b = 0 then t00 else t01) else (if b = 0 then t10 else t11)
      let c0 := t00
      let c1 := t00 + t10
      let c2 := t00 + t01
      let d := t00 + t01 + t10 + t11
      (d = 0 → val = c0 + c1 * a + c2 * b) ∧
      (d = 1 → val = (a + c2) * (b + c1) + (c0 + c1 * c2)) := by
    decide
  intro c0 c1 c2 d a b
  have hval : op a b = if a = 0 then (if b = 0 then op 0 0 else op 0 1)
      else (if b = 0 then op 1 0 else op 1 1) := by
    fin_cases a <;> fin_cases b <;> rfl
  rw [hval]
  exact hgen (op 0 0) (op 0 1) (op 1 0) (op 1 1) a b

lemma b2Program_to_mcProgram {n : ℕ} :
    ∀ {g : ℕ} (P : B2Program n g),
      ∃ (k : ℕ) (_ : k = P.nlCount) (Q : MCProgram n k) (repr : Fin (n + g) → MCAffine (n + k)),
        ∀ x i, (repr i).eval (Q.allWires x) = P.allWires x i
  | 0, .empty =>
      ⟨0, rfl, .empty, fun i => MCAffine.var i, fun x i => by
        rw [MCAffine.eval_var]; rfl⟩
  | g + 1, .gate prev line => by
      rcases b2Program_to_mcProgram prev with ⟨k, rfl, Q, repr, hrepr⟩
      let c0 := line.op 0 0
      let c1 := line.op 0 0 + line.op 1 0
      let c2 := line.op 0 0 + line.op 0 1
      let d := line.op 0 0 + line.op 0 1 + line.op 1 0 + line.op 1 1
      by_cases hnl : line.isNonlinear = true
      · have hd1 : d = 1 := by simpa [B2Gate.isNonlinear, d] using hnl
        let gateLine : MCGate n prev.nlCount :=
          { lhs := (repr line.lhs).addConst c2
            rhs := (repr line.rhs).addConst c1 }
        let Q' : MCProgram n (prev.nlCount + 1) := MCProgram.gate Q gateLine
        let newWire : MCAffine (n + (prev.nlCount + 1)) :=
          (MCAffine.var (Fin.last (n + prev.nlCount))).addConst (c0 + c1 * c2)
        let repr' : Fin (n + (g + 1)) → MCAffine (n + (prev.nlCount + 1)) :=
          Fin.snoc (fun i => (repr i).liftCastSucc) newWire
        refine ⟨prev.nlCount + 1, by simp [B2Program.nlCount, hnl], Q', repr', fun x i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simp only [repr', Fin.snoc_last, newWire, MCAffine.eval_addConst, MCAffine.eval_var,
            B2Program.allWires]
          have hsnoc : Q'.allWires x (Fin.last (n + prev.nlCount)) =
              gateLine.lhs.eval (Q.allWires x) * gateLine.rhs.eval (Q.allWires x) := by
            exact Fin.snoc_last (α := fun _ => ZMod 2)
              (gateLine.lhs.eval (Q.allWires x) * gateLine.rhs.eval (Q.allWires x)) (Q.allWires x)
          rw [hsnoc]
          simp only [gateLine, MCAffine.eval_addConst, hrepr x line.lhs, hrepr x line.rhs]
          have hdec := (b2_op_decomp line.op (prev.allWires x line.lhs) (prev.allWires x line.rhs)).2 hd1
          rw [hdec]; dsimp only [c0, c1, c2]; ring
        · intro u
          simp only [repr', Fin.snoc_castSucc, Q', MCProgram.allWires, MCAffine.eval_liftCastSucc,
            B2Program.allWires]
          exact hrepr x u
      · have hnlf : line.isNonlinear = false := Bool.eq_false_iff.mpr hnl
        have hd0 : d = 0 := by
          rcases zmod2_eq_zero_or_one d with h0 | h1
          · exact h0
          · exfalso; apply hnl; simp [B2Gate.isNonlinear, d, h1]
        let newWire : MCAffine (n + prev.nlCount) :=
          (((repr line.lhs).smul c1).add ((repr line.rhs).smul c2)).addConst c0
        let repr' : Fin (n + (g + 1)) → MCAffine (n + prev.nlCount) :=
          Fin.snoc repr newWire
        refine ⟨prev.nlCount, by simp [B2Program.nlCount, hnlf], Q, repr', fun x i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simp only [repr', Fin.snoc_last, newWire, MCAffine.eval_addConst, MCAffine.eval_add,
            MCAffine.eval_smul, B2Program.allWires]
          rw [hrepr x line.lhs, hrepr x line.rhs]
          have hdec := (b2_op_decomp line.op (prev.allWires x line.lhs) (prev.allWires x line.rhs)).1 hd0
          rw [hdec]; ring
        · intro u
          simp only [repr', Fin.snoc_castSucc, B2Program.allWires]
          exact hrepr x u

/-- Every full 16-gate `B₂` circuit translates to an XOR–AND `MCCircuit` with `mcSize = nlCount`. -/
theorem b2Circuit_to_mcCircuit {n m : ℕ} {F : Fin m → BFun n} (C : B2Circuit n m)
    (hC : C.computes F) :
    ∃ C' : MCCircuit n m, C'.mcSize = C.nlCount ∧ C'.computes F := by
  rcases b2Program_to_mcProgram C.program with ⟨k, hk, Q, repr, hrepr⟩
  refine ⟨⟨k, Q, fun j => repr (C.outputs j)⟩, hk, fun x j => ?_⟩
  change (repr (C.outputs j)).eval (Q.allWires x) = F j x
  rw [hrepr x (C.outputs j)]
  exact hC x j

private lemma b2_const_isNonlinear_false {n g : ℕ} (c : ZMod 2) (i : Fin (n + g)) :
    (⟨fun _ _ => c, i, i⟩ : B2Gate n g).isNonlinear = false := by
  dsimp only [B2Gate.isNonlinear]
  rw [decide_eq_false_iff_not]
  fin_cases c <;> decide

private lemma b2_addMul_isNonlinear_false {n g : ℕ} (c : ZMod 2) (i j : Fin (n + g)) :
    (⟨fun u v => u + c * v, i, j⟩ : B2Gate n g).isNonlinear = false := by
  dsimp only [B2Gate.isNonlinear]
  rw [decide_eq_false_iff_not]
  fin_cases c <;> decide

private lemma b2_mul_isNonlinear_true {n g : ℕ} (i j : Fin (n + g)) :
    (⟨fun u v => u * v, i, j⟩ : B2Gate n g).isNonlinear = true := by
  dsimp only [B2Gate.isNonlinear]
  rfl

private lemma b2CompileAffineAux {n : ℕ} (hn : 0 < n) (c : ZMod 2) :
    ∀ {r : ℕ} (mask : Fin r → ZMod 2) {g : ℕ} (P : B2Program n g) (map : Fin r → Fin (n + g)),
      ∃ (g' : ℕ) (P' : B2Program n g') (lift : Fin (n + g) → Fin (n + g')) (w : Fin (n + g')),
        P'.nlCount = P.nlCount ∧
        (∀ x i, P'.allWires x (lift i) = P.allWires x i) ∧
        (∀ x, P'.allWires x w = c + ∑ i : Fin r, mask i * P.allWires x (map i))
  | 0, _, g, P, _ => by
      let line : B2Gate n g := ⟨fun _ _ => c, ⟨0, by omega⟩, ⟨0, by omega⟩⟩
      let P' : B2Program n (g + 1) := .gate P line
      refine ⟨g + 1, P', Fin.castSucc, Fin.last (n + g), ?_, ?_, ?_⟩
      · simp [P', B2Program.nlCount, line, b2_const_isNonlinear_false]
      · intro x i
        exact Fin.snoc_castSucc (α := fun _ => ZMod 2) _ (P.allWires x) i
      · intro x
        change Fin.snoc (α := fun _ => ZMod 2) (P.allWires x) c (Fin.last (n + g)) = c + 0
        rw [Fin.snoc_last, add_zero]
  | r + 1, mask, g, P, map => by
      rcases b2CompileAffineAux hn c (fun i : Fin r => mask i.castSucc) P (fun i : Fin r => map i.castSucc) with
        ⟨g1, P1, lift1, w1, hnl1, hlift1, hw1⟩
      let line : B2Gate n g1 := ⟨fun u v => u + mask (Fin.last r) * v, w1, lift1 (map (Fin.last r))⟩
      let P2 : B2Program n (g1 + 1) := .gate P1 line
      refine ⟨g1 + 1, P2, fun i => (lift1 i).castSucc, Fin.last (n + g1), ?_, ?_, ?_⟩
      · simp [P2, B2Program.nlCount, line, b2_addMul_isNonlinear_false, hnl1]
      · intro x i
        change Fin.snoc (α := fun _ => ZMod 2) (P1.allWires x) _ (lift1 i).castSucc = P.allWires x i
        rw [Fin.snoc_castSucc, hlift1]
      · intro x
        change Fin.snoc (α := fun _ => ZMod 2) (P1.allWires x)
            (P1.allWires x w1 + mask (Fin.last r) * P1.allWires x (lift1 (map (Fin.last r))))
            (Fin.last (n + g1)) =
          c + ∑ i : Fin (r + 1), mask i * P.allWires x (map i)
        rw [Fin.snoc_last, hw1, hlift1, Fin.sum_univ_castSucc, add_assoc]

private lemma mcProgram_to_b2Program {n : ℕ} (hn : 0 < n) :
    ∀ {k : ℕ} (P : MCProgram n k),
      ∃ (g : ℕ) (Q : B2Program n g) (map : Fin (n + k) → Fin (n + g)),
        Q.nlCount = k ∧
        ∀ x i, Q.allWires x (map i) = P.allWires x i
  | 0, .empty => ⟨0, .empty, id, rfl, fun _ _ => rfl⟩
  | k + 1, .gate prev line => by
      rcases mcProgram_to_b2Program hn prev with ⟨g1, Q1, map1, hnl1, hmap1⟩
      rcases b2CompileAffineAux hn line.lhs.const line.lhs.mask Q1 map1 with
        ⟨g2, Q2, lift2, wL, hnl2, hlift2, hwL⟩
      rcases b2CompileAffineAux hn line.rhs.const line.rhs.mask Q2 (fun i => lift2 (map1 i)) with
        ⟨g3, Q3, lift3, wR, hnl3, hlift3, hwR⟩
      let andLine : B2Gate n g3 := ⟨fun u v => u * v, lift3 wL, wR⟩
      let Q4 : B2Program n (g3 + 1) := .gate Q3 andLine
      let map4 : Fin (n + (k + 1)) → Fin (n + (g3 + 1)) :=
        Fin.snoc (fun i => (lift3 (lift2 (map1 i))).castSucc) (Fin.last (n + g3))
      refine ⟨g3 + 1, Q4, map4, ?_, fun x i => ?_⟩
      · simp [Q4, B2Program.nlCount, andLine, b2_mul_isNonlinear_true, hnl3, hnl2, hnl1]
      · refine Fin.lastCases ?_ ?_ i
        · simp only [map4, Fin.snoc_last, MCProgram.allWires]
          change Fin.snoc (α := fun _ => ZMod 2) (Q3.allWires x)
              (Q3.allWires x (lift3 wL) * Q3.allWires x wR) (Fin.last (n + g3)) =
            line.lhs.eval (prev.allWires x) * line.rhs.eval (prev.allWires x)
          rw [Fin.snoc_last, hlift3, hwL, hwR]
          have hL : line.lhs.const + ∑ u : Fin (n + k), line.lhs.mask u * Q1.allWires x (map1 u) =
              line.lhs.eval (prev.allWires x) := by
            unfold MCAffine.eval; congr 1; exact Finset.sum_congr rfl fun u _ => by rw [hmap1]
          have hR : line.rhs.const + ∑ u : Fin (n + k), line.rhs.mask u * Q2.allWires x (lift2 (map1 u)) =
              line.rhs.eval (prev.allWires x) := by
            unfold MCAffine.eval; congr 1; exact Finset.sum_congr rfl fun u _ => by rw [hlift2, hmap1]
          rw [hL, hR]
        · intro u
          simp only [map4, Fin.snoc_castSucc, MCProgram.allWires]
          change Fin.snoc (α := fun _ => ZMod 2) (Q3.allWires x) _ (lift3 (lift2 (map1 u))).castSucc =
            prev.allWires x u
          rw [Fin.snoc_castSucc, hlift3, hlift2, hmap1]

private lemma b2CompileOutputs {n k : ℕ} (hn : 0 < n) :
    ∀ {m : ℕ} (outs : Fin m → MCAffine (n + k)) {g : ℕ} (Q : B2Program n g)
      (map : Fin (n + k) → Fin (n + g)),
      ∃ (g' : ℕ) (Q' : B2Program n g') (lift : Fin (n + g) → Fin (n + g'))
        (outWires : Fin m → Fin (n + g')),
        Q'.nlCount = Q.nlCount ∧
        (∀ x i, Q'.allWires x (lift i) = Q.allWires x i) ∧
        (∀ x j, Q'.allWires x (outWires j) = (outs j).eval (fun i => Q.allWires x (map i)))
  | 0, _, g, Q, _ => ⟨g, Q, id, Fin.elim0, rfl, fun _ _ => rfl, fun _ j => Fin.elim0 j⟩
  | m + 1, outs, g, Q, map => by
      rcases b2CompileOutputs hn (fun j : Fin m => outs j.castSucc) Q map with
        ⟨g1, Q1, lift1, wires1, hnl1, hlift1, hwires1⟩
      rcases b2CompileAffineAux hn (outs (Fin.last m)).const (outs (Fin.last m)).mask Q1
          (fun i => lift1 (map i)) with ⟨g2, Q2, lift2, wLast, hnl2, hlift2, hwLast⟩
      refine ⟨g2, Q2, fun i => lift2 (lift1 i), Fin.snoc (fun j => lift2 (wires1 j)) wLast,
        hnl2.trans hnl1, fun x i => by rw [hlift2, hlift1], fun x j => ?_⟩
      refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last]
        rw [hwLast]
        unfold MCAffine.eval
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [hlift1]
      · intro u
        simp only [Fin.snoc_castSucc]
        rw [hlift2, hwires1]

/-- Every XOR–AND `MCCircuit` on `n ≥ 1` inputs compiles into a full 16-gate `B₂` circuit
computing the exact same Boolean map with identical nonlinear gate count `nlCount = mcSize`. -/
theorem mcCircuit_to_b2Circuit {n m : ℕ} (hn : 0 < n) {F : Fin m → BFun n} (C : MCCircuit n m)
    (hC : C.computes F) :
    ∃ C' : B2Circuit n m, C'.nlCount = C.mcSize ∧ C'.computes F := by
  rcases mcProgram_to_b2Program hn C.program with ⟨g1, Q1, map1, hnl1, hmap1⟩
  rcases b2CompileOutputs hn C.outputs Q1 map1 with ⟨g2, Q2, _, outWires, hnl2, _, hout⟩
  refine ⟨⟨g2, Q2, outWires⟩, by simpa [B2Circuit.nlCount, hnl1] using hnl2, fun x j => ?_⟩
  change Q2.allWires x (outWires j) = F j x
  rw [hout x j]
  have hfun : (fun i => Q1.allWires x (map1 i)) = C.program.allWires x := funext (hmap1 x)
  rw [hfun]
  exact hC x j

/-! ### Wire Subspaces and `HasDepth1QMC ↔ polarMat ∈ span(k wedges)` -/

def affineSubmodule (n : ℕ) : Submodule (ZMod 2) (BFun n) where
  carrier := {f | IsAffine f}
  add_mem' := fun hf hg => isAffine_add hf hg
  zero_mem' := isAffine_const 0
  smul_mem' := fun c _ hf => isAffine_smul c hf

def MCProgram.gateFun {n g : ℕ} (P : MCProgram n g) (t : Fin g) : BFun n :=
  fun x => P.allWires x (Fin.natAdd n t)

def MCProgram.gateLhs {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Fin g → BFun n
  | 0, .empty, t => Fin.elim0 t
  | _ + 1, .gate prev line, t =>
      Fin.lastCases (fun x => line.lhs.eval (prev.allWires x)) (fun u => prev.gateLhs u) t

def MCProgram.gateRhs {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Fin g → BFun n
  | 0, .empty, t => Fin.elim0 t
  | _ + 1, .gate prev line, t =>
      Fin.lastCases (fun x => line.rhs.eval (prev.allWires x)) (fun u => prev.gateRhs u) t

lemma MCProgram.allWires_castAdd {n : ℕ} : ∀ {g : ℕ} (P : MCProgram n g) (x : Vec n) (i : Fin n),
    P.allWires x (Fin.castAdd g i) = x i
  | 0, .empty, _, _ => rfl
  | g + 1, .gate prev line, x, i => by
      simp only [MCProgram.allWires]
      have hcast : Fin.castAdd (g + 1) i = (Fin.castAdd g i).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
      exact prev.allWires_castAdd x i

lemma MCProgram.allWires_castSucc {n g : ℕ} (prev : MCProgram n g) (line : MCGate n g)
    (x : Vec n) (i : Fin (n + g)) :
    (MCProgram.gate prev line).allWires x i.castSucc = prev.allWires x i := by
  simp only [MCProgram.allWires, Fin.snoc_castSucc]

lemma MCProgram.gateFun_eq_mul {n : ℕ} : ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
    P.gateFun t = P.gateLhs t * P.gateRhs t
  | 0, .empty, t => Fin.elim0 t
  | g + 1, .gate prev line, t => by
      refine Fin.lastCases ?_ ?_ t
      · ext x
        simp only [MCProgram.gateFun, MCProgram.gateLhs, MCProgram.gateRhs, Fin.lastCases_last,
          Pi.mul_apply, MCProgram.allWires]
        have hlast : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by ext; simp [Fin.natAdd, Fin.last]
        rw [hlast]; exact Fin.snoc_last _ _
      · intro u
        have ih := prev.gateFun_eq_mul u
        ext x
        have h1 : (MCProgram.gate prev line).gateFun u.castSucc x = prev.gateFun u x := by
          simp only [MCProgram.gateFun]
          have hcast : Fin.natAdd n u.castSucc = (Fin.natAdd n u).castSucc := by ext; simp
          rw [hcast, MCProgram.allWires_castSucc]
        rw [h1, ih]; simp [MCProgram.gateLhs, MCProgram.gateRhs]

def wireSpan {n g : ℕ} (P : MCProgram n g) (t : ℕ) : Submodule (ZMod 2) (BFun n) :=
  affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ i : Fin g, i.val < t ∧ f = P.gateFun i}

lemma affine_eval_mem_wireSpan {n g : ℕ} (P : MCProgram n g) (a : MCAffine (n + g)) :
    (fun x => a.eval (P.allWires x)) ∈ wireSpan P g := by
  have heq : (fun x => a.eval (P.allWires x)) =
      (fun x => a.const + dotProduct (fun i : Fin n => a.mask (Fin.castAdd g i)) x) +
      ∑ u : Fin g, a.mask (Fin.natAdd n u) • P.gateFun u := by
    ext x
    simp only [MCAffine.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, MCProgram.gateFun]
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin n, a.mask (Fin.castAdd g i) * P.allWires x (Fin.castAdd g i)) =
        ∑ i : Fin n, a.mask (Fin.castAdd g i) * x i :=
      Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd]
    rw [h1]; ring
  rw [heq]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨a.const, fun i => a.mask (Fin.castAdd g i), fun _ => rfl⟩) ?_
  refine Submodule.mem_sup_right (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ ?_)
  exact Submodule.subset_span ⟨u, u.isLt, rfl⟩

lemma gateLhs_mem_wireSpan {n : ℕ} : ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
    P.gateLhs t ∈ wireSpan P t.val
  | 0, .empty, t => Fin.elim0 t
  | g + 1, .gate prev line, t => by
      have hmono : ∀ k : ℕ, wireSpan prev k ≤ wireSpan (MCProgram.gate prev line) k := by
        intro k; refine sup_le le_sup_left ?_
        rw [Submodule.span_le]; rintro f ⟨i, hi, rfl⟩
        refine Submodule.mem_sup_right (Submodule.subset_span ⟨i.castSucc, hi, ?_⟩)
        ext x; simp only [MCProgram.gateFun]
        have hc : Fin.natAdd n i.castSucc = (Fin.natAdd n i).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.gateLhs, Fin.lastCases_last, Fin.val_last]
        exact hmono g (affine_eval_mem_wireSpan prev line.lhs)
      · intro u
        simpa [MCProgram.gateLhs] using hmono u.val (gateLhs_mem_wireSpan prev u)

lemma gateRhs_mem_wireSpan {n : ℕ} : ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
    P.gateRhs t ∈ wireSpan P t.val
  | 0, .empty, t => Fin.elim0 t
  | g + 1, .gate prev line, t => by
      have hmono : ∀ k : ℕ, wireSpan prev k ≤ wireSpan (MCProgram.gate prev line) k := by
        intro k; refine sup_le le_sup_left ?_
        rw [Submodule.span_le]; rintro f ⟨i, hi, rfl⟩
        refine Submodule.mem_sup_right (Submodule.subset_span ⟨i.castSucc, hi, ?_⟩)
        ext x; simp only [MCProgram.gateFun]
        have hc : Fin.natAdd n i.castSucc = (Fin.natAdd n i).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.gateRhs, Fin.lastCases_last, Fin.val_last]
        exact hmono g (affine_eval_mem_wireSpan prev line.rhs)
      · intro u
        simpa [MCProgram.gateRhs] using hmono u.val (gateRhs_mem_wireSpan prev u)

def depth1ProgramOfWedges {n : ℕ} : ∀ {k : ℕ} (_u _v : Fin k → Vec n), MCProgram n k
  | 0, _, _ => .empty
  | k + 1, u, v =>
      let prev := depth1ProgramOfWedges (fun i : Fin k => u i.castSucc) (fun i : Fin k => v i.castSucc)
      let line : MCGate n k :=
        { lhs := ⟨0, Fin.append (u (Fin.last k)) (fun _ : Fin k => 0)⟩
          rhs := ⟨0, Fin.append (v (Fin.last k)) (fun _ : Fin k => 0)⟩ }
      .gate prev line

lemma depth1ProgramOfWedges_isDepth1 {n : ℕ} :
    ∀ {k : ℕ} (u v : Fin k → Vec n), IsDepth1Program (depth1ProgramOfWedges u v)
  | 0, _, _ => trivial
  | k + 1, u, v => by
      refine ⟨depth1ProgramOfWedges_isDepth1 _ _, fun r => ?_⟩
      simp [Fin.append_right]

lemma depth1ProgramOfWedges_gateFun {n : ℕ} :
    ∀ {k : ℕ} (u v : Fin k → Vec n) (t : Fin k) (x : Vec n),
      (depth1ProgramOfWedges u v).gateFun t x = dotProduct (u t) x * dotProduct (v t) x
  | 0, _, _, t, _ => Fin.elim0 t
  | k + 1, u, v, t, x => by
      refine Fin.lastCases ?_ ?_ t
      · simp only [depth1ProgramOfWedges, MCProgram.gateFun, MCProgram.allWires]
        have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := by ext; simp [Fin.natAdd, Fin.last]
        rw [hlast]
        change Fin.snoc _ _ (Fin.last (n + k)) = _
        rw [Fin.snoc_last]
        have heval : ∀ w : Vec n,
            (MCAffine.mk 0 (Fin.append w (fun _ : Fin k => 0))).eval
              ((depth1ProgramOfWedges (fun i : Fin k => u i.castSucc) (fun i : Fin k => v i.castSucc)).allWires x) =
            dotProduct w x := by
          intro w
          simp only [MCAffine.eval, zero_add, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
            zero_mul, Finset.sum_const_zero, add_zero, dotProduct]
          refine Finset.sum_congr rfl fun i _ => by rw [MCProgram.allWires_castAdd]
        rw [heval, heval]
      · intro r
        have ih := depth1ProgramOfWedges_gateFun (fun i : Fin k => u i.castSucc) (fun i : Fin k => v i.castSucc) r x
        simp only [depth1ProgramOfWedges, MCProgram.gateFun] at ih ⊢
        have hc : Fin.natAdd n r.castSucc = (Fin.natAdd n r).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]
        exact ih

lemma depth1Program_gateFun_polarMat {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g), IsDepth1Program P →
      ∀ t : Fin g, ∃ u v : Vec n, polarMat (P.gateFun t) = wedgeMat u v
  | 0, .empty, _, t => Fin.elim0 t
  | g + 1, .gate prev line, ⟨hprev, hline⟩, t => by
      refine Fin.lastCases ?_ ?_ t
      · refine ⟨fun i => line.lhs.mask (Fin.castAdd g i), fun i => line.rhs.mask (Fin.castAdd g i), ?_⟩
        have hfun : (MCProgram.gate prev line).gateFun (Fin.last g) =
            fun x => (line.lhs.const + dotProduct (fun i => line.lhs.mask (Fin.castAdd g i)) x) *
                     (line.rhs.const + dotProduct (fun i => line.rhs.mask (Fin.castAdd g i)) x) := by
          ext x
          rw [MCProgram.gateFun_eq_mul]
          simp only [MCProgram.gateLhs, MCProgram.gateRhs, Fin.lastCases_last, Pi.mul_apply,
            MCAffine.eval, Fin.sum_univ_add, dotProduct]
          have hL0 : (∑ u : Fin g, line.lhs.mask (Fin.natAdd n u) * prev.allWires x (Fin.natAdd n u)) = 0 :=
            Finset.sum_eq_zero fun u _ => by rw [(hline u).1, zero_mul]
          have hR0 : (∑ u : Fin g, line.rhs.mask (Fin.natAdd n u) * prev.allWires x (Fin.natAdd n u)) = 0 :=
            Finset.sum_eq_zero fun u _ => by rw [(hline u).2, zero_mul]
          rw [hL0, hR0, add_zero, add_zero]
          congr 1 <;> [congr 1; congr 1] <;>
            exact Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd]
        rw [hfun]
        exact polarMat_aff_mul _ _ _ _
      · intro r
        rcases depth1Program_gateFun_polarMat prev hprev r with ⟨u, v, huv⟩
        refine ⟨u, v, ?_⟩
        have heq : (MCProgram.gate prev line).gateFun r.castSucc = prev.gateFun r := by
          ext x; simp only [MCProgram.gateFun]
          have hc : Fin.natAdd n r.castSucc = (Fin.natAdd n r).castSucc := by ext; simp
          rw [hc, MCProgram.allWires_castSucc]
        rw [heq]; exact huv

/-- Characterization of `HasDepth1QMC F k` via alternating polar-matrix wedge spans. -/
theorem hasDepth1QMC_iff_polarMat_span {n m k : ℕ} {F : Fin m → BFun n} (hF : ∀ j, IsQuad (F j)) :
    HasDepth1QMC F k ↔
      ∃ u v : Fin k → Vec n, ∀ j : Fin m,
        polarMat (F j) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin k => wedgeMat (u t) (v t)) := by
  constructor
  · rintro ⟨C, rfl, hd1, hcomp⟩
    have hex : ∀ t : Fin C.mcSize, ∃ p : Vec n × Vec n, polarMat (C.program.gateFun t) = wedgeMat p.1 p.2 := by
      intro t; rcases depth1Program_gateFun_polarMat C.program hd1 t with ⟨u, v, huv⟩; exact ⟨(u, v), huv⟩
    choose p hp using hex
    refine ⟨fun t => (p t).1, fun t => (p t).2, fun j => ?_⟩
    have hFj : F j = fun x => (C.outputs j).eval (C.program.allWires x) := funext fun x => (hcomp x j).symm
    have hmem := affine_eval_mem_wireSpan C.program (C.outputs j)
    rw [← hFj] at hmem
    rcases Submodule.mem_sup.mp hmem with ⟨aff, haff, gpart, hgpart, hEq⟩
    rw [← hEq, polarMat_add, ((isAffine_iff_isQuad_polarMat_zero aff).mp haff).2, zero_add]
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => by rw [polarMat_add]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 => by rw [polarMat_smul]; exact Submodule.smul_mem _ c h1)
      hgpart
    rintro _ ⟨t, _, rfl⟩
    rw [hp t]; exact Submodule.subset_span ⟨t, rfl⟩
  · rintro ⟨u, v, hspan⟩
    let P := depth1ProgramOfWedges u v
    have hex_out : ∀ j : Fin m, ∃ a : MCAffine (n + k), ∀ x, a.eval (P.allWires x) = F j x := by
      intro j
      have hmem := hspan j
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      let q : BFun n := ∑ t : Fin k, c t • P.gateFun t
      have hq_quad : IsQuad q := isQuad_sum Finset.univ _ fun t _ => by
        refine isQuad_smul (c t) ?_
        have hgt : P.gateFun t = (fun x => dotProduct (u t) x) * (fun x => dotProduct (v t) x) :=
          funext fun x => depth1ProgramOfWedges_gateFun u v t x
        rw [hgt]
        exact isAffine_mul_isQuad ⟨0, u t, fun x => by simp⟩ ⟨0, v t, fun x => by simp⟩
      have hq_mat : polarMat q = polarMat (F j) := by
        have hsum_pm : ∀ (s : Finset (Fin k)),
            polarMat (∑ t ∈ s, c t • P.gateFun t) = ∑ t ∈ s, c t • polarMat (P.gateFun t) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp [polarMat_zero]
          | insert a s ha ih => rw [Finset.sum_insert ha, polarMat_add, polarMat_smul, ih, Finset.sum_insert ha]
        rw [hsum_pm, ← hc]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        have hgt : P.gateFun t = fun x => (0 + dotProduct (u t) x) * (0 + dotProduct (v t) x) :=
          funext fun x => by simp [P, depth1ProgramOfWedges_gateFun u v t x]
        rw [hgt, polarMat_aff_mul]
      have hdiff_aff : IsAffine (F j + q) :=
        (isAffine_iff_isQuad_polarMat_zero _).mpr ⟨isQuad_add (hF j) hq_quad, by
          rw [polarMat_add, hq_mat]; ext p r; exact zmod2_add_self _⟩
      rcases hdiff_aff with ⟨c₀, w, hw⟩
      refine ⟨⟨c₀, Fin.append w c⟩, fun x => ?_⟩
      simp only [MCAffine.eval, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
      have h1 : (∑ i : Fin n, w i * P.allWires x (Fin.castAdd k i)) = dotProduct w x := by
        unfold dotProduct; exact Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd]
      have h2 : (∑ t : Fin k, c t * P.allWires x (Fin.natAdd n t)) = q x := by
        simp [q, MCProgram.gateFun]
      rw [h1, h2]
      have hx := hw x
      simp only [Pi.add_apply] at hx
      calc c₀ + (dotProduct w x + q x) = (c₀ + dotProduct w x) + q x := by ring
        _ = (F j x + q x) + q x := by rw [← hx]
        _ = F j x := by rw [add_assoc, zmod2_add_self, add_zero]
    choose outs houts using hex_out
    exact ⟨⟨k, P, outs⟩, rfl, depth1ProgramOfWedges_isDepth1 u v, fun x j => houts j x⟩

lemma hasDepth1QMC_mono {n m k₁ k₂ : ℕ} {F : Fin m → BFun n} (hF : ∀ j, IsQuad (F j))
    (hk : k₁ ≤ k₂) (h : HasDepth1QMC F k₁) : HasDepth1QMC F k₂ := by
  rw [hasDepth1QMC_iff_polarMat_span hF] at h ⊢
  rcases h with ⟨u, v, hsp⟩
  let u' : Fin k₂ → Vec n := fun t => if ht : t.val < k₁ then u ⟨t.val, ht⟩ else 0
  let v' : Fin k₂ → Vec n := fun t => if ht : t.val < k₁ then v ⟨t.val, ht⟩ else 0
  refine ⟨u', v', fun j => ?_⟩
  refine (Submodule.span_mono ?_) (hsp j)
  rintro _ ⟨t, rfl⟩
  exact ⟨⟨t.val, lt_of_lt_of_le t.isLt hk⟩, by simp [u', v', t.isLt]⟩

/-! ## Section 2: Elementary Fourier-Collapse Laws over `𝔽₂` -/

/-- **Law 1 (Degree-`≤ 2` Product Closure):** if `A, B, A * B` are quadratic, then
`quadRank (A * B + a • A + b • B) ≤ 2` for some `a, b ∈ 𝔽₂`. -/
theorem deg2_product_polar_rank_le_2 {n : ℕ} {A B : BFun n}
    (hA : IsQuad A) (hB : IsQuad B) (hAB : IsQuad (A * B)) :
    ∃ a b : ZMod 2, quadRank (A * B + a • A + b • B) ≤ 2 := by
  suffices ∃ a b : ZMod 2, quadRank (A * B + a • A + b • B) < 4 by
    rcases this with ⟨a, b, h⟩; exact ⟨a, b, quadRank_le_two_of_lt_four h⟩
  by_contra hall; push Not at hall
  have h00 := four_mul_abs_biasSum_le_of_quadRank_ge_four hAB (by simpa using hall 0 0)
  have h10 := four_mul_abs_biasSum_le_of_quadRank_ge_four (isQuad_add hAB hA) (by simpa using hall 1 0)
  have h01 := four_mul_abs_biasSum_le_of_quadRank_ge_four (isQuad_add hAB hB) (by simpa using hall 0 1)
  have h11 := four_mul_abs_biasSum_le_of_quadRank_ge_four
    (isQuad_add (isQuad_add hAB hA) hB) (by simpa using hall 1 1)
  have hpt : ∀ a b : ZMod 2, (2 : ℤ) =
      chi (a * b) + chi (a * b + a) + chi (a * b + b) - chi (a * b + a + b) := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hid : 2 * (2 : ℤ) ^ n =
      biasSum (A * B) + biasSum (A * B + A) + biasSum (A * B + B) - biasSum (A * B + A + B) := by
    calc 2 * (2 : ℤ) ^ n = ∑ _x : Vec n, (2 : ℤ) := by simp [Fintype.card_pi, ZMod.card, mul_comm]
      _ = ∑ x : Vec n, (chi ((A * B) x) + chi ((A * B + A) x) + chi ((A * B + B) x) -
            chi ((A * B + A + B) x)) := Finset.sum_congr rfl fun x _ => by
            simpa [Pi.mul_apply, Pi.add_apply] using hpt (A x) (B x)
      _ = _ := by simp only [biasSum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  linarith [le_abs_self (biasSum (A * B)), le_abs_self (biasSum (A * B + A)),
            le_abs_self (biasSum (A * B + B)), neg_le_abs (biasSum (A * B + A + B))]

/-- **Law 2 (Nested Depth-2 Collapse):** if `P₁, Q₁, P₂, Q₂` and `(P₁ * Q₁ + P₂) * Q₂` are quadratic,
then `quadRank ((P₁ * Q₁ + P₂) * Q₂ + c₁•P₁ + c₂•Q₁ + c₃•P₂ + c₄•Q₂) ≤ 2` for some `c₁..c₄`. -/
theorem nested_depth2_polar_rank_le_2 {n : ℕ} {P₁ Q₁ P₂ Q₂ : BFun n}
    (hP₁ : IsQuad P₁) (hQ₁ : IsQuad Q₁) (hP₂ : IsQuad P₂) (hQ₂ : IsQuad Q₂)
    (hg : IsQuad ((P₁ * Q₁ + P₂) * Q₂)) :
    ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      quadRank ((P₁ * Q₁ + P₂) * Q₂ + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) ≤ 2 := by
  suffices ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      quadRank ((P₁ * Q₁ + P₂) * Q₂ + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) < 4 by
    rcases this with ⟨c₁, c₂, c₃, c₄, h⟩; exact ⟨c₁, c₂, c₃, c₄, quadRank_le_two_of_lt_four h⟩
  set g := (P₁ * Q₁ + P₂) * Q₂
  by_contra hall; push Not at hall
  have hterm : ∀ c₁ c₂ c₃ c₄ : ZMod 2,
      4 * |biasSum (g + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂)| ≤ (2 : ℤ) ^ n := by
    intro c₁ c₂ c₃ c₄
    exact four_mul_abs_biasSum_le_of_quadRank_ge_four
      (isQuad_add (isQuad_add (isQuad_add (isQuad_add hg (isQuad_smul c₁ hP₁))
        (isQuad_smul c₂ hQ₁)) (isQuad_smul c₃ hP₂)) (isQuad_smul c₄ hQ₂)) (hall c₁ c₂ c₃ c₄)
  have hpt : ∀ (p1 q1 p2 q2 : ZMod 2),
      let gv := (p1 * q1 + p2) * q2
      (4 : ℤ) = 2 * chi gv + 2 * chi (gv + q2)
        + chi (gv + p2) + chi (gv + p1 + p2) + chi (gv + q1 + p2) - chi (gv + p1 + q1 + p2)
        - chi (gv + p2 + q2) - chi (gv + p1 + p2 + q2) - chi (gv + q1 + p2 + q2)
        + chi (gv + p1 + q1 + p2 + q2) := by
    intro p1 q1 p2 q2
    fin_cases p1 <;> fin_cases q1 <;> fin_cases p2 <;> fin_cases q2 <;> decide
  have hsum : 4 * (2 : ℤ) ^ n =
      2 * biasSum g + 2 * biasSum (g + Q₂) +
      biasSum (g + P₂) + biasSum (g + P₁ + P₂) + biasSum (g + Q₁ + P₂) -
      biasSum (g + P₁ + Q₁ + P₂) - biasSum (g + P₂ + Q₂) -
      biasSum (g + P₁ + P₂ + Q₂) - biasSum (g + Q₁ + P₂ + Q₂) +
      biasSum (g + P₁ + Q₁ + P₂ + Q₂) := by
    calc 4 * (2 : ℤ) ^ n = ∑ _x : Vec n, (4 : ℤ) := by simp [Fintype.card_pi, ZMod.card, mul_comm]
      _ = ∑ x : Vec n, (2 * chi (g x) + 2 * chi (g x + Q₂ x)
            + chi (g x + P₂ x) + chi (g x + P₁ x + P₂ x) + chi (g x + Q₁ x + P₂ x)
            - chi (g x + P₁ x + Q₁ x + P₂ x)
            - chi (g x + P₂ x + Q₂ x) - chi (g x + P₁ x + P₂ x + Q₂ x)
            - chi (g x + Q₁ x + P₂ x + Q₂ x) + chi (g x + P₁ x + Q₁ x + P₂ x + Q₂ x)) :=
          Finset.sum_congr rfl fun x _ => hpt (P₁ x) (Q₁ x) (P₂ x) (Q₂ x)
      _ = _ := by
          simp only [biasSum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Pi.add_apply]
  have h1 : 4 * |biasSum g| ≤ (2 : ℤ) ^ n := by simpa using hterm 0 0 0 0
  have h2 : 4 * |biasSum (g + Q₂)| ≤ (2 : ℤ) ^ n := by simpa using hterm 0 0 0 1
  have h3 : 4 * |biasSum (g + P₂)| ≤ (2 : ℤ) ^ n := by simpa using hterm 0 0 1 0
  have h4 : 4 * |biasSum (g + P₁ + P₂)| ≤ (2 : ℤ) ^ n := by simpa using hterm 1 0 1 0
  have h5 : 4 * |biasSum (g + Q₁ + P₂)| ≤ (2 : ℤ) ^ n := by simpa using hterm 0 1 1 0
  have h6 : 4 * |biasSum (g + P₁ + Q₁ + P₂)| ≤ (2 : ℤ) ^ n := by simpa using hterm 1 1 1 0
  have h7 : 4 * |biasSum (g + P₂ + Q₂)| ≤ (2 : ℤ) ^ n := by simpa using hterm 0 0 1 1
  have h8 : 4 * |biasSum (g + P₁ + P₂ + Q₂)| ≤ (2 : ℤ) ^ n := by simpa using hterm 1 0 1 1
  have h9 : 4 * |biasSum (g + Q₁ + P₂ + Q₂)| ≤ (2 : ℤ) ^ n := by simpa using hterm 0 1 1 1
  have h10 : 4 * |biasSum (g + P₁ + Q₁ + P₂ + Q₂)| ≤ (2 : ℤ) ^ n := by simpa using hterm 1 1 1 1
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  linarith [le_abs_self (biasSum g), le_abs_self (biasSum (g + Q₂)),
            le_abs_self (biasSum (g + P₂)), le_abs_self (biasSum (g + P₁ + P₂)),
            le_abs_self (biasSum (g + Q₁ + P₂)), neg_le_abs (biasSum (g + P₁ + Q₁ + P₂)),
            neg_le_abs (biasSum (g + P₂ + Q₂)), neg_le_abs (biasSum (g + P₁ + P₂ + Q₂)),
            neg_le_abs (biasSum (g + Q₁ + P₂ + Q₂)), le_abs_self (biasSum (g + P₁ + Q₁ + P₂ + Q₂))]

/-- **Law 2B (All 4 Nested Depth-2 Reuse Variants):** for `(α, β) ≠ (0, 0)` and any `γ`,
if `(α•h + P₂) * (β•h + Q₂) + γ•h` is quadratic (with `h = P₁ * Q₁`), then it has
`quadRank ≤ 2` modulo `span{P₁, Q₁, P₂, Q₂}`. -/
theorem nested_depth2_all_variants {n : ℕ} {P₁ Q₁ P₂ Q₂ : BFun n}
    (hP₁ : IsQuad P₁) (hQ₁ : IsQuad Q₁) (hP₂ : IsQuad P₂) (hQ₂ : IsQuad Q₂)
    (α β γ : ZMod 2) (hne : α ≠ 0 ∨ β ≠ 0)
    (hg : IsQuad ((α • (P₁ * Q₁) + P₂) * (β • (P₁ * Q₁) + Q₂) + γ • (P₁ * Q₁))) :
    ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      quadRank (((α • (P₁ * Q₁) + P₂) * (β • (P₁ * Q₁) + Q₂) + γ • (P₁ * Q₁)) +
        c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) ≤ 2 := by
  set h := P₁ * Q₁
  have reduce_10 : ∀ (P Q : BFun n), IsQuad P → IsQuad Q → ∀ δ : ZMod 2,
      IsQuad ((h + P) * Q + δ • h) →
      ∃ c₁ c₂ c₃ c₄ : ZMod 2,
        quadRank (((h + P) * Q + δ • h) + c₁ • P₁ + c₂ • Q₁ + c₃ • P + c₄ • Q) ≤ 2 := by
    intro P Q hP hQ δ hq
    rcases zmod2_eq_zero_or_one δ with rfl | rfl
    · simpa using nested_depth2_polar_rank_le_2 hP₁ hQ₁ hP hQ (by simpa using hq)
    · have hid : (h + P) * Q + (1 : ZMod 2) • h = (h + P) * (Q + (fun _ => 1)) + P := by
        ext x; simp only [Pi.add_apply, Pi.mul_apply, one_smul]
        have : ∀ a b c : ZMod 2, (a + b) * c + a = (a + b) * (c + 1) + b := by
          intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
        exact this (h x) (P x) (Q x)
      have hQ1 : IsQuad (Q + fun _ => 1) := isQuad_add hQ (isQuad_const 1)
      have hq' : IsQuad ((h + P) * (Q + fun _ => 1)) := by
        have := isQuad_add hq hP
        rw [hid, add_assoc, bfun_add_self, add_zero] at this; exact this
      rcases nested_depth2_polar_rank_le_2 hP₁ hQ₁ hP hQ1 hq' with ⟨c₁, c₂, c₃, c₄, hr⟩
      refine ⟨c₁, c₂, c₃ + 1, c₄, ?_⟩
      set g' := (h + P) * (Q + fun _ => 1)
      have hpm : polarMat (((h + P) * Q + (1 : ZMod 2) • h) + c₁ • P₁ + c₂ • Q₁ + (c₃ + 1) • P + c₄ • Q) =
          polarMat (g' + c₁ • P₁ + c₂ • Q₁ + c₃ • P + c₄ • (Q + fun _ => 1)) := by
        rw [hid]
        have hconst : polarMat (c₄ • (fun _ : Vec n => (1 : ZMod 2))) = 0 :=
          ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_smul c₄ (isAffine_const 1))).2
        have heq : (g' + P + c₁ • P₁ + c₂ • Q₁ + (c₃ + 1) • P + c₄ • Q) +
            c₄ • (fun _ : Vec n => (1 : ZMod 2)) =
            g' + c₁ • P₁ + c₂ • Q₁ + c₃ • P + c₄ • (Q + fun _ => 1) := by
          ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h2 : (2 : ZMod 2) = 0 := rfl
          have : P x + (c₃ + 1) * P x = c₃ * P x := by
            calc P x + (c₃ + 1) * P x = c₃ * P x + 2 * P x := by ring
              _ = c₃ * P x := by rw [h2, zero_mul, add_zero]
          calc g' x + P x + c₁ * P₁ x + c₂ * Q₁ x + (c₃ + 1) * P x + c₄ * Q x + c₄ * 1
              = g' x + c₁ * P₁ x + c₂ * Q₁ x + (P x + (c₃ + 1) * P x) + c₄ * (Q x + 1) := by ring
            _ = _ := by rw [this]
        symm
        rw [← heq, polarMat_add, hconst, add_zero]
      unfold quadRank at hr ⊢; rw [hpm]; exact hr
  rcases zmod2_eq_zero_or_one α with rfl | rfl <;> rcases zmod2_eq_zero_or_one β with rfl | rfl
  · simp at hne
  · have hcomm : ((0 : ZMod 2) • h + P₂) * ((1 : ZMod 2) • h + Q₂) + γ • h =
        (h + Q₂) * P₂ + γ • h := by ext x; simp [Pi.mul_apply, mul_comm]
    rw [hcomm] at hg ⊢
    rcases reduce_10 Q₂ P₂ hQ₂ hP₂ γ hg with ⟨c₁, c₂, c₃, c₄, hr⟩
    refine ⟨c₁, c₂, c₄, c₃, ?_⟩
    convert hr using 2; ext x; simp only [Pi.add_apply]; ring
  · have h1 : ((1 : ZMod 2) • h + P₂) * ((0 : ZMod 2) • h + Q₂) + γ • h =
        (h + P₂) * Q₂ + γ • h := by ext x; simp
    rw [h1] at hg ⊢
    exact reduce_10 P₂ Q₂ hP₂ hQ₂ γ hg
  · have h11 : ((1 : ZMod 2) • h + P₂) * ((1 : ZMod 2) • h + Q₂) + γ • h =
        (h + P₂) * (P₂ + Q₂ + fun _ => 1) + γ • h := by
      ext x; simp only [Pi.add_apply, Pi.mul_apply, one_smul]
      have : ∀ a b c : ZMod 2, (a + b) * (a + c) = (a + b) * (b + c + 1) := by
        intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
      rw [this (h x) (P₂ x) (Q₂ x)]
    rw [h11] at hg ⊢
    have hPQ1 : IsQuad (P₂ + Q₂ + fun _ => 1) := isQuad_add (isQuad_add hP₂ hQ₂) (isQuad_const 1)
    rcases reduce_10 P₂ (P₂ + Q₂ + fun _ => 1) hP₂ hPQ1 γ hg with ⟨c₁, c₂, c₃, c₄, hr⟩
    refine ⟨c₁, c₂, c₃ + c₄, c₄, ?_⟩
    have hconst : polarMat (c₄ • (fun _ : Vec n => (1 : ZMod 2))) = 0 :=
      ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_smul c₄ (isAffine_const 1))).2
    set T := (h + P₂) * (P₂ + Q₂ + fun _ => 1) + γ • h
    have heq : (T + c₁ • P₁ + c₂ • Q₁ + (c₃ + c₄) • P₂ + c₄ • Q₂) + c₄ • (fun _ : Vec n => (1 : ZMod 2)) =
        T + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • (P₂ + Q₂ + fun _ => 1) := by
      ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    unfold quadRank at hr ⊢
    rw [show polarMat (T + c₁ • P₁ + c₂ • Q₁ + (c₃ + c₄) • P₂ + c₄ • Q₂) =
        polarMat (T + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • (P₂ + Q₂ + fun _ => 1)) by
      symm; rw [← heq, polarMat_add, hconst, add_zero]]
    exact hr

/-- **Law 3 (Strict-Bias Colliding Rank-`≤ 2` Collapse):** if `h` has a quadratic shift `qstar` with
strict `> 1/2` bias (`2^n < 2 * |biasSum (h + qstar)|`), and `h + P * Q` is quadratic (with `P, Q` quadratic),
then `quadRank ((h + P * Q) + qstar + a • P + b • Q) ≤ 2` for some `a, b ∈ 𝔽₂`. -/
theorem strict_bias_colliding_rank_le_2 {n : ℕ} {h qstar P Q : BFun n}
    (hqstar : IsQuad qstar) (hbias : (2 : ℤ) ^ n < 2 * |biasSum (h + qstar)|)
    (hP : IsQuad P) (hQ : IsQuad Q) (hcol : IsQuad (h + P * Q)) :
    ∃ a b : ZMod 2, quadRank ((h + P * Q) + qstar + a • P + b • Q) ≤ 2 := by
  set q := h + P * Q
  suffices ∃ a b : ZMod 2, quadRank (q + qstar + a • P + b • Q) < 4 by
    rcases this with ⟨a, b, hr⟩; exact ⟨a, b, quadRank_le_two_of_lt_four hr⟩
  by_contra hall; push Not at hall
  have h00 := four_mul_abs_biasSum_le_of_quadRank_ge_four (isQuad_add hcol hqstar) (by simpa using hall 0 0)
  have h10 := four_mul_abs_biasSum_le_of_quadRank_ge_four
    (isQuad_add (isQuad_add hcol hqstar) hP) (by simpa using hall 1 0)
  have h01 := four_mul_abs_biasSum_le_of_quadRank_ge_four
    (isQuad_add (isQuad_add hcol hqstar) hQ) (by simpa using hall 0 1)
  have h11 := four_mul_abs_biasSum_le_of_quadRank_ge_four
    (isQuad_add (isQuad_add (isQuad_add hcol hqstar) hP) hQ) (by simpa using hall 1 1)
  have hid : 2 * biasSum (h + qstar) =
      biasSum (q + qstar) + biasSum (q + qstar + P) + biasSum (q + qstar + Q) -
      biasSum (q + qstar + P + Q) := by
    have hpt : ∀ x : Vec n, 2 * chi ((h + qstar) x) =
        chi ((q + qstar) x) + chi ((q + qstar + P) x) + chi ((q + qstar + Q) x) -
        chi ((q + qstar + P + Q) x) := by
      intro x
      have hhq : (h + qstar) x = (q + qstar) x + P x * Q x := by
        dsimp only [q]
        simp only [Pi.add_apply, Pi.mul_apply]
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc h x + qstar x = h x + qstar x + 2 * (P x * Q x) := by rw [h2, zero_mul, add_zero]
          _ = (h x + P x * Q x + qstar x) + P x * Q x := by ring
      rw [hhq, chi_add]
      have hmul := congr_arg (fun t => chi ((q + qstar) x) * t) (two_mul_chi_mul (P x) (Q x))
      have hL : chi ((q + qstar) x) * (2 * chi (P x * Q x)) =
          2 * (chi ((q + qstar) x) * chi (P x * Q x)) := by ring
      rw [hL] at hmul; rw [hmul]; simp only [Pi.add_apply, chi_add]; ring
    calc 2 * biasSum (h + qstar) = ∑ x : Vec n, 2 * chi ((h + qstar) x) := by rw [biasSum, Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_congr rfl fun x _ => hpt x]
          simp only [biasSum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have habs : 2 * |biasSum (h + qstar)| ≤
      |biasSum (q + qstar)| + |biasSum (q + qstar + P)| + |biasSum (q + qstar + Q)| +
      |biasSum (q + qstar + P + Q)| := by
    have h2 : 2 * |biasSum (h + qstar)| = |2 * biasSum (h + qstar)| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    rw [h2, hid]
    calc |biasSum (q + qstar) + biasSum (q + qstar + P) + biasSum (q + qstar + Q) -
            biasSum (q + qstar + P + Q)|
        ≤ |biasSum (q + qstar) + biasSum (q + qstar + P) + biasSum (q + qstar + Q)| +
            |biasSum (q + qstar + P + Q)| := abs_sub _ _
      _ ≤ |biasSum (q + qstar) + biasSum (q + qstar + P)| + |biasSum (q + qstar + Q)| +
            |biasSum (q + qstar + P + Q)| := by
            linarith [abs_add_le (biasSum (q + qstar) + biasSum (q + qstar + P)) (biasSum (q + qstar + Q))]
      _ ≤ _ := by linarith [abs_add_le (biasSum (q + qstar)) (biasSum (q + qstar + P))]
  linarith

lemma two_mul_card_affine_halfspace {n : ℕ} (c : ZMod 2) {u : Vec n} (hu : u ≠ 0) :
    2 * ((Finset.univ.filter fun x : Vec n => c + dotProduct u x = 1).card : ℤ) = (2 : ℤ) ^ n := by
  have hsum : biasSum (fun x => c + dotProduct u x) = 0 := by
    unfold biasSum; simp_rw [chi_add]; rw [← Finset.mul_sum, sum_chi_dotProduct']; simp [hu]
  have hsplit : biasSum (fun x => c + dotProduct u x) =
      (2 : ℤ) ^ n - 2 * ((Finset.univ.filter fun x : Vec n => c + dotProduct u x = 1).card : ℤ) := by
    have hpt : ∀ x : Vec n, chi (c + dotProduct u x) =
        1 - if c + dotProduct u x = 1 then (2 : ℤ) else 0 := by
      intro x
      rcases zmod2_eq_zero_or_one (c + dotProduct u x) with h | h <;> simp [h, chi_zero, chi_one]
    unfold biasSum
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp [Fintype.card_pi, ZMod.card]; ring
  linarith

/-- **Halfspace Parseval Strict-Bias Lemma:** for any nonconstant affine `L = c + u ⬝ᵥ x` (`u ≠ 0`)
and any `f`, there exists affine `m` such that `q_* := L * m` (`quadRank ≤ 2`) satisfies
`2^n < 2 * |biasSum (L * f + L * m)|`. -/
lemma exists_affine_strict_bias_on_halfspace {n : ℕ} (c : ZMod 2) {u : Vec n} (hu : u ≠ 0)
    (f : BFun n) :
    ∃ m : BFun n, IsAffine m ∧
      (2 : ℤ) ^ n < 2 * biasSum ((fun x => c + dotProduct u x) * (f + m)) := by
  classical
  let L : BFun n := fun x => c + dotProduct u x
  let H : Finset (Vec n) := Finset.univ.filter fun x => L x = 1
  have hH_card : 2 * (H.card : ℤ) = (2 : ℤ) ^ n := two_mul_card_affine_halfspace c hu
  have hH_pos : (0 : ℤ) < (H.card : ℤ) := by
    have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    linarith
  have hparseval : (∑ v : Vec n, (∑ x ∈ H, chi (f x + dotProduct v x)) ^ 2) =
      (H.card : ℤ) * (2 : ℤ) ^ n := by
    have hterm : ∀ v : Vec n, (∑ x ∈ H, chi (f x + dotProduct v x)) ^ 2 =
        ∑ x ∈ H, ∑ y ∈ H, chi (f x + f y) * chi (dotProduct (x + y) v) := by
      intro v; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      rw [dotProduct_comm (x + y) v, dotProduct_add, chi_add, chi_add, chi_add, chi_add]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    trans (∑ x ∈ H, ∑ y ∈ H, chi (f x + f y) * ∑ v : Vec n, chi (dotProduct (x + y) v))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    · simp_rw [sum_chi_dotProduct']
      trans (∑ _x ∈ H, (2 : ℤ) ^ n)
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_eq_single x]
        · simp [vec_add_self, zmod2_add_self, chi_zero]
        · intro y _ hy
          have hne : x + y ≠ 0 := by
            intro h; apply hy
            calc y = (x + y) + x := by rw [add_comm x y, add_assoc, vec_add_self, add_zero]
              _ = x := by rw [h, zero_add]
          simp [hne]
        · intro h; exact (h hx).elim
      · rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_pos : (0 : ℤ) < ∑ v : Vec n, (∑ x ∈ H, chi (f x + dotProduct v x)) ^ 2 := by
    rw [hparseval]; positivity
  obtain ⟨v, _, hv⟩ : ∃ v ∈ (Finset.univ : Finset (Vec n)),
      0 < (∑ x ∈ H, chi (f x + dotProduct v x)) ^ 2 := by
    by_contra h; push Not at h
    have := Finset.sum_nonpos fun v hv => h v hv
    linarith
  have hv_ne : (∑ x ∈ H, chi (f x + dotProduct v x)) ≠ 0 := by intro h0; rw [h0] at hv; norm_num at hv
  have hpos_m : ∃ d : ZMod 2, 0 < ∑ x ∈ H, chi (f x + (d + dotProduct v x)) := by
    rcases lt_or_gt_of_ne hv_ne with hlt | hgt
    · refine ⟨1, ?_⟩
      have hflip : (∑ x ∈ H, chi (f x + (1 + dotProduct v x))) =
          -(∑ x ∈ H, chi (f x + dotProduct v x)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have : f x + (1 + dotProduct v x) = (f x + dotProduct v x) + 1 := by ring
        rw [this, chi_add, chi_one]; ring
      linarith
    · exact ⟨0, by simpa using hgt⟩
  rcases hpos_m with ⟨d, hd⟩
  let m : BFun n := fun x => d + dotProduct v x
  refine ⟨m, ⟨d, v, fun _ => rfl⟩, ?_⟩
  have hsplit : biasSum (L * (f + m)) =
      (∑ x ∈ H, chi (f x + m x)) + (∑ x ∈ Finset.univ.filter (fun x => ¬ L x = 1), (1 : ℤ)) := by
    unfold biasSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Vec n => L x = 1)]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp [Pi.mul_apply, Pi.add_apply, (Finset.mem_filter.mp hx).2]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hLx : L x ≠ 1 := (Finset.mem_filter.mp hx).2
      have hL0 : L x = 0 := by rcases zmod2_eq_zero_or_one (L x) with h0 | h1; exact h0; exact (hLx h1).elim
      simp [Pi.mul_apply, hL0, chi_zero]
  have hcomp_card : ((Finset.univ.filter fun x : Vec n => ¬ L x = 1).card : ℤ) + (H.card : ℤ) =
      (2 : ℤ) ^ n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vec n))) (p := fun x => L x = 1)
    have htot : (Finset.univ : Finset (Vec n)).card = 2 ^ n := by simp [Fintype.card_pi, ZMod.card]
    have hnat : (Finset.univ.filter fun x : Vec n => ¬ L x = 1).card + H.card = 2 ^ n := by dsimp [H]; omega
    exact_mod_cast hnat
  have hcomp_sum : (∑ _x ∈ Finset.univ.filter (fun x : Vec n => ¬ L x = 1), (1 : ℤ)) =
      ((Finset.univ.filter fun x : Vec n => ¬ L x = 1).card : ℤ) := by simp
  rw [hsplit, hcomp_sum]; linarith

/-- **Bent-Product Zero-Wedge Strict-Bias Lemma:** whenever `biasSum P ≠ 0`, one of the four
zero-extra-wedge shifts `q_* = a • P + b • Q` gives strict `> 1/2` bias for `P * Q + q_*`! -/
lemma bent_product_strict_bias {n : ℕ} {P Q : BFun n} (hP : biasSum P ≠ 0) :
    ∃ a b : ZMod 2, (2 : ℤ) ^ n < 2 * |biasSum (P * Q + a • P + b • Q)| := by
  have hpt1 : ∀ p q : ZMod 2, chi (p * q) + chi (p * q + p) = 1 + chi p := by
    intro p q; fin_cases p <;> fin_cases q <;> decide
  have hpt2 : ∀ p q : ZMod 2, chi (p * q + q) - chi (p * q + p + q) = 1 - chi p := by
    intro p q; fin_cases p <;> fin_cases q <;> decide
  have hid1 : biasSum (P * Q) + biasSum (P * Q + P) = (2 : ℤ) ^ n + biasSum P := by
    unfold biasSum; rw [← Finset.sum_add_distrib]
    trans (∑ x : Vec n, (1 + chi (P x)))
    · exact Finset.sum_congr rfl fun x _ => hpt1 (P x) (Q x)
    · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp [Fintype.card_pi, ZMod.card]
  have hid2 : biasSum (P * Q + Q) - biasSum (P * Q + P + Q) = (2 : ℤ) ^ n - biasSum P := by
    unfold biasSum; rw [← Finset.sum_sub_distrib]
    trans (∑ x : Vec n, (1 - chi (P x)))
    · exact Finset.sum_congr rfl fun x _ => hpt2 (P x) (Q x)
    · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      simp [Fintype.card_pi, ZMod.card]
  rcases lt_or_gt_of_ne hP with hlt | hgt
  · by_cases h1 : (2 : ℤ) ^ n < 2 * |biasSum (P * Q + Q)|
    · exact ⟨0, 1, by simpa using h1⟩
    · refine ⟨1, 1, ?_⟩
      have := le_abs_self (biasSum (P * Q + Q))
      have := neg_le_abs (biasSum (P * Q + P + Q))
      simpa using (by linarith : (2 : ℤ) ^ n < 2 * |biasSum (P * Q + P + Q)|)
  · by_cases h1 : (2 : ℤ) ^ n < 2 * |biasSum (P * Q)|
    · exact ⟨0, 0, by simpa using h1⟩
    · refine ⟨1, 0, ?_⟩
      have := le_abs_self (biasSum (P * Q))
      have := le_abs_self (biasSum (P * Q + P))
      simpa using (by linarith : (2 : ℤ) ^ n < 2 * |biasSum (P * Q + P)|)

/-! ## Section 3: Helper-Terminal Rank-Jump Partition & Integer Backward-Expansion DP -/

/-- Exact integer DP upper-bounding the L1 character expansion of `s · H` over `j` helpers. -/
def dpStep {j : ℕ} (u v : Vec j) (prev : Vec j → ℕ) : Vec (j + 1) → ℕ :=
  fun s =>
    let s' : Vec j := fun i => s i.castSucc
    if s (Fin.last j) = 0 then
      2 * prev s'
    else
      prev s' + prev (s' + u) + prev (s' + v) + prev (s' + u + v)

def dpEval : ∀ {h : ℕ}, (∀ j : Fin h, Vec j.val × Vec j.val) → (k : ℕ) → k ≤ h → Vec k → ℕ
  | _, _, 0, _, _ => 1
  | _h, uv, k + 1, hk, s =>
      let prev := dpEval uv k (Nat.le_of_succ_le hk)
      let p := uv ⟨k, hk⟩
      dpStep p.1 p.2 prev s

lemma dpEval_le_pow {h : ℕ} (uv : ∀ j : Fin h, Vec j.val × Vec j.val) :
    ∀ (k : ℕ) (hk : k ≤ h) (s : Vec k), dpEval uv k hk s ≤ 4 ^ k
  | 0, _, _ => by simp [dpEval]
  | k + 1, hk, s => by
      simp only [dpEval, dpStep]
      have ih := dpEval_le_pow uv k (Nat.le_of_succ_le hk)
      split_ifs
      · have h1 := ih (fun i => s i.castSucc)
        calc 2 * dpEval uv k (Nat.le_of_succ_le hk) (fun i => s i.castSucc)
            ≤ 2 * 4 ^ k := by omega
          _ ≤ 4 ^ (k + 1) := by rw [pow_succ]; omega
      · have h1 := ih (fun i => s i.castSucc)
        have h2 := ih ((fun i => s i.castSucc) + (uv ⟨k, hk⟩).1)
        have h3 := ih ((fun i => s i.castSucc) + (uv ⟨k, hk⟩).2)
        have h4 := ih ((fun i => s i.castSucc) + (uv ⟨k, hk⟩).1 + (uv ⟨k, hk⟩).2)
        have hsum : dpEval uv k (Nat.le_of_succ_le hk) (fun i => s i.castSucc) +
            dpEval uv k (Nat.le_of_succ_le hk) ((fun i => s i.castSucc) + (uv ⟨k, hk⟩).1) +
            dpEval uv k (Nat.le_of_succ_le hk) ((fun i => s i.castSucc) + (uv ⟨k, hk⟩).2) +
            dpEval uv k (Nat.le_of_succ_le hk) ((fun i => s i.castSucc) + (uv ⟨k, hk⟩).1 + (uv ⟨k, hk⟩).2) ≤
            4 * 4 ^ k := by linarith
        calc _ ≤ 4 * 4 ^ k := hsum
          _ = 4 ^ (k + 1) := by rw [pow_succ]; ring

lemma dpEval_last_zero {h : ℕ} (uv : ∀ j : Fin h, Vec j.val × Vec j.val)
    {k : ℕ} (hk : k + 1 ≤ h) (s : Vec (k + 1)) (hs : s (Fin.last k) = 0) :
    dpEval uv (k + 1) hk s = 2 * dpEval uv k (Nat.le_of_succ_le hk) (fun i => s i.castSucc) := by
  simp [dpEval, dpStep, hs]

/-- **Core Integer Backward-Expansion Lemma:**
Given `k` helpers `H_0, ..., H_{k-1}` recursively defined over a base subspace `W : Submodule (ZMod 2) (BFun n)`
by `H_j = (∑_{r < j} u_{j,r} H_r + α_j) * (∑_{r < j} v_{j,r} H_r + β_j)` (`α_j, β_j ∈ W`),
for any `f : BFun n` whose shift `f + w` satisfies `|biasSum (f + w)| ≤ B` for ALL `w ∈ W`,
and for EVERY `s : Vec k` and `w₀ ∈ W`:
$$2^k \cdot \left|\operatorname{biasSum}\!\left(f + w_0 + \sum_{r < k} s_r H_r\right)\right| \le \operatorname{dpEval}(uv, k, s) \cdot B.$$ -/
lemma backward_dp_bias_bound {n h : ℕ} (W : Submodule (ZMod 2) (BFun n))
    (H : Fin h → BFun n)
    (uv : ∀ j : Fin h, Vec j.val × Vec j.val)
    (hH : ∀ j : Fin h, ∃ α β : BFun n, α ∈ W ∧ β ∈ W ∧
      H j = (∑ r : Fin j.val, (uv j).1 r • H ⟨r.val, lt_trans r.isLt j.isLt⟩ + α) *
            (∑ r : Fin j.val, (uv j).2 r • H ⟨r.val, lt_trans r.isLt j.isLt⟩ + β))
    {f : BFun n} {B : ℤ} (hB : 0 ≤ B)
    (hf : ∀ w ∈ W, |biasSum (f + w)| ≤ B) :
    ∀ (k : ℕ) (hk : k ≤ h) (s : Vec k) (w₀ : BFun n), w₀ ∈ W →
      (2 : ℤ) ^ k * |biasSum (f + w₀ + ∑ r : Fin k, s r • H ⟨r.val, lt_of_lt_of_le r.isLt hk⟩)| ≤
        (dpEval uv k hk s : ℤ) * B
  | 0, _, _, w₀, hw₀ => by
      simpa [dpEval] using hf w₀ hw₀
  | k + 1, hk, s, w₀, hw₀ => by
      let jk : Fin h := ⟨k, hk⟩
      let s' : Vec k := fun i => s i.castSucc
      have hsplit : (∑ r : Fin (k + 1), s r • H ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) =
          (∑ r : Fin k, s' r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩) +
          s (Fin.last k) • H jk := by
        rw [Fin.sum_univ_castSucc]; rfl
      rw [hsplit]
      by_cases hsl : s (Fin.last k) = 0
      · rw [hsl, zero_smul, add_zero, dpEval_last_zero uv hk s hsl]
        have ih := backward_dp_bias_bound W H uv hH hB hf k (Nat.le_of_succ_le hk) s' w₀ hw₀
        push_cast
        calc (2 : ℤ) ^ (k + 1) * |biasSum (f + w₀ + ∑ r : Fin k, s' r • H ⟨r.val, _⟩)|
            = 2 * ((2 : ℤ) ^ k * |biasSum (f + w₀ + ∑ r : Fin k, s' r • H ⟨r.val, _⟩)|) := by
              rw [pow_succ]; ring
          _ ≤ 2 * ((dpEval uv k (Nat.le_of_succ_le hk) s' : ℤ) * B) := by linarith
          _ = 2 * (dpEval uv k (Nat.le_of_succ_le hk) s' : ℤ) * B := by ring
      · have hsl1 : s (Fin.last k) = 1 := by
          rcases zmod2_eq_zero_or_one (s (Fin.last k)) with h0 | h1
          · exact (hsl h0).elim
          · exact h1
        rw [hsl1, one_smul]
        rcases hH jk with ⟨α, β, hα, hβ, hHk⟩
        let u := (uv jk).1
        let v := (uv jk).2
        let S0 : BFun n := ∑ r : Fin k, s' r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩
        let P : BFun n := ∑ r : Fin k, u r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩ + α
        let Q : BFun n := ∑ r : Fin k, v r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩ + β
        have hPeq : H jk = P * Q := hHk
        have h2bias : 2 * biasSum (f + w₀ + (S0 + H jk)) =
            biasSum (f + w₀ + S0) + biasSum (f + w₀ + S0 + P) +
            biasSum (f + w₀ + S0 + Q) - biasSum (f + w₀ + S0 + P + Q) := by
          rw [hPeq]
          have hpt : ∀ x : Vec n, 2 * chi ((f + w₀ + (S0 + P * Q)) x) =
              chi ((f + w₀ + S0) x) + chi ((f + w₀ + S0 + P) x) +
              chi ((f + w₀ + S0 + Q) x) - chi ((f + w₀ + S0 + P + Q) x) := by
            intro x
            have harg : (f + w₀ + (S0 + P * Q)) x = (f + w₀ + S0) x + P x * Q x := by
              simp only [Pi.add_apply, Pi.mul_apply]; ring
            rw [harg, chi_add]
            have hm := congr_arg (fun t => chi ((f + w₀ + S0) x) * t) (two_mul_chi_mul (P x) (Q x))
            have hL : chi ((f + w₀ + S0) x) * (2 * chi (P x * Q x)) =
                2 * (chi ((f + w₀ + S0) x) * chi (P x * Q x)) := by ring
            rw [hL] at hm; rw [hm]; simp only [Pi.add_apply, chi_add]; ring
          calc 2 * biasSum (f + w₀ + (S0 + P * Q))
              = ∑ x : Vec n, 2 * chi ((f + w₀ + (S0 + P * Q)) x) := by rw [biasSum, Finset.mul_sum]
            _ = _ := by
                rw [Finset.sum_congr rfl fun x _ => hpt x]
                simp only [biasSum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have habs : 2 * |biasSum (f + w₀ + (S0 + H jk))| ≤
            |biasSum (f + w₀ + S0)| + |biasSum (f + w₀ + S0 + P)| +
            |biasSum (f + w₀ + S0 + Q)| + |biasSum (f + w₀ + S0 + P + Q)| := by
          have h2 : 2 * |biasSum (f + w₀ + (S0 + H jk))| = |2 * biasSum (f + w₀ + (S0 + H jk))| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
          rw [h2, h2bias]
          calc |biasSum (f + w₀ + S0) + biasSum (f + w₀ + S0 + P) + biasSum (f + w₀ + S0 + Q) -
                  biasSum (f + w₀ + S0 + P + Q)|
              ≤ |biasSum (f + w₀ + S0) + biasSum (f + w₀ + S0 + P) + biasSum (f + w₀ + S0 + Q)| +
                  |biasSum (f + w₀ + S0 + P + Q)| := abs_sub _ _
            _ ≤ |biasSum (f + w₀ + S0) + biasSum (f + w₀ + S0 + P)| + |biasSum (f + w₀ + S0 + Q)| +
                  |biasSum (f + w₀ + S0 + P + Q)| := by
                  linarith [abs_add_le (biasSum (f + w₀ + S0) + biasSum (f + w₀ + S0 + P)) (biasSum (f + w₀ + S0 + Q))]
            _ ≤ _ := by linarith [abs_add_le (biasSum (f + w₀ + S0)) (biasSum (f + w₀ + S0 + P))]
        have hsum_add : ∀ a b : Vec k,
            (∑ r : Fin k, a r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩) +
            (∑ r : Fin k, b r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩) =
            ∑ r : Fin k, (a + b) r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩ := by
          intro a b; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [← add_smul]; rfl
        have hterm0 : (2 : ℤ) ^ k * |biasSum (f + w₀ + S0)| ≤
            (dpEval uv k (Nat.le_of_succ_le hk) s' : ℤ) * B :=
          backward_dp_bias_bound W H uv hH hB hf k (Nat.le_of_succ_le hk) s' w₀ hw₀
        have hterm1 : (2 : ℤ) ^ k * |biasSum (f + w₀ + S0 + P)| ≤
            (dpEval uv k (Nat.le_of_succ_le hk) (s' + u) : ℤ) * B := by
          have heq : f + w₀ + S0 + P =
              f + (w₀ + α) + ∑ r : Fin k, (s' + u) r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩ := by
            rw [← hsum_add s' u]; dsimp only [S0, P]; abel
          rw [heq]
          exact backward_dp_bias_bound W H uv hH hB hf k (Nat.le_of_succ_le hk) (s' + u) (w₀ + α)
            (W.add_mem hw₀ hα)
        have hterm2 : (2 : ℤ) ^ k * |biasSum (f + w₀ + S0 + Q)| ≤
            (dpEval uv k (Nat.le_of_succ_le hk) (s' + v) : ℤ) * B := by
          have heq : f + w₀ + S0 + Q =
              f + (w₀ + β) + ∑ r : Fin k, (s' + v) r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩ := by
            rw [← hsum_add s' v]; dsimp only [S0, Q]; abel
          rw [heq]
          exact backward_dp_bias_bound W H uv hH hB hf k (Nat.le_of_succ_le hk) (s' + v) (w₀ + β)
            (W.add_mem hw₀ hβ)
        have hterm3 : (2 : ℤ) ^ k * |biasSum (f + w₀ + S0 + P + Q)| ≤
            (dpEval uv k (Nat.le_of_succ_le hk) (s' + u + v) : ℤ) * B := by
          have heq : f + w₀ + S0 + P + Q =
              f + (w₀ + α + β) + ∑ r : Fin k, (s' + u + v) r • H ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hk)⟩ := by
            rw [← hsum_add (s' + u) v, ← hsum_add s' u]; dsimp only [S0, P, Q]; abel
          rw [heq]
          exact backward_dp_bias_bound W H uv hH hB hf k (Nat.le_of_succ_le hk) (s' + u + v) (w₀ + α + β)
            (W.add_mem (W.add_mem hw₀ hα) hβ)
        have hdp_eq : dpEval uv (k + 1) hk s =
            dpEval uv k (Nat.le_of_succ_le hk) s' +
            dpEval uv k (Nat.le_of_succ_le hk) (s' + u) +
            dpEval uv k (Nat.le_of_succ_le hk) (s' + v) +
            dpEval uv k (Nat.le_of_succ_le hk) (s' + u + v) := by
          simp [dpEval, dpStep, hsl, s', u, v, jk]
        rw [hdp_eq]; push_cast
        have h2k_pos : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
        have hmul_abs := mul_le_mul_of_nonneg_left habs h2k_pos
        calc (2 : ℤ) ^ (k + 1) * |biasSum (f + w₀ + (S0 + H jk))|
            = (2 : ℤ) ^ k * (2 * |biasSum (f + w₀ + (S0 + H jk))|) := by rw [pow_succ]; ring
          _ ≤ (2 : ℤ) ^ k * (|biasSum (f + w₀ + S0)| + |biasSum (f + w₀ + S0 + P)| +
                |biasSum (f + w₀ + S0 + Q)| + |biasSum (f + w₀ + S0 + P + Q)|) := hmul_abs
          _ = (2 : ℤ) ^ k * |biasSum (f + w₀ + S0)| + (2 : ℤ) ^ k * |biasSum (f + w₀ + S0 + P)| +
              (2 : ℤ) ^ k * |biasSum (f + w₀ + S0 + Q)| + (2 : ℤ) ^ k * |biasSum (f + w₀ + S0 + P + Q)| := by ring
          _ ≤ _ := by linarith

/-- **Single-Terminal Parseval-L1 DP Bound (`t1`):**
If `q = c · H + (uT · H + α) * (vT · H + β) + γ` with `α, β, γ ∈ W`, and `∀ w ∈ W, |biasSum (q + w)| ≤ B`
(with `B > 0`), then `2 * 2^k * 2^n ≤ (∑_{x ∈ {0, uT, vT, uT+vT}} dp(k, c + x)) * B`! -/
lemma single_terminal_dp_bound {n h k : ℕ} (hk : k ≤ h) (W : Submodule (ZMod 2) (BFun n))
    (H : Fin h → BFun n)
    (uv : ∀ j : Fin h, Vec j.val × Vec j.val)
    (hH : ∀ j : Fin h, j.val < k → ∃ α β : BFun n, α ∈ W ∧ β ∈ W ∧
      H j = (∑ r : Fin j.val, (uv j).1 r • H ⟨r.val, lt_trans r.isLt j.isLt⟩ + α) *
            (∑ r : Fin j.val, (uv j).2 r • H ⟨r.val, lt_trans r.isLt j.isLt⟩ + β))
    {q : BFun n} {B : ℤ} (hB : 0 ≤ B)
    (hq_bias : ∀ w ∈ W, |biasSum (q + w)| ≤ B)
    (c uT vT : Vec k) (α β γ : BFun n) (hα : α ∈ W) (hβ : β ∈ W) (hγ : γ ∈ W)
    (hq_eq : q = (∑ r : Fin k, c r • H ⟨r.val, lt_of_lt_of_le r.isLt hk⟩) +
      (∑ r : Fin k, uT r • H ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ + α) *
      (∑ r : Fin k, vT r • H ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ + β) + γ) :
    2 * (2 : ℤ) ^ k * (2 : ℤ) ^ n ≤
      ((dpEval uv k hk c + dpEval uv k hk (c + uT) +
        dpEval uv k hk (c + vT) + dpEval uv k hk (c + uT + vT) : ℕ) : ℤ) * B := by
  let H' : Fin k → BFun n := fun r => H ⟨r.val, lt_of_lt_of_le r.isLt hk⟩
  let uv' : ∀ j : Fin k, Vec j.val × Vec j.val := fun j => uv ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  have hdp_eq : ∀ (m : ℕ) (hm : m ≤ k) (s : Vec m),
      dpEval uv' m hm s = dpEval uv m (le_trans hm hk) s := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
        intro hm s
        simp only [dpEval, dpStep, uv']
        split_ifs
        · rw [ih (Nat.le_of_succ_le hm)]
        · rw [ih (Nat.le_of_succ_le hm), ih (Nat.le_of_succ_le hm), ih (Nat.le_of_succ_le hm),
              ih (Nat.le_of_succ_le hm)]
  have hH' : ∀ j : Fin k, ∃ α β : BFun n, α ∈ W ∧ β ∈ W ∧
      H' j = (∑ r : Fin j.val, (uv' j).1 r • H' ⟨r.val, lt_trans r.isLt j.isLt⟩ + α) *
             (∑ r : Fin j.val, (uv' j).2 r • H' ⟨r.val, lt_trans r.isLt j.isLt⟩ + β) :=
    fun j => hH ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ j.isLt
  let Sc : BFun n := ∑ r : Fin k, c r • H' r
  let P : BFun n := ∑ r : Fin k, uT r • H' r + α
  let Q : BFun n := ∑ r : Fin k, vT r • H' r + β
  have hq' : q = Sc + P * Q + γ := hq_eq
  have hid : 2 * (2 : ℤ) ^ n =
      biasSum (q + γ + Sc) + biasSum (q + γ + Sc + P) +
      biasSum (q + γ + Sc + Q) - biasSum (q + γ + Sc + P + Q) := by
    have hpt : ∀ x : Vec n, (2 : ℤ) =
        chi ((q + γ + Sc) x) + chi ((q + γ + Sc + P) x) +
        chi ((q + γ + Sc + Q) x) - chi ((q + γ + Sc + P + Q) x) := by
      intro x
      have hPQ : (q + γ + Sc) x = P x * Q x := by
        rw [hq']; simp only [Pi.add_apply, Pi.mul_apply]
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc Sc x + P x * Q x + γ x + γ x + Sc x
            = P x * Q x + 2 * (Sc x + γ x) := by ring
          _ = P x * Q x := by rw [h2, zero_mul, add_zero]
      have h1 : (q + γ + Sc + P) x = P x * Q x + P x := by simp only [Pi.add_apply, hPQ]
      have h2 : (q + γ + Sc + Q) x = P x * Q x + Q x := by simp only [Pi.add_apply, hPQ]
      have h3 : (q + γ + Sc + P + Q) x = P x * Q x + P x + Q x := by simp only [Pi.add_apply, hPQ]
      rw [hPQ, h1, h2, h3]
      have key : ∀ a b : ZMod 2, (2 : ℤ) =
          chi (a * b) + chi (a * b + a) + chi (a * b + b) - chi (a * b + a + b) := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      exact key (P x) (Q x)
    calc 2 * (2 : ℤ) ^ n = ∑ _x : Vec n, (2 : ℤ) := by simp [Fintype.card_pi, ZMod.card, mul_comm]
      _ = _ := by
          rw [Finset.sum_congr rfl fun x _ => hpt x]
          simp only [biasSum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum_add : ∀ a b : Vec k,
      (∑ r : Fin k, a r • H' r) + (∑ r : Fin k, b r • H' r) = ∑ r : Fin k, (a + b) r • H' r := by
    intro a b; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by rw [← add_smul]; rfl
  have hb0 : (2 : ℤ) ^ k * |biasSum (q + γ + Sc)| ≤ (dpEval uv k hk c : ℤ) * B := by
    rw [← hdp_eq k le_rfl c]
    exact backward_dp_bias_bound W H' uv' hH' hB hq_bias k le_rfl c γ hγ
  have hb1 : (2 : ℤ) ^ k * |biasSum (q + γ + Sc + P)| ≤ (dpEval uv k hk (c + uT) : ℤ) * B := by
    rw [← hdp_eq k le_rfl (c + uT)]
    have heq : q + γ + Sc + P = q + (γ + α) + ∑ r : Fin k, (c + uT) r • H' r := by
      rw [← hsum_add c uT]; dsimp only [Sc, P]; abel
    rw [heq]; exact backward_dp_bias_bound W H' uv' hH' hB hq_bias k le_rfl (c + uT) (γ + α) (W.add_mem hγ hα)
  have hb2 : (2 : ℤ) ^ k * |biasSum (q + γ + Sc + Q)| ≤ (dpEval uv k hk (c + vT) : ℤ) * B := by
    rw [← hdp_eq k le_rfl (c + vT)]
    have heq : q + γ + Sc + Q = q + (γ + β) + ∑ r : Fin k, (c + vT) r • H' r := by
      rw [← hsum_add c vT]; dsimp only [Sc, Q]; abel
    rw [heq]; exact backward_dp_bias_bound W H' uv' hH' hB hq_bias k le_rfl (c + vT) (γ + β) (W.add_mem hγ hβ)
  have hb3 : (2 : ℤ) ^ k * |biasSum (q + γ + Sc + P + Q)| ≤ (dpEval uv k hk (c + uT + vT) : ℤ) * B := by
    rw [← hdp_eq k le_rfl (c + uT + vT)]
    have heq : q + γ + Sc + P + Q = q + (γ + α + β) + ∑ r : Fin k, (c + uT + vT) r • H' r := by
      rw [← hsum_add (c + uT) vT, ← hsum_add c uT]; dsimp only [Sc, P, Q]; abel
    rw [heq]
    exact backward_dp_bias_bound W H' uv' hH' hB hq_bias k le_rfl (c + uT + vT) (γ + α + β)
      (W.add_mem (W.add_mem hγ hα) hβ)
  have hle : 2 * (2 : ℤ) ^ n ≤ |biasSum (q + γ + Sc)| + |biasSum (q + γ + Sc + P)| +
      |biasSum (q + γ + Sc + Q)| + |biasSum (q + γ + Sc + P + Q)| := by
    linarith [le_abs_self (biasSum (q + γ + Sc)), le_abs_self (biasSum (q + γ + Sc + P)),
              le_abs_self (biasSum (q + γ + Sc + Q)), neg_le_abs (biasSum (q + γ + Sc + P + Q))]
  have h2k_pos : (0 : ℤ) ≤ (2 : ℤ) ^ k := by positivity
  have hm := mul_le_mul_of_nonneg_left hle h2k_pos
  push_cast
  linarith

/-- Sum of `dpEval uv h` over the 16-term XOR convolution of two terminal 4-element cosets. -/
def pairDpSum {h : ℕ} (uv : ∀ j : Fin h, Vec j.val × Vec j.val)
    (c₁ u₁ v₁ c₂ u₂ v₂ : Vec h) : ℕ :=
  let a : Fin 4 → Vec h := ![c₁, c₁ + u₁, c₁ + v₁, c₁ + u₁ + v₁]
  let b : Fin 4 → Vec h := ![c₂, c₂ + u₂, c₂ + v₂, c₂ + u₂ + v₂]
  ∑ i : Fin 4, ∑ j : Fin 4, dpEval uv h le_rfl (a i + b j)

/-- **Pairwise-Terminal Parseval-L1 DP Bound (`t2`):**
For two terminals `q₁, q₂` with all helper & terminal shifts in `W` and `∀ w ∈ W, |biasSum ((q₁ + q₂) + w)| ≤ B`,
`4 * 2^h * 2^n ≤ pairDpSum uv c₁ u₁ v₁ c₂ u₂ v₂ * B`. -/
lemma pair_terminal_dp_bound {n h : ℕ} (W : Submodule (ZMod 2) (BFun n))
    (H : Fin h → BFun n)
    (uv : ∀ j : Fin h, Vec j.val × Vec j.val)
    (hH : ∀ j : Fin h, ∃ α β : BFun n, α ∈ W ∧ β ∈ W ∧
      H j = (∑ r : Fin j.val, (uv j).1 r • H ⟨r.val, lt_trans r.isLt j.isLt⟩ + α) *
            (∑ r : Fin j.val, (uv j).2 r • H ⟨r.val, lt_trans r.isLt j.isLt⟩ + β))
    {q₁ q₂ : BFun n} {B : ℤ} (hB : 0 ≤ B)
    (hbias : ∀ w ∈ W, |biasSum ((q₁ + q₂) + w)| ≤ B)
    (c₁ u₁ v₁ c₂ u₂ v₂ : Vec h)
    (α₁ β₁ γ₁ α₂ β₂ γ₂ : BFun n)
    (hα₁ : α₁ ∈ W) (hβ₁ : β₁ ∈ W) (hγ₁ : γ₁ ∈ W)
    (hα₂ : α₂ ∈ W) (hβ₂ : β₂ ∈ W) (hγ₂ : γ₂ ∈ W)
    (hq₁ : q₁ = (∑ r : Fin h, c₁ r • H r) +
      (∑ r : Fin h, u₁ r • H r + α₁) * (∑ r : Fin h, v₁ r • H r + β₁) + γ₁)
    (hq₂ : q₂ = (∑ r : Fin h, c₂ r • H r) +
      (∑ r : Fin h, u₂ r • H r + α₂) * (∑ r : Fin h, v₂ r • H r + β₂) + γ₂) :
    4 * (2 : ℤ) ^ h * (2 : ℤ) ^ n ≤ (pairDpSum uv c₁ u₁ v₁ c₂ u₂ v₂ : ℤ) * B := by
  let a : Fin 4 → Vec h := ![c₁, c₁ + u₁, c₁ + v₁, c₁ + u₁ + v₁]
  let b : Fin 4 → Vec h := ![c₂, c₂ + u₂, c₂ + v₂, c₂ + u₂ + v₂]
  let wa : Fin 4 → BFun n := ![γ₁, γ₁ + α₁, γ₁ + β₁, γ₁ + α₁ + β₁]
  let wb : Fin 4 → BFun n := ![γ₂, γ₂ + α₂, γ₂ + β₂, γ₂ + α₂ + β₂]
  let sgn : Fin 4 → ℤ := ![1, 1, 1, -1]
  have hwa : ∀ i : Fin 4, wa i ∈ W := by
    intro i; fin_cases i
    · exact hγ₁
    · exact W.add_mem hγ₁ hα₁
    · exact W.add_mem hγ₁ hβ₁
    · exact W.add_mem (W.add_mem hγ₁ hα₁) hβ₁
  have hwb : ∀ j : Fin 4, wb j ∈ W := by
    intro j; fin_cases j
    · exact hγ₂
    · exact W.add_mem hγ₂ hα₂
    · exact W.add_mem hγ₂ hβ₂
    · exact W.add_mem (W.add_mem hγ₂ hα₂) hβ₂
  have hsgn_abs : ∀ i : Fin 4, |sgn i| = 1 := by intro i; fin_cases i <;> decide
  have hpt : ∀ x : Vec n, (4 : ℤ) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        sgn i * sgn j * chi ((q₁ + q₂ + (wa i + wb j) + ∑ r : Fin h, (a i + b j) r • H r) x) := by
    intro x
    let S₁ : ZMod 2 := ∑ r : Fin h, c₁ r * H r x
    let P₁ : ZMod 2 := (∑ r : Fin h, u₁ r * H r x) + α₁ x
    let Q₁ : ZMod 2 := (∑ r : Fin h, v₁ r * H r x) + β₁ x
    let S₂ : ZMod 2 := ∑ r : Fin h, c₂ r * H r x
    let P₂ : ZMod 2 := (∑ r : Fin h, u₂ r * H r x) + α₂ x
    let Q₂ : ZMod 2 := (∑ r : Fin h, v₂ r * H r x) + β₂ x
    have hq₁x : q₁ x = S₁ + P₁ * Q₁ + γ₁ x := by
      rw [hq₁]; simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S₁, P₁, Q₁]
    have hq₂x : q₂ x = S₂ + P₂ * Q₂ + γ₂ x := by
      rw [hq₂]; simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, S₂, P₂, Q₂]
    have hfac1 : ∀ i : Fin 4,
        (wa i x + ∑ r : Fin h, a i r * H r x) + q₁ x =
          P₁ * Q₁ + (![0, P₁, Q₁, P₁ + Q₁] : Fin 4 → ZMod 2) i := by
      intro i
      have h2 : (2 : ZMod 2) = 0 := rfl
      have hsum_add_H : ∀ v w : Vec h,
          (∑ r : Fin h, (v + w) r * H r x) = (∑ r : Fin h, v r * H r x) + (∑ r : Fin h, w r * H r x) := by
        intro v w; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by simp only [Pi.add_apply]; ring
      fin_cases i
      · change (γ₁ x + S₁) + q₁ x = P₁ * Q₁ + 0
        rw [hq₁x]
        calc γ₁ x + S₁ + (S₁ + P₁ * Q₁ + γ₁ x) = P₁ * Q₁ + 0 + 2 * (S₁ + γ₁ x) := by ring
          _ = P₁ * Q₁ + 0 := by rw [h2, zero_mul, add_zero]
      · change ((γ₁ x + α₁ x) + ∑ r : Fin h, (c₁ + u₁) r * H r x) + q₁ x = P₁ * Q₁ + P₁
        rw [hsum_add_H, hq₁x]
        calc γ₁ x + α₁ x + (S₁ + ∑ r : Fin h, u₁ r * H r x) + (S₁ + P₁ * Q₁ + γ₁ x)
            = P₁ * Q₁ + P₁ + 2 * (S₁ + γ₁ x) := by dsimp only [S₁, P₁]; ring
          _ = P₁ * Q₁ + P₁ := by rw [h2, zero_mul, add_zero]
      · change ((γ₁ x + β₁ x) + ∑ r : Fin h, (c₁ + v₁) r * H r x) + q₁ x = P₁ * Q₁ + Q₁
        rw [hsum_add_H, hq₁x]
        calc γ₁ x + β₁ x + (S₁ + ∑ r : Fin h, v₁ r * H r x) + (S₁ + P₁ * Q₁ + γ₁ x)
            = P₁ * Q₁ + Q₁ + 2 * (S₁ + γ₁ x) := by dsimp only [S₁, Q₁]; ring
          _ = P₁ * Q₁ + Q₁ := by rw [h2, zero_mul, add_zero]
      · change ((γ₁ x + α₁ x + β₁ x) + ∑ r : Fin h, (c₁ + u₁ + v₁) r * H r x) + q₁ x = P₁ * Q₁ + (P₁ + Q₁)
        rw [hsum_add_H, hsum_add_H, hq₁x]
        calc γ₁ x + α₁ x + β₁ x + (S₁ + (∑ r : Fin h, u₁ r * H r x) + ∑ r : Fin h, v₁ r * H r x) +
              (S₁ + P₁ * Q₁ + γ₁ x)
            = P₁ * Q₁ + (P₁ + Q₁) + 2 * (S₁ + γ₁ x) := by dsimp only [S₁, P₁, Q₁]; ring
          _ = P₁ * Q₁ + (P₁ + Q₁) := by rw [h2, zero_mul, add_zero]
    have hfac2 : ∀ j : Fin 4,
        (wb j x + ∑ r : Fin h, b j r * H r x) + q₂ x =
          P₂ * Q₂ + (![0, P₂, Q₂, P₂ + Q₂] : Fin 4 → ZMod 2) j := by
      intro j
      have h2 : (2 : ZMod 2) = 0 := rfl
      have hsum_add_H : ∀ v w : Vec h,
          (∑ r : Fin h, (v + w) r * H r x) = (∑ r : Fin h, v r * H r x) + (∑ r : Fin h, w r * H r x) := by
        intro v w; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by simp only [Pi.add_apply]; ring
      fin_cases j
      · change (γ₂ x + S₂) + q₂ x = P₂ * Q₂ + 0
        rw [hq₂x]
        calc γ₂ x + S₂ + (S₂ + P₂ * Q₂ + γ₂ x) = P₂ * Q₂ + 0 + 2 * (S₂ + γ₂ x) := by ring
          _ = P₂ * Q₂ + 0 := by rw [h2, zero_mul, add_zero]
      · change ((γ₂ x + α₂ x) + ∑ r : Fin h, (c₂ + u₂) r * H r x) + q₂ x = P₂ * Q₂ + P₂
        rw [hsum_add_H, hq₂x]
        calc γ₂ x + α₂ x + (S₂ + ∑ r : Fin h, u₂ r * H r x) + (S₂ + P₂ * Q₂ + γ₂ x)
            = P₂ * Q₂ + P₂ + 2 * (S₂ + γ₂ x) := by dsimp only [S₂, P₂]; ring
          _ = P₂ * Q₂ + P₂ := by rw [h2, zero_mul, add_zero]
      · change ((γ₂ x + β₂ x) + ∑ r : Fin h, (c₂ + v₂) r * H r x) + q₂ x = P₂ * Q₂ + Q₂
        rw [hsum_add_H, hq₂x]
        calc γ₂ x + β₂ x + (S₂ + ∑ r : Fin h, v₂ r * H r x) + (S₂ + P₂ * Q₂ + γ₂ x)
            = P₂ * Q₂ + Q₂ + 2 * (S₂ + γ₂ x) := by dsimp only [S₂, Q₂]; ring
          _ = P₂ * Q₂ + Q₂ := by rw [h2, zero_mul, add_zero]
      · change ((γ₂ x + α₂ x + β₂ x) + ∑ r : Fin h, (c₂ + u₂ + v₂) r * H r x) + q₂ x = P₂ * Q₂ + (P₂ + Q₂)
        rw [hsum_add_H, hsum_add_H, hq₂x]
        calc γ₂ x + α₂ x + β₂ x + (S₂ + (∑ r : Fin h, u₂ r * H r x) + ∑ r : Fin h, v₂ r * H r x) +
              (S₂ + P₂ * Q₂ + γ₂ x)
            = P₂ * Q₂ + (P₂ + Q₂) + 2 * (S₂ + γ₂ x) := by dsimp only [S₂, P₂, Q₂]; ring
          _ = P₂ * Q₂ + (P₂ + Q₂) := by rw [h2, zero_mul, add_zero]
    have hterm_eq : ∀ i j : Fin 4,
        chi ((q₁ + q₂ + (wa i + wb j) + ∑ r : Fin h, (a i + b j) r • H r) x) =
        chi (P₁ * Q₁ + (![0, P₁, Q₁, P₁ + Q₁] : Fin 4 → ZMod 2) i) *
        chi (P₂ * Q₂ + (![0, P₂, Q₂, P₂ + Q₂] : Fin 4 → ZMod 2) j) := by
      intro i j
      rw [← chi_add]
      congr 1
      rw [← hfac1 i, ← hfac2 j]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib]
      ring
    simp_rw [hterm_eq]
    have hprod : (∑ i : Fin 4, ∑ j : Fin 4,
        sgn i * sgn j *
          (chi (P₁ * Q₁ + (![0, P₁, Q₁, P₁ + Q₁] : Fin 4 → ZMod 2) i) *
           chi (P₂ * Q₂ + (![0, P₂, Q₂, P₂ + Q₂] : Fin 4 → ZMod 2) j))) =
        (∑ i : Fin 4, sgn i * chi (P₁ * Q₁ + (![0, P₁, Q₁, P₁ + Q₁] : Fin 4 → ZMod 2) i)) *
        (∑ j : Fin 4, sgn j * chi (P₂ * Q₂ + (![0, P₂, Q₂, P₂ + Q₂] : Fin 4 → ZMod 2) j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hprod]
    have htwo : ∀ p q : ZMod 2,
        (∑ i : Fin 4, sgn i * chi (p * q + (![0, p, q, p + q] : Fin 4 → ZMod 2) i)) = 2 := by
      intro p q; fin_cases p <;> fin_cases q <;> decide
    rw [htwo P₁ Q₁, htwo P₂ Q₂]; norm_num
  have hid : 4 * (2 : ℤ) ^ n =
      ∑ i : Fin 4, ∑ j : Fin 4,
        sgn i * sgn j * biasSum ((q₁ + q₂) + (wa i + wb j) + ∑ r : Fin h, (a i + b j) r • H r) := by
    calc 4 * (2 : ℤ) ^ n = ∑ _x : Vec n, (4 : ℤ) := by simp [Fintype.card_pi, ZMod.card, mul_comm]
      _ = ∑ x : Vec n, ∑ i : Fin 4, ∑ j : Fin 4,
            sgn i * sgn j * chi ((q₁ + q₂ + (wa i + wb j) + ∑ r : Fin h, (a i + b j) r • H r) x) :=
          Finset.sum_congr rfl fun x _ => hpt x
      _ = ∑ i : Fin 4, ∑ x : Vec n, ∑ j : Fin 4,
            sgn i * sgn j * chi ((q₁ + q₂ + (wa i + wb j) + ∑ r : Fin h, (a i + b j) r • H r) x) :=
          Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ x : Vec n,
            sgn i * sgn j * chi ((q₁ + q₂ + (wa i + wb j) + ∑ r : Fin h, (a i + b j) r • H r) x) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum]; rfl
  have hle : 4 * (2 : ℤ) ^ n ≤
      ∑ i : Fin 4, ∑ j : Fin 4,
        |biasSum ((q₁ + q₂) + (wa i + wb j) + ∑ r : Fin h, (a i + b j) r • H r)| := by
    rw [hid]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc sgn i * sgn j * biasSum _
        ≤ |sgn i * sgn j * biasSum _| := le_abs_self _
      _ = |sgn i| * |sgn j| * |biasSum _| := by rw [abs_mul, abs_mul]
      _ = |biasSum _| := by rw [hsgn_abs i, hsgn_abs j, mul_one, one_mul]
  have h2h_pos : (0 : ℤ) ≤ (2 : ℤ) ^ h := by positivity
  calc 4 * (2 : ℤ) ^ h * (2 : ℤ) ^ n
      = (2 : ℤ) ^ h * (4 * (2 : ℤ) ^ n) := by ring
    _ ≤ (2 : ℤ) ^ h * ∑ i : Fin 4, ∑ j : Fin 4,
          |biasSum ((q₁ + q₂) + (wa i + wb j) + ∑ r : Fin h, (a i + b j) r • H r)| :=
        mul_le_mul_of_nonneg_left hle h2h_pos
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
          (2 : ℤ) ^ h * |biasSum ((q₁ + q₂) + (wa i + wb j) + ∑ r : Fin h, (a i + b j) r • H r)| := by
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, (dpEval uv h le_rfl (a i + b j) : ℤ) * B := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact backward_dp_bias_bound W H uv hH hB hbias h le_rfl (a i + b j) (wa i + wb j)
          (W.add_mem (hwa i) (hwb j))
    _ = (pairDpSum uv c₁ u₁ v₁ c₂ u₂ v₂ : ℤ) * B := by
        unfold pairDpSum; push_cast; simp only [Finset.sum_mul]; rfl

/-! ### Fast Pure-Kernel Classification of All `h = 4` Helper Topologies (`dp4`) and `h = 3` (`dp3`) -/

/-- Bitwise representation of a `Vec k` as a `Nat` `< 2^k`. -/
def vecToNat {k : ℕ} (v : Vec k) : ℕ :=
  ∑ i : Fin k, if v i = 1 then 2 ^ i.val else 0

def natToVec (k : ℕ) (m : ℕ) : Vec k :=
  fun i => if (m >>> i.val) % 2 = 1 then 1 else 0

lemma natToVec_vecToNat {k : ℕ} (v : Vec k) : natToVec k (vecToNat v) = v := by
  ext i
  have hbit : ∀ (m : ℕ) (w : Vec m) (j : Fin m),
      ((∑ r : Fin m, if w r = 1 then 2 ^ r.val else 0) >>> j.val) % 2 = if w j = 1 then 1 else 0 := by
    intro m; induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ih =>
        intro w j
        have hsum : (∑ r : Fin (m + 1), if w r = 1 then 2 ^ r.val else 0) =
            (if w 0 = 1 then 1 else 0) + 2 * (∑ r : Fin m, if w r.succ = 1 then 2 ^ r.val else 0) := by
          rw [Fin.sum_univ_succ, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs
          · simp [pow_succ, mul_comm]
          · simp
        rw [hsum]
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.val_zero, Nat.shiftRight_zero]
          split_ifs <;> omega
        · intro r
          simp only [Fin.val_succ, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul]
          have hdiv : ((if w 0 = 1 then 1 else 0) +
              2 * ∑ x : Fin m, if w x.succ = 1 then 2 ^ x.val else 0) / 2 =
              ∑ x : Fin m, if w x.succ = 1 then 2 ^ x.val else 0 := by
            split_ifs <;> omega
          rw [hdiv, ← Nat.shiftRight_eq_div_pow]
          exact ih (fun x => w x.succ) r
  simp only [natToVec, vecToNat, hbit k v i]
  rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h]

lemma vecToNat_lt {k : ℕ} (v : Vec k) : vecToNat v < 2 ^ k := by
  induction k with
  | zero => simp [vecToNat]
  | succ k ih =>
      have hsum : vecToNat v = (if v 0 = 1 then 1 else 0) + 2 * vecToNat (fun r : Fin k => v r.succ) := by
        unfold vecToNat
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs
        · simp [pow_succ, mul_comm]
        · simp
      rw [hsum, pow_succ]
      have := ih (fun r : Fin k => v r.succ)
      split_ifs <;> omega

lemma vecToNat_zero {k : ℕ} : vecToNat (0 : Vec k) = 0 := by
  simp [vecToNat]

lemma vecToNat_add {k : ℕ} (u v : Vec k) : vecToNat (u + v) = vecToNat u ^^^ vecToNat v := by
  have hbits : ∀ i : ℕ, ((vecToNat (u + v)).testBit i) = ((vecToNat u ^^^ vecToNat v).testBit i) := by
    intro i
    rw [Nat.testBit_xor]
    by_cases hi : i < k
    · have htest : ∀ w : Vec k, (vecToNat w).testBit i = decide (w ⟨i, hi⟩ = 1) := by
        intro w
        have hnv := congr_fun (natToVec_vecToNat w) ⟨i, hi⟩
        simp only [natToVec] at hnv
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
        rcases zmod2_eq_zero_or_one (w ⟨i, hi⟩) with h0 | h1
        · rw [h0] at hnv ⊢
          have hne : (vecToNat w >>> i) % 2 ≠ 1 := by intro h; simp [h] at hnv
          simp [hne]
        · rw [h1] at hnv ⊢
          have heq : (vecToNat w >>> i) % 2 = 1 := by by_contra h; simp [h] at hnv
          simp [heq]
      rw [htest (u + v), htest u, htest v]
      simp only [Pi.add_apply]
      rcases zmod2_eq_zero_or_one (u ⟨i, hi⟩) with hu | hu <;>
        rcases zmod2_eq_zero_or_one (v ⟨i, hi⟩) with hv | hv <;> simp [hu, hv]
    · have hlt : ∀ w : Vec k, (vecToNat w).testBit i = false := fun w =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (vecToNat_lt w) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hi)))
      rw [hlt (u + v), hlt u, hlt v]; rfl
  exact Nat.eq_of_testBit_eq hbits

/-- Fast bitwise `Nat` mirror of `dpEval` at `h = 3` and `h = 4`. -/
def dpStepNat (j : ℕ) (u v : ℕ) (prev : ℕ → ℕ) (s : ℕ) : ℕ :=
  let lo := s % (2 ^ j)
  if (s >>> j) % 2 = 0 then
    2 * prev lo
  else
    prev lo + prev (lo ^^^ u) + prev (lo ^^^ v) + prev (lo ^^^ u ^^^ v)

def dp3Nat (u1 v1 u2 v2 : ℕ) : ℕ → ℕ :=
  let d0 : ℕ → ℕ := fun _ => 1
  let d1 := dpStepNat 0 0 0 d0
  let d2 := dpStepNat 1 u1 v1 d1
  dpStepNat 2 u2 v2 d2

def dp4Nat (u1 v1 u2 v2 u3 v3 : ℕ) : ℕ → ℕ :=
  dpStepNat 3 u3 v3 (dp3Nat u1 v1 u2 v2)

lemma dpStepNat_eq {j : ℕ} (u v : Vec j) (prev : Vec j → ℕ) (prevN : ℕ → ℕ)
    (hprev : ∀ s : Vec j, prev s = prevN (vecToNat s)) (s : Vec (j + 1)) :
    dpStep u v prev s = dpStepNat j (vecToNat u) (vecToNat v) prevN (vecToNat s) := by
  let s' : Vec j := fun i => s i.castSucc
  have hlo : vecToNat s % 2 ^ j = vecToNat s' := by
    have hdec : vecToNat s = vecToNat s' + (if s (Fin.last j) = 1 then 2 ^ j else 0) := by
      unfold vecToNat; rw [Fin.sum_univ_castSucc]; rfl
    rw [hdec]
    have hlt := vecToNat_lt s'
    split_ifs
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · rw [add_zero, Nat.mod_eq_of_lt hlt]
  have hhi : (vecToNat s >>> j) % 2 = if s (Fin.last j) = 1 then 1 else 0 := by
    have hnv := congr_fun (natToVec_vecToNat s) (Fin.last j)
    simp only [natToVec, Fin.val_last] at hnv
    rcases zmod2_eq_zero_or_one (s (Fin.last j)) with h0 | h1
    · rw [h0] at hnv ⊢
      have hne : (vecToNat s >>> j) % 2 ≠ 1 := by intro h; simp [h] at hnv
      have hmod2 : (vecToNat s >>> j) % 2 < 2 := Nat.mod_lt _ (by omega)
      simp; omega
    · rw [h1] at hnv ⊢
      have heq : (vecToNat s >>> j) % 2 = 1 := by by_contra h; simp [h] at hnv
      simp [heq]
  simp only [dpStep, dpStepNat, hlo, hhi]
  rcases zmod2_eq_zero_or_one (s (Fin.last j)) with h0 | h1
  · simp [h0, hprev s', s']
  · simp [h1, hprev s', hprev (s' + u), hprev (s' + v), hprev (s' + u + v), vecToNat_add, s']

lemma dpEval3_eq_dp3Nat (uv : ∀ j : Fin 3, Vec j.val × Vec j.val) (s : Vec 3) :
    dpEval uv 3 le_rfl s =
      dp3Nat (vecToNat (uv 1).1) (vecToNat (uv 1).2) (vecToNat (uv 2).1) (vecToNat (uv 2).2) (vecToNat s) := by
  have h0 : ∀ x : Vec 0, dpEval uv 0 (by omega) x = (fun _ => 1) (vecToNat x) := fun _ => rfl
  have h1 : ∀ x : Vec 1, dpEval uv 1 (by omega) x = dpStepNat 0 0 0 (fun _ => 1) (vecToNat x) := by
    intro x
    have hu0 : vecToNat (uv 0).1 = 0 := by simp [vecToNat]
    have hv0 : vecToNat (uv 0).2 = 0 := by simp [vecToNat]
    simpa [dpEval, hu0, hv0] using dpStepNat_eq (j := 0) (uv 0).1 (uv 0).2 (dpEval uv 0 (by omega)) (fun _ => 1) h0 x
  have h2 : ∀ x : Vec 2, dpEval uv 2 (by omega) x =
      dpStepNat 1 (vecToNat (uv 1).1) (vecToNat (uv 1).2) (dpStepNat 0 0 0 (fun _ => 1)) (vecToNat x) :=
    fun x => dpStepNat_eq (j := 1) (uv 1).1 (uv 1).2 (dpEval uv 1 (by omega)) _ h1 x
  exact dpStepNat_eq (j := 2) (uv 2).1 (uv 2).2 (dpEval uv 2 (by omega)) _ h2 s

lemma dpEval4_eq_dp4Nat (uv : ∀ j : Fin 4, Vec j.val × Vec j.val) (s : Vec 4) :
    dpEval uv 4 le_rfl s =
      dp4Nat (vecToNat (uv 1).1) (vecToNat (uv 1).2)
             (vecToNat (uv 2).1) (vecToNat (uv 2).2)
             (vecToNat (uv 3).1) (vecToNat (uv 3).2) (vecToNat s) := by
  let uv3 : ∀ j : Fin 3, Vec j.val × Vec j.val := fun j => uv j.castSucc
  have h3 : ∀ x : Vec 3, dpEval uv 3 (by omega) x =
      dp3Nat (vecToNat (uv 1).1) (vecToNat (uv 1).2) (vecToNat (uv 2).1) (vecToNat (uv 2).2) (vecToNat x) := by
    intro x
    have heq : dpEval uv 3 (by omega) x = dpEval uv3 3 le_rfl x := rfl
    rw [heq]; exact dpEval3_eq_dp3Nat uv3 x
  exact dpStepNat_eq (uv 3).1 (uv 3).2 _ _ h3 s

/-- Canonicalization of `(u, v) ∈ (Fin 2^j)^2` to the canonical generator of `span{u, v} ≤ 𝔽₂^j`,
preserving `dpStepNat` identically! -/
def canonPair (u v : ℕ) : ℕ × ℕ :=
  let a := u
  let b := v
  let c := u ^^^ v
  let m1 :=
    if a ≠ 0 ∧ (b = 0 ∨ a ≤ b) ∧ (c = 0 ∨ a ≤ c) then a
    else if b ≠ 0 ∧ (c = 0 ∨ b ≤ c) then b
    else c
  if m1 = 0 then (0, 0)
  else
    let r1 := if a ≠ 0 ∧ a ≠ m1 then a else 0
    let r2 := if b ≠ 0 ∧ b ≠ m1 then b else 0
    let r3 := if c ≠ 0 ∧ c ≠ m1 then c else 0
    let m2 :=
      if r1 ≠ 0 ∧ (r2 = 0 ∨ r1 ≤ r2) ∧ (r3 = 0 ∨ r1 ≤ r3) then r1
      else if r2 ≠ 0 ∧ (r3 = 0 ∨ r2 ≤ r3) then r2
      else r3
    (m1, m2)

lemma canonPair_perm16 (u v : Fin 16) :
    let p := canonPair u.val v.val
    (u.val = p.1 ∧ v.val = p.2) ∨ (u.val = p.2 ∧ v.val = p.1) ∨
    (u.val = p.1 ∧ (u.val ^^^ v.val) = p.2) ∨ (v.val = p.1 ∧ (u.val ^^^ v.val) = p.2) ∨
    (u.val = p.2 ∧ (u.val ^^^ v.val) = p.1) ∨ (v.val = p.2 ∧ (u.val ^^^ v.val) = p.1) ∨
    (u.val = 0 ∧ v.val = p.1 ∧ p.2 = 0) ∨ (v.val = 0 ∧ u.val = p.1 ∧ p.2 = 0) ∨
    (u.val = v.val ∧ u.val = p.1 ∧ p.2 = 0) := by
  decide +revert

lemma sum4_canonPair (u v : Fin 16) (f : ℕ → ℕ) (c : ℕ) :
    f c + f (c ^^^ u.val) + f (c ^^^ v.val) + f (c ^^^ u.val ^^^ v.val) =
    f c + f (c ^^^ (canonPair u.val v.val).1) + f (c ^^^ (canonPair u.val v.val).2) +
      f (c ^^^ (canonPair u.val v.val).1 ^^^ (canonPair u.val v.val).2) := by
  have hxl : ∀ a b : ℕ, a ^^^ (a ^^^ b) = b := fun a b => by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hxr : ∀ a b : ℕ, (a ^^^ b) ^^^ b = a := fun a b => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hxm : ∀ a b : ℕ, a ^^^ (b ^^^ a) = b := fun a b => by rw [Nat.xor_comm b a, hxl]
  have hperm := canonPair_perm16 u v
  generalize hp : canonPair u.val v.val = p at hperm ⊢
  rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2, Nat.xor_assoc, Nat.xor_comm p.2 p.1, ← Nat.xor_assoc]; ring
  · have hv : v.val = p.1 ^^^ p.2 := by rw [← h1, ← h2, hxl]
    have h12 : p.1 ^^^ p.2 = v.val := hv.symm
    rw [Nat.xor_assoc c u.val v.val, h2, h1, Nat.xor_assoc c p.1 p.2, h12]; ring
  · have hu : u.val = p.1 ^^^ p.2 := by rw [← h1, ← h2, Nat.xor_comm u.val v.val, hxl]
    have h12 : p.1 ^^^ p.2 = u.val := hu.symm
    rw [Nat.xor_assoc c u.val v.val, h2, h1, Nat.xor_assoc c p.1 p.2, h12]; ring
  · have hv : v.val = p.1 ^^^ p.2 := by rw [← h2, ← h1, Nat.xor_comm u.val v.val, hxr]
    have h12 : p.1 ^^^ p.2 = v.val := hv.symm
    rw [Nat.xor_assoc c u.val v.val, h2, h1, Nat.xor_assoc c p.1 p.2, h12]; ring
  · have hu : u.val = p.1 ^^^ p.2 := by rw [← h1, ← h2, hxr]
    have h12 : p.1 ^^^ p.2 = u.val := hu.symm
    rw [Nat.xor_assoc c u.val v.val, h2, h1, Nat.xor_assoc c p.1 p.2, h12]; ring
  · simp only [h1, h2, h3, Nat.xor_zero]; ring
  · simp only [h1, h2, h3, Nat.xor_zero]
  · simp only [← h1, h2, h3, Nat.xor_zero, hxr]; ring

lemma dp3Nat_canon (u1 v1 : Fin 2) (u2 v2 : Fin 4) (s : Fin 8) :
    dp3Nat u1.val v1.val u2.val v2.val s.val =
      dp3Nat (canonPair u1.val v1.val).1 (canonPair u1.val v1.val).2
             (canonPair u2.val v2.val).1 (canonPair u2.val v2.val).2 s.val := by
  decide +revert

lemma dp4Nat_canon (u1 v1 : Fin 2) (u2 v2 : Fin 4) (u3 v3 : Fin 8) (s : Fin 16) :
    dp4Nat u1.val v1.val u2.val v2.val u3.val v3.val s.val =
      dp4Nat (canonPair u1.val v1.val).1 (canonPair u1.val v1.val).2
             (canonPair u2.val v2.val).1 (canonPair u2.val v2.val).2
             (canonPair u3.val v3.val).1 (canonPair u3.val v3.val).2 s.val := by
  unfold dp4Nat
  rw [show dpStepNat 3 u3.val v3.val (dp3Nat u1.val v1.val u2.val v2.val) s.val =
      dpStepNat 3 (canonPair u3.val v3.val).1 (canonPair u3.val v3.val).2 (dp3Nat u1.val v1.val u2.val v2.val) s.val by
    unfold dpStepNat; split_ifs
    · rfl
    · exact sum4_canonPair ⟨u3.val, by omega⟩ ⟨v3.val, by omega⟩ _ (s.val % 2 ^ 3)]
  unfold dpStepNat
  have hlo : s.val % 2 ^ 3 < 8 := Nat.mod_lt _ (by omega)
  have hc1 : (canonPair u3.val v3.val).1 < 8 := by
    have : ∀ a b : Fin 8, (canonPair a.val b.val).1 < 8 := by decide
    exact this u3 v3
  have hc2 : (canonPair u3.val v3.val).2 < 8 := by
    have : ∀ a b : Fin 8, (canonPair a.val b.val).2 < 8 := by decide
    exact this u3 v3
  have h1 : (s.val % 2 ^ 3) ^^^ (canonPair u3.val v3.val).1 < 8 := Nat.xor_lt_two_pow (n := 3) hlo hc1
  have h2 : (s.val % 2 ^ 3) ^^^ (canonPair u3.val v3.val).2 < 8 := Nat.xor_lt_two_pow (n := 3) hlo hc2
  have h3 : ((s.val % 2 ^ 3) ^^^ (canonPair u3.val v3.val).1) ^^^ (canonPair u3.val v3.val).2 < 8 :=
    Nat.xor_lt_two_pow (n := 3) h1 hc2
  dsimp only
  split_ifs
  · rw [dp3Nat_canon u1 v1 u2 v2 ⟨s.val % 2 ^ 3, hlo⟩]
  · rw [dp3Nat_canon u1 v1 u2 v2 ⟨s.val % 2 ^ 3, hlo⟩,
        dp3Nat_canon u1 v1 u2 v2 ⟨_, h1⟩,
        dp3Nat_canon u1 v1 u2 v2 ⟨_, h2⟩,
        dp3Nat_canon u1 v1 u2 v2 ⟨_, h3⟩]

lemma dpStepNat_canonPair_1 (u v : Fin 2) (prev : ℕ → ℕ) (s : Fin 4) :
    dpStepNat 1 u.val v.val prev s.val =
      dpStepNat 1 (canonPair u.val v.val).1 (canonPair u.val v.val).2 prev s.val := by
  unfold dpStepNat; split_ifs
  · rfl
  · exact sum4_canonPair ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ prev (s.val % 2 ^ 1)

lemma dpStepNat_canonPair_2 (u v : Fin 4) (prev : ℕ → ℕ) (s : Fin 8) :
    dpStepNat 2 u.val v.val prev s.val =
      dpStepNat 2 (canonPair u.val v.val).1 (canonPair u.val v.val).2 prev s.val := by
  unfold dpStepNat; split_ifs
  · rfl
  · exact sum4_canonPair ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ prev (s.val % 2 ^ 2)

lemma dpStepNat_canonPair_3 (u v : Fin 8) (prev : ℕ → ℕ) (s : Fin 16) :
    dpStepNat 3 u.val v.val prev s.val =
      dpStepNat 3 (canonPair u.val v.val).1 (canonPair u.val v.val).2 prev s.val := by
  unfold dpStepNat; split_ifs
  · rfl
  · exact sum4_canonPair ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ prev (s.val % 2 ^ 3)

/-- Canonical `h = 3` (`a_0 = 3`) check: `∑_{x ∈ C₀} dp3[x] ≥ 256` forces `u₁ = v₁ = u₂ = v₂ = 0`,
`uT = vT = 0`, and `c = 7`! -/
lemma h3_m4_dp_classify :
    ∀ (p1 : Fin 2) (p2 : Fin 5) (c uT vT : Fin 8),
      let (u1, v1) := (![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1
      let (u2, v2) := (![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2
      let d := dp3Nat u1 v1 u2 v2
      256 ≤ d c.val + d (c.val ^^^ uT.val) + d (c.val ^^^ vT.val) + d (c.val ^^^ uT.val ^^^ vT.val) →
      p1 = 0 ∧ p2 = 0 ∧ c = 7 ∧ uT = 0 ∧ vT = 0 := by
  decide

lemma canonPair_1_mem (u v : Fin 2) :
    ∃ p : Fin 2, canonPair u.val v.val = (![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p := by
  decide +revert

lemma canonPair_2_mem (u v : Fin 4) :
    ∃ p : Fin 5, canonPair u.val v.val = (![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p := by
  decide +revert

def canonList3 : Fin 15 → ℕ × ℕ :=
  ![(0,0), (1,0), (2,0), (3,0), (4,0), (5,0), (6,0), (7,0),
    (1,2), (1,4), (1,6), (2,4), (2,5), (3,4), (3,5)]

lemma canonPair_3_mem (u v : Fin 8) :
    ∃ p : Fin 15, canonPair u.val v.val = canonList3 p := by
  decide +revert

/-- Fast bottom-up `dp3` lookup (`80` total canonical entries, checked instantaneously by `decide`). -/
def dp3Fast (p1 : Fin 2) (p2 : Fin 5) (s : ℕ) : ℕ :=
  let (u1, v1) := (![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1
  let (u2, v2) := (![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2
  let d1 : ℕ → ℕ := fun x => if x % 2 = 0 then 2 else 4
  let d2a := 2 * d1 0; let d2b := 2 * d1 1
  let d2c := d1 0 + d1 (0 ^^^ u1) + d1 (0 ^^^ v1) + d1 (0 ^^^ u1 ^^^ v1)
  let d2d := d1 1 + d1 (1 ^^^ u1) + d1 (1 ^^^ v1) + d1 (1 ^^^ u1 ^^^ v1)
  let d2 : ℕ → ℕ := fun x => match x % 4 with | 0 => d2a | 1 => d2b | 2 => d2c | _ => d2d
  match s % 8 with
  | 0 => 2 * d2 0 | 1 => 2 * d2 1 | 2 => 2 * d2 2 | 3 => 2 * d2 3
  | 4 => d2 0 + d2 (0 ^^^ u2) + d2 (0 ^^^ v2) + d2 (0 ^^^ u2 ^^^ v2)
  | 5 => d2 1 + d2 (1 ^^^ u2) + d2 (1 ^^^ v2) + d2 (1 ^^^ u2 ^^^ v2)
  | 6 => d2 2 + d2 (2 ^^^ u2) + d2 (2 ^^^ v2) + d2 (2 ^^^ u2 ^^^ v2)
  | _ => d2 3 + d2 (3 ^^^ u2) + d2 (3 ^^^ v2) + d2 (3 ^^^ u2 ^^^ v2)

lemma dp3Fast_eq_dp3Nat (p1 : Fin 2) (p2 : Fin 5) (s : Fin 8) :
    let (u1, v1) := (![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1
    let (u2, v2) := (![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2
    dp3Fast p1 p2 s.val = dp3Nat u1 v1 u2 v2 s.val := by
  decide +revert

/-- Fast bottom-up memoized `dp4` lookup (`Fin 16 → ℕ`) using direct `match` dispatch (zero `vecCons`). -/
def dp4Arr (p1 : Fin 2) (p2 : Fin 5) (p3 : Fin 15) : Fin 16 → ℕ :=
  let (u3, v3) := canonList3 p3
  let d3_0 := dp3Fast p1 p2 0; let d3_1 := dp3Fast p1 p2 1
  let d3_2 := dp3Fast p1 p2 2; let d3_3 := dp3Fast p1 p2 3
  let d3_4 := dp3Fast p1 p2 4; let d3_5 := dp3Fast p1 p2 5
  let d3_6 := dp3Fast p1 p2 6; let d3_7 := dp3Fast p1 p2 7
  let d3 : ℕ → ℕ := fun x => match x with
    | 0 => d3_0 | 1 => d3_1 | 2 => d3_2 | 3 => d3_3
    | 4 => d3_4 | 5 => d3_5 | 6 => d3_6 | _ => d3_7
  let hi (lo : ℕ) : ℕ := d3 lo + d3 (lo ^^^ u3) + d3 (lo ^^^ v3) + d3 (lo ^^^ u3 ^^^ v3)
  let a0 := 2 * d3_0; let a1 := 2 * d3_1; let a2 := 2 * d3_2; let a3 := 2 * d3_3
  let a4 := 2 * d3_4; let a5 := 2 * d3_5; let a6 := 2 * d3_6; let a7 := 2 * d3_7
  let a8 := hi 0; let a9 := hi 1; let a10 := hi 2; let a11 := hi 3
  let a12 := hi 4; let a13 := hi 5; let a14 := hi 6; let a15 := hi 7
  fun s => match s.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
    | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11
    | 12 => a12 | 13 => a13 | 14 => a14 | _ => a15

lemma dp4Arr_eq_dp4Nat (p1 : Fin 2) (p2 : Fin 5) (p3 : Fin 15) (s : Fin 16) :
    let (u1, v1) := (![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1
    let (u2, v2) := (![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2
    let (u3, v3) := canonList3 p3
    dp4Arr p1 p2 p3 s = dp4Nat u1 v1 u2 v2 u3 v3 s.val := by
  have hd3 : ∀ x : Fin 8, dp3Fast p1 p2 x.val =
      dp3Nat ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).1 ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).2
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).1
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).2 x.val :=
    fun x => dp3Fast_eq_dp3Nat p1 p2 x
  have hmatch : ∀ (f : ℕ → ℕ) (x : ℕ), x < 8 →
      (match x with | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4 | 5 => f 5 | 6 => f 6 | _ => f 7) = f x := by
    intro f x hx
    interval_cases x <;> rfl
  have h1 : (canonList3 p3).1 < 8 := by revert p3; decide
  have h2 : (canonList3 p3).2 < 8 := by revert p3; decide
  have hhi : ∀ a : Fin 8,
      let d3 : ℕ → ℕ := fun x => match x with
        | 0 => dp3Fast p1 p2 0 | 1 => dp3Fast p1 p2 1 | 2 => dp3Fast p1 p2 2 | 3 => dp3Fast p1 p2 3
        | 4 => dp3Fast p1 p2 4 | 5 => dp3Fast p1 p2 5 | 6 => dp3Fast p1 p2 6 | _ => dp3Fast p1 p2 7
      d3 a.val + d3 (a.val ^^^ (canonList3 p3).1) + d3 (a.val ^^^ (canonList3 p3).2) +
        d3 (a.val ^^^ (canonList3 p3).1 ^^^ (canonList3 p3).2) =
      dp3Nat ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).1 ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).2
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).1
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).2 a.val +
      dp3Nat ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).1 ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).2
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).1
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).2 (a.val ^^^ (canonList3 p3).1) +
      dp3Nat ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).1 ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).2
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).1
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).2 (a.val ^^^ (canonList3 p3).2) +
      dp3Nat ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).1 ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).2
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).1
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).2 (a.val ^^^ (canonList3 p3).1 ^^^ (canonList3 p3).2) := by
    intro a
    have hx1 : a.val ^^^ (canonList3 p3).1 < 8 := Nat.xor_lt_two_pow (n := 3) a.isLt h1
    have hx2 : a.val ^^^ (canonList3 p3).2 < 8 := Nat.xor_lt_two_pow (n := 3) a.isLt h2
    have hx3 : (a.val ^^^ (canonList3 p3).1) ^^^ (canonList3 p3).2 < 8 := Nat.xor_lt_two_pow (n := 3) hx1 h2
    dsimp only
    rw [hmatch (dp3Fast p1 p2) a.val a.isLt, hmatch (dp3Fast p1 p2) _ hx1,
        hmatch (dp3Fast p1 p2) _ hx2, hmatch (dp3Fast p1 p2) _ hx3,
        hd3 a, hd3 ⟨_, hx1⟩, hd3 ⟨_, hx2⟩, hd3 ⟨_, hx3⟩]
  dsimp only [dp4Arr, dp4Nat, dpStepNat]
  rcases s with ⟨sv, hsv⟩
  interval_cases sv <;>
    simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, ↓reduceIte, Nat.one_ne_zero]
  · exact congr_arg (2 * ·) (hd3 0)
  · exact congr_arg (2 * ·) (hd3 1)
  · exact congr_arg (2 * ·) (hd3 2)
  · exact congr_arg (2 * ·) (hd3 3)
  · exact congr_arg (2 * ·) (hd3 4)
  · exact congr_arg (2 * ·) (hd3 5)
  · exact congr_arg (2 * ·) (hd3 6)
  · exact congr_arg (2 * ·) (hd3 7)
  · exact hhi 0
  · exact hhi 1
  · exact hhi 2
  · exact hhi 3
  · exact hhi 4
  · exact hhi 5
  · exact hhi 6
  · exact hhi 7

/-- Check whether `dp4Arr p1 p2 p3` satisfies the `t1` threshold `512` on coset `(c, uT, vT)`. -/
def t1Ok (arr : Fin 16 → ℕ) (c uT vT : Fin 16) : Bool :=
  let x0 := c.val
  let x1 := c.val ^^^ uT.val
  let x2 := c.val ^^^ vT.val
  let x3 := c.val ^^^ uT.val ^^^ vT.val
  decide (512 ≤ arr ⟨x0, c.isLt⟩ + arr ⟨x1, Nat.xor_lt_two_pow (n := 4) c.isLt uT.isLt⟩ +
                arr ⟨x2, Nat.xor_lt_two_pow (n := 4) c.isLt vT.isLt⟩ +
                arr ⟨x3, Nat.xor_lt_two_pow (n := 4) (Nat.xor_lt_two_pow (n := 4) c.isLt uT.isLt) vT.isLt⟩)

def arrGet (arr : Fin 16 → ℕ) (x : ℕ) : ℕ :=
  if h : x < 16 then arr ⟨x, h⟩ else 0

def pairSumArr (arr : Fin 16 → ℕ) (c1 u1 v1 c2 u2 v2 : Fin 16) : ℕ :=
  let a0 := c1.val; let a1 := c1.val ^^^ u1.val; let a2 := c1.val ^^^ v1.val; let a3 := c1.val ^^^ u1.val ^^^ v1.val
  let b0 := c2.val; let b1 := c2.val ^^^ u2.val; let b2 := c2.val ^^^ v2.val; let b3 := c2.val ^^^ u2.val ^^^ v2.val
  arrGet arr (a0 ^^^ b0) + arrGet arr (a0 ^^^ b1) + arrGet arr (a0 ^^^ b2) + arrGet arr (a0 ^^^ b3) +
  arrGet arr (a1 ^^^ b0) + arrGet arr (a1 ^^^ b1) + arrGet arr (a1 ^^^ b2) + arrGet arr (a1 ^^^ b3) +
  arrGet arr (a2 ^^^ b0) + arrGet arr (a2 ^^^ b1) + arrGet arr (a2 ^^^ b2) + arrGet arr (a2 ^^^ b3) +
  arrGet arr (a3 ^^^ b0) + arrGet arr (a3 ^^^ b1) + arrGet arr (a3 ^^^ b2) + arrGet arr (a3 ^^^ b3)

/-- Compact representation of a coset `{c, c^uT, c^vT, c^uT^vT}` as a sorted 4-tuple of elements in `Fin 16`,
together with a fast enumerator over only the 16 elements of `Fin 16` and the 16 canonical subgroups
(dim 0: 1; dim 1: 15; dim 2: 35 → 51 subgroups, at most `16 * 51` = 816 pairs, filtered by `t1Ok` to ≤ 16 survivors!). -/
def subgroups4 : List (ℕ × ℕ) :=
  (0, 0) ::
  (List.range 15).map (fun i => (i + 1, 0)) ++
  (List.range 15).flatMap fun i =>
    let a := i + 1
    (List.range 15).filterMap fun j =>
      let b := j + 1
      let c := a ^^^ b
      if a < b ∧ b < c then some (a, b) else none

def t2Arr (arr : Fin 16 → ℕ) (A B : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a0, a1, a2, a3) := A
  let (b0, b1, b2, b3) := B
  decide (1024 ≤
    arrGet arr (a0 ^^^ b0) + arrGet arr (a0 ^^^ b1) + arrGet arr (a0 ^^^ b2) + arrGet arr (a0 ^^^ b3) +
    arrGet arr (a1 ^^^ b0) + arrGet arr (a1 ^^^ b1) + arrGet arr (a1 ^^^ b2) + arrGet arr (a1 ^^^ b3) +
    arrGet arr (a2 ^^^ b0) + arrGet arr (a2 ^^^ b1) + arrGet arr (a2 ^^^ b2) + arrGet arr (a2 ^^^ b3) +
    arrGet arr (a3 ^^^ b0) + arrGet arr (a3 ^^^ b1) + arrGet arr (a3 ^^^ b2) + arrGet arr (a3 ^^^ b3))

def survCosets (arr : Fin 16 → ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 16).flatMap fun c =>
    subgroups4.filterMap fun (u, v) =>
      let x0 := c; let x1 := c ^^^ u; let x2 := c ^^^ v; let x3 := c ^^^ u ^^^ v
      if 512 ≤ arrGet arr x0 + arrGet arr x1 + arrGet arr x2 + arrGet arr x3 then some (x0, x1, x2, x3) else none

/-- Check whether `arr` has NO `(t1, t2)`-triangle across all `(c, subgroup)` cosets. -/
def noTriangle (arr : Fin 16 → ℕ) : Bool :=
  if (List.range 16).all (fun x => arrGet arr x < 128) then true
  else
    let cosets := survCosets arr
    cosets.all fun A =>
      let nbrs := cosets.filter (fun B => t2Arr arr A B)
      nbrs.all fun B => nbrs.all fun C => !(t2Arr arr B C)

/-- Check whether every coset participating in any `(t1, t2)`-triangle has `u = v = 0` (purely depth-1)
and either `c = 15 ^^^ (1 <<< k)` or `(c >>> k) % 2 = 1`. -/
def allTriCosetsDepth1 (arr : Fin 16 → ℕ) (k : ℕ) : Bool :=
  let cosets := survCosets arr
  cosets.all fun A =>
    let nbrs := cosets.filter (fun B => t2Arr arr A B)
    if nbrs.any (fun B => nbrs.any (fun C => t2Arr arr B C)) then
      let (a0, a1, a2, a3) := A
      decide (a0 = a1 ∧ a0 = a2 ∧ a0 = a3 ∧ (a0 = 15 ^^^ (1 <<< k) ∨ (a0 >>> k) % 2 = 1))
    else true

/-- Every pair `(u, v) ∈ (Fin 16)^2` has the exact same 4-element XOR multiset `{0, u, v, u^v}`
as some canonical generator in `subgroups4`. -/
lemma exists_subgroups4_perm (u v : Fin 16) :
    ∃ p ∈ subgroups4,
      ∀ (f : ℕ → ℕ) (c : Fin 16),
        f c.val + f (c.val ^^^ u.val) + f (c.val ^^^ v.val) + f (c.val ^^^ u.val ^^^ v.val) =
        f c.val + f (c.val ^^^ p.1) + f (c.val ^^^ p.2) + f (c.val ^^^ p.1 ^^^ p.2) := by
  have hmem : ∀ u v : Fin 16, canonPair u.val v.val ∈ subgroups4 := by decide
  exact ⟨canonPair u.val v.val, hmem u v, fun f c => sum4_canonPair u v f c.val⟩

/-- Predicate characterizing the 16 surviving canonical `h = 4` topologies:
at most one nonzero helper, and if `p3` is dim-2 then `p3 ∈ {8, 9, 11}` (`(1,2), (1,4), (2,4)`). -/
def isSurvivingTopo (p1 : Fin 2) (p2 : Fin 5) (p3 : Fin 15) : Bool :=
  (p1 == 0 && p2 == 0 && (p3.val ≤ 7 || p3 == 8 || p3 == 9 || p3 == 11)) ||
  (p1 == 0 && p2 != 0 && p3 == 0) ||
  (p1 != 0 && p2 == 0 && p3 == 0)

private lemma h4_noTri_00 : ∀ p3 : Fin 15, isSurvivingTopo 0 0 p3 = false → noTriangle (dp4Arr 0 0 p3) = true := by decide
private lemma h4_noTri_01 : ∀ p3 : Fin 15, isSurvivingTopo 0 1 p3 = false → noTriangle (dp4Arr 0 1 p3) = true := by decide
private lemma h4_noTri_02 : ∀ p3 : Fin 15, isSurvivingTopo 0 2 p3 = false → noTriangle (dp4Arr 0 2 p3) = true := by decide
private lemma h4_noTri_03 : ∀ p3 : Fin 15, isSurvivingTopo 0 3 p3 = false → noTriangle (dp4Arr 0 3 p3) = true := by decide
private lemma h4_noTri_04 : ∀ p3 : Fin 15, isSurvivingTopo 0 4 p3 = false → noTriangle (dp4Arr 0 4 p3) = true := by decide
private lemma h4_noTri_10 : ∀ p3 : Fin 15, isSurvivingTopo 1 0 p3 = false → noTriangle (dp4Arr 1 0 p3) = true := by decide
private lemma h4_noTri_11 : ∀ p3 : Fin 15, isSurvivingTopo 1 1 p3 = false → noTriangle (dp4Arr 1 1 p3) = true := by decide
private lemma h4_noTri_12 : ∀ p3 : Fin 15, isSurvivingTopo 1 2 p3 = false → noTriangle (dp4Arr 1 2 p3) = true := by decide
private lemma h4_noTri_13 : ∀ p3 : Fin 15, isSurvivingTopo 1 3 p3 = false → noTriangle (dp4Arr 1 3 p3) = true := by decide
private lemma h4_noTri_14 : ∀ p3 : Fin 15, isSurvivingTopo 1 4 p3 = false → noTriangle (dp4Arr 1 4 p3) = true := by decide

/-- **Pure-Kernel 150-Topology Triangle Classification (`h = 4, m = 4`):**
Every non-surviving canonical `h = 4` topology has ZERO `(t1, t2)`-triangles! -/
lemma h4_m4_non_surviving_noTriangle (p1 : Fin 2) (p2 : Fin 5) (p3 : Fin 15)
    (h : isSurvivingTopo p1 p2 p3 = false) : noTriangle (dp4Arr p1 p2 p3) = true := by
  fin_cases p1 <;> fin_cases p2
  · exact h4_noTri_00 p3 h
  · exact h4_noTri_01 p3 h
  · exact h4_noTri_02 p3 h
  · exact h4_noTri_03 p3 h
  · exact h4_noTri_04 p3 h
  · exact h4_noTri_10 p3 h
  · exact h4_noTri_11 p3 h
  · exact h4_noTri_12 p3 h
  · exact h4_noTri_13 p3 h
  · exact h4_noTri_14 p3 h

/-- **Pure-Kernel Dim-2 Terminal Depth-1 Theorem:**
On all 4 surviving `dim = 2` topologies (`(1,2), (1,4), (2,4)` at `k = 3`, and `(1,2)` at `k = 2`),
every coset participating in ANY `(t1, t2)`-triangle is purely depth-1 (`uT = vT = 0`) and has either
`c = 15 ^^^ (1 <<< k)` or bit `k` of `c` equal to `1`! -/
lemma h4_m4_dim2_allTriCosetsDepth1 :
    allTriCosetsDepth1 (dp4Arr 0 0 8) 3 = true ∧
    allTriCosetsDepth1 (dp4Arr 0 0 9) 3 = true ∧
    allTriCosetsDepth1 (dp4Arr 0 0 11) 3 = true ∧
    allTriCosetsDepth1 (dp4Arr 0 4 0) 2 = true := by
  decide

lemma pairSumArr_eq_t2Arr (arr : Fin 16 → ℕ) (c u v c' u' v' : Fin 16) (p q : ℕ × ℕ)
    (hp : ∀ (f : ℕ → ℕ) (x : Fin 16), f x.val + f (x.val ^^^ u.val) + f (x.val ^^^ v.val) + f (x.val ^^^ u.val ^^^ v.val) =
      f x.val + f (x.val ^^^ p.1) + f (x.val ^^^ p.2) + f (x.val ^^^ p.1 ^^^ p.2))
    (hq : ∀ (f : ℕ → ℕ) (x : Fin 16), f x.val + f (x.val ^^^ u'.val) + f (x.val ^^^ v'.val) + f (x.val ^^^ u'.val ^^^ v'.val) =
      f x.val + f (x.val ^^^ q.1) + f (x.val ^^^ q.2) + f (x.val ^^^ q.1 ^^^ q.2))
    (h1024 : 1024 ≤ pairSumArr arr c u v c' u' v') :
    t2Arr arr (c.val, c.val ^^^ p.1, c.val ^^^ p.2, c.val ^^^ p.1 ^^^ p.2)
              (c'.val, c'.val ^^^ q.1, c'.val ^^^ q.2, c'.val ^^^ q.1 ^^^ q.2) = true := by
  unfold t2Arr
  rw [decide_eq_true_eq]
  have hrow : ∀ a : ℕ,
      arrGet arr (a ^^^ c'.val) + arrGet arr (a ^^^ (c'.val ^^^ u'.val)) + arrGet arr (a ^^^ (c'.val ^^^ v'.val)) +
        arrGet arr (a ^^^ (c'.val ^^^ u'.val ^^^ v'.val)) =
      arrGet arr (a ^^^ c'.val) + arrGet arr (a ^^^ (c'.val ^^^ q.1)) + arrGet arr (a ^^^ (c'.val ^^^ q.2)) +
        arrGet arr (a ^^^ (c'.val ^^^ q.1 ^^^ q.2)) :=
    fun a => hq (fun t => arrGet arr (a ^^^ t)) c'
  have hstep1 :
      (arrGet arr (c.val ^^^ c'.val) + arrGet arr (c.val ^^^ (c'.val ^^^ u'.val)) +
        arrGet arr (c.val ^^^ (c'.val ^^^ v'.val)) + arrGet arr (c.val ^^^ (c'.val ^^^ u'.val ^^^ v'.val))) +
      (arrGet arr ((c.val ^^^ u.val) ^^^ c'.val) + arrGet arr ((c.val ^^^ u.val) ^^^ (c'.val ^^^ u'.val)) +
        arrGet arr ((c.val ^^^ u.val) ^^^ (c'.val ^^^ v'.val)) + arrGet arr ((c.val ^^^ u.val) ^^^ (c'.val ^^^ u'.val ^^^ v'.val))) +
      (arrGet arr ((c.val ^^^ v.val) ^^^ c'.val) + arrGet arr ((c.val ^^^ v.val) ^^^ (c'.val ^^^ u'.val)) +
        arrGet arr ((c.val ^^^ v.val) ^^^ (c'.val ^^^ v'.val)) + arrGet arr ((c.val ^^^ v.val) ^^^ (c'.val ^^^ u'.val ^^^ v'.val))) +
      (arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ c'.val) + arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ (c'.val ^^^ u'.val)) +
        arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ (c'.val ^^^ v'.val)) + arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ (c'.val ^^^ u'.val ^^^ v'.val))) =
      (arrGet arr (c.val ^^^ c'.val) + arrGet arr (c.val ^^^ (c'.val ^^^ q.1)) +
        arrGet arr (c.val ^^^ (c'.val ^^^ q.2)) + arrGet arr (c.val ^^^ (c'.val ^^^ q.1 ^^^ q.2))) +
      (arrGet arr ((c.val ^^^ u.val) ^^^ c'.val) + arrGet arr ((c.val ^^^ u.val) ^^^ (c'.val ^^^ q.1)) +
        arrGet arr ((c.val ^^^ u.val) ^^^ (c'.val ^^^ q.2)) + arrGet arr ((c.val ^^^ u.val) ^^^ (c'.val ^^^ q.1 ^^^ q.2))) +
      (arrGet arr ((c.val ^^^ v.val) ^^^ c'.val) + arrGet arr ((c.val ^^^ v.val) ^^^ (c'.val ^^^ q.1)) +
        arrGet arr ((c.val ^^^ v.val) ^^^ (c'.val ^^^ q.2)) + arrGet arr ((c.val ^^^ v.val) ^^^ (c'.val ^^^ q.1 ^^^ q.2))) +
      (arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ c'.val) + arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ (c'.val ^^^ q.1)) +
        arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ (c'.val ^^^ q.2)) + arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ (c'.val ^^^ q.1 ^^^ q.2))) := by
    rw [hrow, hrow, hrow, hrow]
  have hstep2 := hp (fun a =>
    arrGet arr (a ^^^ c'.val) + arrGet arr (a ^^^ (c'.val ^^^ q.1)) + arrGet arr (a ^^^ (c'.val ^^^ q.2)) +
    arrGet arr (a ^^^ (c'.val ^^^ q.1 ^^^ q.2))) c
  unfold pairSumArr at h1024
  change 1024 ≤
    arrGet arr (c.val ^^^ c'.val) + arrGet arr (c.val ^^^ (c'.val ^^^ u'.val)) +
    arrGet arr (c.val ^^^ (c'.val ^^^ v'.val)) + arrGet arr (c.val ^^^ (c'.val ^^^ u'.val ^^^ v'.val)) +
    arrGet arr ((c.val ^^^ u.val) ^^^ c'.val) + arrGet arr ((c.val ^^^ u.val) ^^^ (c'.val ^^^ u'.val)) +
    arrGet arr ((c.val ^^^ u.val) ^^^ (c'.val ^^^ v'.val)) + arrGet arr ((c.val ^^^ u.val) ^^^ (c'.val ^^^ u'.val ^^^ v'.val)) +
    arrGet arr ((c.val ^^^ v.val) ^^^ c'.val) + arrGet arr ((c.val ^^^ v.val) ^^^ (c'.val ^^^ u'.val)) +
    arrGet arr ((c.val ^^^ v.val) ^^^ (c'.val ^^^ v'.val)) + arrGet arr ((c.val ^^^ v.val) ^^^ (c'.val ^^^ u'.val ^^^ v'.val)) +
    arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ c'.val) + arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ (c'.val ^^^ u'.val)) +
    arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ (c'.val ^^^ v'.val)) + arrGet arr ((c.val ^^^ u.val ^^^ v.val) ^^^ (c'.val ^^^ u'.val ^^^ v'.val)) at h1024
  omega

lemma mem_survCosets_of_t1Ok (arr : Fin 16 → ℕ) (c u v : Fin 16) (p : ℕ × ℕ)
    (hpmem : p ∈ subgroups4) (ht1 : t1Ok arr c u v = true)
    (hp : ∀ (f : ℕ → ℕ) (x : Fin 16), f x.val + f (x.val ^^^ u.val) + f (x.val ^^^ v.val) + f (x.val ^^^ u.val ^^^ v.val) =
      f x.val + f (x.val ^^^ p.1) + f (x.val ^^^ p.2) + f (x.val ^^^ p.1 ^^^ p.2)) :
    (c.val, c.val ^^^ p.1, c.val ^^^ p.2, c.val ^^^ p.1 ^^^ p.2) ∈ survCosets arr := by
  have hge : 512 ≤ arrGet arr c.val + arrGet arr (c.val ^^^ p.1) + arrGet arr (c.val ^^^ p.2) +
      arrGet arr (c.val ^^^ p.1 ^^^ p.2) := by
    rw [← hp (arrGet arr) c]
    simp only [t1Ok, decide_eq_true_eq] at ht1
    have hx1 : c.val ^^^ u.val < 16 := Nat.xor_lt_two_pow (n := 4) c.isLt u.isLt
    have hx2 : c.val ^^^ v.val < 16 := Nat.xor_lt_two_pow (n := 4) c.isLt v.isLt
    have hx3 : c.val ^^^ u.val ^^^ v.val < 16 := Nat.xor_lt_two_pow (n := 4) hx1 v.isLt
    simpa [arrGet, c.isLt, hx1, hx2, hx3] using ht1
  unfold survCosets
  rw [List.mem_flatMap]; refine ⟨c.val, List.mem_range.mpr c.isLt, ?_⟩
  rw [List.mem_filterMap]; refine ⟨p, hpmem, ?_⟩
  simp [hge]

/-- Bridge from `noTriangle (dp4Arr p1 p2 p3) = true` to impossibility of any 3 cosets satisfying `t1` and `t2`. -/
lemma not_triangle_of_noTriangle {arr : Fin 16 → ℕ} (hno : noTriangle arr = true)
    (c0 u0 v0 c1 u1 v1 c2 u2 v2 : Fin 16)
    (ht1_0 : t1Ok arr c0 u0 v0 = true)
    (ht1_1 : t1Ok arr c1 u1 v1 = true)
    (ht1_2 : t1Ok arr c2 u2 v2 = true)
    (ht2_01 : 1024 ≤ pairSumArr arr c0 u0 v0 c1 u1 v1)
    (ht2_02 : 1024 ≤ pairSumArr arr c0 u0 v0 c2 u2 v2)
    (ht2_12 : 1024 ≤ pairSumArr arr c1 u1 v1 c2 u2 v2) : False := by
  rcases exists_subgroups4_perm u0 v0 with ⟨p0, hp0_mem, hp0⟩
  rcases exists_subgroups4_perm u1 v1 with ⟨p1, hp1_mem, hp1⟩
  rcases exists_subgroups4_perm u2 v2 with ⟨p2, hp2_mem, hp2⟩
  let A0 := (c0.val, c0.val ^^^ p0.1, c0.val ^^^ p0.2, c0.val ^^^ p0.1 ^^^ p0.2)
  let A1 := (c1.val, c1.val ^^^ p1.1, c1.val ^^^ p1.2, c1.val ^^^ p1.1 ^^^ p1.2)
  let A2 := (c2.val, c2.val ^^^ p2.1, c2.val ^^^ p2.2, c2.val ^^^ p2.1 ^^^ p2.2)
  have hA0 : A0 ∈ survCosets arr := mem_survCosets_of_t1Ok arr c0 u0 v0 p0 hp0_mem ht1_0 hp0
  have hA1 : A1 ∈ survCosets arr := mem_survCosets_of_t1Ok arr c1 u1 v1 p1 hp1_mem ht1_1 hp1
  have hA2 : A2 ∈ survCosets arr := mem_survCosets_of_t1Ok arr c2 u2 v2 p2 hp2_mem ht1_2 hp2
  unfold noTriangle at hno
  split_ifs at hno with hsmall
  · rw [List.all_eq_true] at hsmall
    simp only [t1Ok, decide_eq_true_eq] at ht1_0
    have h0 := hsmall c0.val (List.mem_range.mpr c0.isLt)
    have hx1 : c0.val ^^^ u0.val < 16 := Nat.xor_lt_two_pow (n := 4) c0.isLt u0.isLt
    have hx2 : c0.val ^^^ v0.val < 16 := Nat.xor_lt_two_pow (n := 4) c0.isLt v0.isLt
    have hx3 : c0.val ^^^ u0.val ^^^ v0.val < 16 := Nat.xor_lt_two_pow (n := 4) hx1 v0.isLt
    have h1 := hsmall _ (List.mem_range.mpr hx1)
    have h2 := hsmall _ (List.mem_range.mpr hx2)
    have h3 := hsmall _ (List.mem_range.mpr hx3)
    simp only [arrGet, c0.isLt, hx1, hx2, hx3, ↓reduceDIte, decide_eq_true_eq] at h0 h1 h2 h3
    omega
  · rw [List.all_eq_true] at hno
    have hstep := hno A0 hA0
    rw [List.all_eq_true] at hstep
    have h01 : t2Arr arr A0 A1 = true := pairSumArr_eq_t2Arr arr c0 u0 v0 c1 u1 v1 p0 p1 hp0 hp1 ht2_01
    have h02 : t2Arr arr A0 A2 = true := pairSumArr_eq_t2Arr arr c0 u0 v0 c2 u2 v2 p0 p2 hp0 hp2 ht2_02
    have h12 : t2Arr arr A1 A2 = true := pairSumArr_eq_t2Arr arr c1 u1 v1 c2 u2 v2 p1 p2 hp1 hp2 ht2_12
    have hA1_nbr : A1 ∈ (survCosets arr).filter (fun B => t2Arr arr A0 B) := List.mem_filter.mpr ⟨hA1, h01⟩
    have hA2_nbr : A2 ∈ (survCosets arr).filter (fun B => t2Arr arr A0 B) := List.mem_filter.mpr ⟨hA2, h02⟩
    have hstep2 := hstep A1 hA1_nbr
    rw [List.all_eq_true] at hstep2
    have hbot := hstep2 A2 hA2_nbr
    simp [h12] at hbot

/-- Bridge from `allTriCosetsDepth1 arr k = true` to `u0 = 0 ∧ v0 = 0 ∧ (c0 = 15 ^^^ (1 <<< k) ∨ bit k = 1)`. -/
lemma depth1_of_allTriCosetsDepth1 {arr : Fin 16 → ℕ} {k : ℕ}
    (hall : allTriCosetsDepth1 arr k = true)
    (c0 u0 v0 c1 u1 v1 c2 u2 v2 : Fin 16)
    (ht1_0 : t1Ok arr c0 u0 v0 = true)
    (ht1_1 : t1Ok arr c1 u1 v1 = true)
    (ht1_2 : t1Ok arr c2 u2 v2 = true)
    (ht2_01 : 1024 ≤ pairSumArr arr c0 u0 v0 c1 u1 v1)
    (ht2_02 : 1024 ≤ pairSumArr arr c0 u0 v0 c2 u2 v2)
    (ht2_12 : 1024 ≤ pairSumArr arr c1 u1 v1 c2 u2 v2) :
    u0 = 0 ∧ v0 = 0 ∧ (c0.val = 15 ^^^ (1 <<< k) ∨ (c0.val >>> k) % 2 = 1) := by
  rcases exists_subgroups4_perm u0 v0 with ⟨p0, hp0_mem, hp0⟩
  rcases exists_subgroups4_perm u1 v1 with ⟨p1, hp1_mem, hp1⟩
  rcases exists_subgroups4_perm u2 v2 with ⟨p2, hp2_mem, hp2⟩
  let A0 := (c0.val, c0.val ^^^ p0.1, c0.val ^^^ p0.2, c0.val ^^^ p0.1 ^^^ p0.2)
  let A1 := (c1.val, c1.val ^^^ p1.1, c1.val ^^^ p1.2, c1.val ^^^ p1.1 ^^^ p1.2)
  let A2 := (c2.val, c2.val ^^^ p2.1, c2.val ^^^ p2.2, c2.val ^^^ p2.1 ^^^ p2.2)
  have hA0 : A0 ∈ survCosets arr := mem_survCosets_of_t1Ok arr c0 u0 v0 p0 hp0_mem ht1_0 hp0
  have hA1 : A1 ∈ survCosets arr := mem_survCosets_of_t1Ok arr c1 u1 v1 p1 hp1_mem ht1_1 hp1
  have hA2 : A2 ∈ survCosets arr := mem_survCosets_of_t1Ok arr c2 u2 v2 p2 hp2_mem ht1_2 hp2
  unfold allTriCosetsDepth1 at hall
  rw [List.all_eq_true] at hall
  have hstep := hall A0 hA0
  have h01 : t2Arr arr A0 A1 = true := pairSumArr_eq_t2Arr arr c0 u0 v0 c1 u1 v1 p0 p1 hp0 hp1 ht2_01
  have h02 : t2Arr arr A0 A2 = true := pairSumArr_eq_t2Arr arr c0 u0 v0 c2 u2 v2 p0 p2 hp0 hp2 ht2_02
  have h12 : t2Arr arr A1 A2 = true := pairSumArr_eq_t2Arr arr c1 u1 v1 c2 u2 v2 p1 p2 hp1 hp2 ht2_12
  have hA1_nbr : A1 ∈ (survCosets arr).filter (fun B => t2Arr arr A0 B) := List.mem_filter.mpr ⟨hA1, h01⟩
  have hA2_nbr : A2 ∈ (survCosets arr).filter (fun B => t2Arr arr A0 B) := List.mem_filter.mpr ⟨hA2, h02⟩
  have hany : ((survCosets arr).filter (fun B => t2Arr arr A0 B)).any
      (fun B => ((survCosets arr).filter (fun B => t2Arr arr A0 B)).any (fun C => t2Arr arr B C)) = true := by
    rw [List.any_eq_true]; refine ⟨A1, hA1_nbr, ?_⟩
    rw [List.any_eq_true]; exact ⟨A2, hA2_nbr, h12⟩
  dsimp only at hstep
  simp only [hany, ↓reduceIte, decide_eq_true_eq] at hstep
  rcases hstep with ⟨heq1, heq2, _, hck⟩
  have hp1_0 : p0.1 = 0 := by
    have h := congr_arg (fun z => c0.val ^^^ z) heq1
    rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h
    exact h.symm
  have hp2_0 : p0.2 = 0 := by
    have h := congr_arg (fun z => c0.val ^^^ z) heq2
    rw [Nat.xor_self, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h
    exact h.symm
  have hzero_uv : u0 = 0 ∧ v0 = 0 := by
    have htest := hp0 (fun z => if z = c0.val then 1 else 0) c0
    rw [hp1_0, hp2_0] at htest
    simp only [Nat.xor_zero, ↓reduceIte] at htest
    have hu0 : c0.val ^^^ u0.val = c0.val := by
      by_contra h
      split_ifs at htest <;> omega
    have hv0 : c0.val ^^^ v0.val = c0.val := by
      by_contra h
      split_ifs at htest <;> omega
    have hu : u0.val = 0 := by
      have h := congr_arg (fun z => c0.val ^^^ z) hu0
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h; exact h
    have hv : v0.val = 0 := by
      have h := congr_arg (fun z => c0.val ^^^ z) hv0
      rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h; exact h
    exact ⟨Fin.ext hu, Fin.ext hv⟩
  exact ⟨hzero_uv.1, hzero_uv.2, hck⟩

/-! ### Helper-Terminal Scan of an Arbitrary `MCCircuit` -/

/-- Partition of a circuit's `g` gates relative to target subspace `S = V ⊔ span(F)`:
given `dim(S / V) = d`, produces `d` linearly independent terminals `q : Fin d → BFun n`
spanning `S` mod `V`, and `h = g - d` helpers `H : Fin h → BFun n`, with monotone helper-count
indices `before : Fin d → ℕ` (`before i ≤ h`) and full algebraic decompositions! -/
structure HelperTerminalDecomp {n d g : ℕ} (F : Fin d → BFun n) where
  h : ℕ
  hg : d + h = g
  H : Fin h → BFun n
  q : Fin d → BFun n
  before : Fin d → ℕ
  before_le : ∀ i : Fin d, before i ≤ h
  before_mono : ∀ i j : Fin d, i ≤ j → before i ≤ before j
  q_mem_S : ∀ i : Fin d, q i ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) (Set.range F)
  q_not_prev : ∀ i : Fin d,
    q i ∉ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j}
  span_F_le : ∀ j : Fin d,
    F j ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) (Set.range q)
  uvH : ∀ r : Fin h, Vec r.val × Vec r.val
  H_decomp : ∀ r : Fin h,
    ∃ α β : BFun n,
      α ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ i : Fin d, before i ≤ r.val ∧ f = q i} ∧
      β ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ i : Fin d, before i ≤ r.val ∧ f = q i} ∧
      H r = (∑ s : Fin r.val, (uvH r).1 s • H ⟨s.val, lt_trans s.isLt r.isLt⟩ + α) *
            (∑ s : Fin r.val, (uvH r).2 s • H ⟨s.val, lt_trans s.isLt r.isLt⟩ + β)
  cT : Fin d → Vec h
  uT : Fin d → Vec h
  vT : Fin d → Vec h
  cT_zero_ge : ∀ (i : Fin d) (r : Fin h), before i ≤ r.val → cT i r = 0
  uT_zero_ge : ∀ (i : Fin d) (r : Fin h), before i ≤ r.val → uT i r = 0
  vT_zero_ge : ∀ (i : Fin d) (r : Fin h), before i ≤ r.val → vT i r = 0
  q_decomp : ∀ i : Fin d,
    ∃ α β γ : BFun n,
      α ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
      β ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
      γ ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
      q i = (∑ r : Fin h, cT i r • H r) +
            (∑ r : Fin h, uT i r • H r + α) * (∑ r : Fin h, vT i r • H r + β) + γ

lemma wireSpan_succ {n g : ℕ} (P : MCProgram n g) (k : ℕ) (hk : k < g) :
    wireSpan P (k + 1) = wireSpan P k ⊔ Submodule.span (ZMod 2) {P.gateFun ⟨k, hk⟩} := by
  unfold wireSpan
  rw [sup_assoc]
  congr 1
  rw [← Submodule.span_union]
  congr 1; ext f
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hlt : i.val < k
    · exact Or.inl ⟨i, hlt, rfl⟩
    · exact Or.inr (congr_arg P.gateFun (Fin.ext (show i.val = k by omega)))
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨⟨k, hk⟩, show k < k + 1 by omega, rfl⟩

lemma wireSpan_zero {n g : ℕ} (P : MCProgram n g) : wireSpan P 0 = affineSubmodule n := by
  unfold wireSpan
  have hempty : {f : BFun n | ∃ i : Fin g, i.val < 0 ∧ f = P.gateFun i} = ∅ := by
    ext f; simp
  rw [hempty, Submodule.span_empty, sup_bot_eq]

/-- Helper lemma: adding a single vector `v` to `W` increases `finrank ((W ⊔ span{v}) ⊓ S)` by `0` or `1`,
and if it increases by `1`, there exists `q ∈ (W ⊔ span{v}) ⊓ S` with `q ∉ W ⊓ S`, `q = v + w` (`w ∈ W`),
and `(W ⊔ span{v}) ⊓ S = (W ⊓ S) ⊔ span{q}`! -/
lemma inf_sup_span_singleton_dichotomy {n : ℕ} (W S : Submodule (ZMod 2) (BFun n)) (v : BFun n) :
    ((W ⊔ Submodule.span (ZMod 2) {v}) ⊓ S = W ⊓ S) ∨
    (∃ q ∈ S, q ∉ W ⊓ S ∧ (∃ w ∈ W, q = v + w) ∧
      (W ⊔ Submodule.span (ZMod 2) {v}) ⊓ S = (W ⊓ S) ⊔ Submodule.span (ZMod 2) {q} ∧
      W ⊔ Submodule.span (ZMod 2) {v} = W ⊔ Submodule.span (ZMod 2) {q}) := by
  by_cases hle : (W ⊔ Submodule.span (ZMod 2) {v}) ⊓ S ≤ W ⊓ S
  · exact Or.inl (le_antisymm hle (inf_le_inf_right S le_sup_left))
  · right
    have hex : ∃ q ∈ (W ⊔ Submodule.span (ZMod 2) {v}) ⊓ S, q ∉ W ⊓ S := by
      by_contra hall; push Not at hall; exact hle fun q hq => hall q hq
    rcases hex with ⟨q, ⟨hqW, hqS⟩, hqnot⟩
    rcases Submodule.mem_sup.mp hqW with ⟨w, hwW, z, hz, rfl⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    have hc1 : c = 1 := by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · exfalso; apply hqnot; exact ⟨by simpa using hwW, hqS⟩
      · rfl
    subst hc1
    have hq_eq : w + (1 : ZMod 2) • v = v + w := by rw [one_smul, add_comm]
    rw [hq_eq] at hqS hqnot
    refine ⟨v + w, hqS, hqnot, ⟨w, hwW, rfl⟩, ?_, ?_⟩
    · apply le_antisymm
      · rintro x ⟨hxW, hxS⟩
        rcases Submodule.mem_sup.mp hxW with ⟨w', hw'W, z', hz', rfl⟩
        rw [Submodule.mem_span_singleton] at hz'
        rcases hz' with ⟨a, rfl⟩
        rcases zmod2_eq_zero_or_one a with rfl | rfl
        · rw [zero_smul, add_zero] at hxS ⊢
          exact Submodule.mem_sup_left ⟨hw'W, hxS⟩
        · rw [one_smul] at hxS ⊢
          have hdiff : (w' + v) + (v + w) = w' + w := by
            ext t; simp only [Pi.add_apply]
            have h2 : (2 : ZMod 2) = 0 := rfl
            calc w' t + v t + (v t + w t) = w' t + w t + 2 * v t := by ring
              _ = w' t + w t := by rw [h2, zero_mul, add_zero]
          have hmem_inf : w' + w ∈ W ⊓ S := by
            refine ⟨W.add_mem hw'W hwW, ?_⟩
            rw [← hdiff]; exact S.add_mem hxS hqS
          have hrew : w' + v = (w' + w) + (v + w) := by
            ext t; simp only [Pi.add_apply]
            have h2 : (2 : ZMod 2) = 0 := rfl
            calc w' t + v t = w' t + v t + 2 * w t := by rw [h2, zero_mul, add_zero]
              _ = w' t + w t + (v t + w t) := by ring
          rw [hrew]
          exact Submodule.add_mem_sup hmem_inf (Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩)
      · refine sup_le (inf_le_inf_right S le_sup_left) ?_
        rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩))
                 (Submodule.mem_sup_left hwW), hqS⟩
    · apply le_antisymm
      · refine sup_le le_sup_left ?_
        rw [Submodule.span_singleton_le_iff_mem]
        have hv : v = w + (v + w) := by
          ext t; simp only [Pi.add_apply]
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc v t = v t + 2 * w t := by rw [h2, zero_mul, add_zero]
            _ = w t + (v t + w t) := by ring
        have hmem : w + (v + w) ∈ W ⊔ Submodule.span (ZMod 2) {v + w} :=
          Submodule.add_mem_sup hwW (Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩)
        rwa [← hv] at hmem
      · refine sup_le le_sup_left ?_
        rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩))
          (Submodule.mem_sup_left hwW)

/-- Inductive prefix builder for the Helper-Terminal scan of `P : MCProgram n g` against `S`. -/
lemma build_helper_terminal_prefix {n g : ℕ} (P : MCProgram n g)
    (S : Submodule (ZMod 2) (BFun n)) (hVS : affineSubmodule n ≤ S) :
    ∀ k : ℕ, k ≤ g →
      ∃ (t h : ℕ) (_htg : t + h = k)
        (H : Fin h → BFun n) (q : Fin t → BFun n) (before : Fin t → ℕ),
        (∀ i : Fin t, before i ≤ h) ∧
        (∀ i j : Fin t, i ≤ j → before i ≤ before j) ∧
        (∀ i : Fin t, q i ∈ S) ∧
        (∀ i : Fin t, q i ∉ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin t, j < i ∧ f = q j}) ∧
        (wireSpan P k ⊓ S = affineSubmodule n ⊔ Submodule.span (ZMod 2) (Set.range q)) ∧
        (wireSpan P k = affineSubmodule n ⊔ Submodule.span (ZMod 2) (Set.range H) ⊔ Submodule.span (ZMod 2) (Set.range q)) ∧
        (∃ uvH : ∀ r : Fin h, Vec r.val × Vec r.val,
          ∀ r : Fin h, ∃ α β : BFun n,
            α ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ i : Fin t, before i ≤ r.val ∧ f = q i} ∧
            β ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ i : Fin t, before i ≤ r.val ∧ f = q i} ∧
            H r = (∑ s : Fin r.val, (uvH r).1 s • H ⟨s.val, lt_trans s.isLt r.isLt⟩ + α) *
                  (∑ s : Fin r.val, (uvH r).2 s • H ⟨s.val, lt_trans s.isLt r.isLt⟩ + β)) ∧
        (∃ cT uT vT : Fin t → Vec h,
          (∀ (i : Fin t) (r : Fin h), before i ≤ r.val → cT i r = 0 ∧ uT i r = 0 ∧ vT i r = 0) ∧
          ∀ i : Fin t, ∃ α β γ : BFun n,
            α ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin t, j < i ∧ f = q j} ∧
            β ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin t, j < i ∧ f = q j} ∧
            γ ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin t, j < i ∧ f = q j} ∧
            q i = (∑ r : Fin h, cT i r • H r) +
                  (∑ r : Fin h, uT i r • H r + α) * (∑ r : Fin h, vT i r • H r + β) + γ) := by
  intro k; induction k with
  | zero =>
      intro _
      refine ⟨0, 0, rfl, Fin.elim0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_,
        ⟨fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩,
        ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
      · rw [wireSpan_zero, inf_eq_left.mpr hVS]
        have hr : Set.range (Fin.elim0 : Fin 0 → BFun n) = ∅ := Set.range_eq_empty _
        rw [hr, Submodule.span_empty, sup_bot_eq]
      · rw [wireSpan_zero]
        have hr : Set.range (Fin.elim0 : Fin 0 → BFun n) = ∅ := Set.range_eq_empty _
        rw [hr, Submodule.span_empty, sup_bot_eq, sup_bot_eq]
  | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with
        ⟨t, h, htg, H, q, before, hble, hbmono, hqS, hqnot, hinf, hws, ⟨uvH, hHdec⟩, ⟨cT, uT, vT, hzero, hqdec⟩⟩
      have hdecomp_mem : ∀ f ∈ wireSpan P k,
          ∃ (c : Vec h) (w : BFun n),
            w ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) (Set.range q) ∧
            f = (∑ r : Fin h, c r • H r) + w := by
        intro f hf
        rw [hws] at hf
        rcases Submodule.mem_sup.mp hf with ⟨a, ha, qpart, hqpart, rfl⟩
        rcases Submodule.mem_sup.mp ha with ⟨aff, haff, hpart, hhpart, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hhpart
        rcases hhpart with ⟨c, rfl⟩
        refine ⟨c, aff + qpart, Submodule.add_mem_sup haff hqpart, by abel⟩
      have hL := hdecomp_mem _ (gateLhs_mem_wireSpan P ⟨k, hk⟩)
      have hR := hdecomp_mem _ (gateRhs_mem_wireSpan P ⟨k, hk⟩)
      rcases hL with ⟨uG, αG, hαG, hLG⟩
      rcases hR with ⟨vG, βG, hβG, hRG⟩
      have hG_eq : P.gateFun ⟨k, hk⟩ =
          ((∑ r : Fin h, uG r • H r) + αG) * ((∑ r : Fin h, vG r • H r) + βG) := by
        rw [MCProgram.gateFun_eq_mul, hLG, hRG]
      rcases inf_sup_span_singleton_dichotomy (wireSpan P k) S (P.gateFun ⟨k, hk⟩) with hsame | ⟨qnew, hqnewS, hqnewnot, ⟨wG, hwG, hqnew_eq⟩, hinf_new, hws_new⟩
      · -- Helper step: append P.gateFun ⟨k, hk⟩ to H!
        let H' : Fin (h + 1) → BFun n := Fin.snoc H (P.gateFun ⟨k, hk⟩)
        let uvH' : ∀ r : Fin (h + 1), Vec r.val × Vec r.val :=
          Fin.lastCases (uG, vG) (fun r => uvH r)
        let padVec : Vec h → Vec (h + 1) := fun v => Fin.snoc v 0
        have hpad_sum : ∀ (v : Vec h), (∑ r : Fin (h + 1), padVec v r • H' r) = ∑ r : Fin h, v r • H r := by
          intro v; rw [Fin.sum_univ_castSucc]; simp [padVec, H']
        refine ⟨t, h + 1, by omega, H', q, before,
          fun i => Nat.le_succ_of_le (hble i), hbmono, hqS, hqnot, ?_, ?_, ⟨uvH', ?_⟩,
          ⟨fun i => padVec (cT i), fun i => padVec (uT i), fun i => padVec (vT i), ?_, ?_⟩⟩
        · rw [wireSpan_succ P k hk, hsame, hinf]
        · rw [wireSpan_succ P k hk, hws]
          have hrange : Set.range H' = Set.range H ∪ {P.gateFun ⟨k, hk⟩} := by
            ext f; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, H']
            constructor
            · rintro ⟨r, rfl⟩
              refine Fin.lastCases (Or.inr (by simp)) (fun s => Or.inl ⟨s, by simp⟩) r
            · rintro (⟨s, rfl⟩ | rfl)
              · exact ⟨s.castSucc, by simp⟩
              · exact ⟨Fin.last h, by simp⟩
          rw [hrange, Submodule.span_union]; ac_rfl
        · intro r
          refine Fin.lastCases ?_ ?_ r
          · refine ⟨αG, βG, ?_, ?_, ?_⟩
            · have hsub : Set.range q ≤ {f | ∃ i : Fin t, before i ≤ h ∧ f = q i} := by
                rintro _ ⟨i, rfl⟩; exact ⟨i, hble i, rfl⟩
              exact (sup_le_sup_left (Submodule.span_mono hsub) (affineSubmodule n)) hαG
            · have hsub : Set.range q ≤ {f | ∃ i : Fin t, before i ≤ h ∧ f = q i} := by
                rintro _ ⟨i, rfl⟩; exact ⟨i, hble i, rfl⟩
              exact (sup_le_sup_left (Submodule.span_mono hsub) (affineSubmodule n)) hβG
            · simp only [H', Fin.snoc_last, uvH', Fin.lastCases_last]
              rw [hG_eq]
              congr 1 <;> [congr 1; congr 1] <;>
                exact Finset.sum_congr rfl fun s _ => by
                  have hc : (⟨s.val, lt_trans s.isLt (Fin.last h).isLt⟩ : Fin (h + 1)) = s.castSucc := rfl
                  rw [hc, Fin.snoc_castSucc]
          · intro s
            rcases hHdec s with ⟨α, β, hα, hβ, hHs⟩
            refine ⟨α, β, hα, hβ, ?_⟩
            simp only [H', Fin.snoc_castSucc, uvH', Fin.lastCases_castSucc]
            rw [hHs]
            congr 1 <;> [congr 1; congr 1] <;>
              exact Finset.sum_congr rfl fun m _ => by
                have hc : (⟨m.val, lt_trans m.isLt s.castSucc.isLt⟩ : Fin (h + 1)) =
                    (⟨m.val, lt_trans m.isLt s.isLt⟩ : Fin h).castSucc := rfl
                rw [hc, Fin.snoc_castSucc]
        · intro i r hbr
          refine Fin.lastCases ?_ ?_ r hbr
          · intro _; simp [padVec]
          · intro s hle; simp only [Fin.val_castSucc] at hle
            simpa [padVec] using hzero i s hle
        · intro i
          rcases hqdec i with ⟨α, β, γ, hα, hβ, hγ, hqi⟩
          exact ⟨α, β, γ, hα, hβ, hγ, by simp only [hpad_sum]; exact hqi⟩
      · -- Terminal step: append qnew to q with before = h!
        let q' : Fin (t + 1) → BFun n := Fin.snoc q qnew
        let before' : Fin (t + 1) → ℕ := Fin.snoc before h
        rcases hdecomp_mem wG hwG with ⟨cG, γG, hγG, hwG_eq⟩
        have hqnew_dec : qnew = (∑ r : Fin h, cG r • H r) +
            ((∑ r : Fin h, uG r • H r) + αG) * ((∑ r : Fin h, vG r • H r) + βG) + γG := by
          rw [hqnew_eq, hG_eq, hwG_eq]; abel
        have hsub_lt : ∀ i : Fin t,
            {f : BFun n | ∃ j : Fin t, j < i ∧ f = q j} =
            {f : BFun n | ∃ j : Fin (t + 1), j < i.castSucc ∧ f = q' j} := by
          intro i; ext f; simp only [Set.mem_ofPred_eq, q']
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, by simp⟩
          · rintro ⟨j, hj, rfl⟩
            refine Fin.lastCases (fun hlt => (not_lt.mpr (Fin.le_last i.castSucc) hlt).elim)
              (fun s hlt => ⟨s, Fin.castSucc_lt_castSucc_iff.mp hlt, by simp⟩) j hj
        have hsub_last : {f : BFun n | ∃ j : Fin (t + 1), j < Fin.last t ∧ f = q' j} = Set.range q := by
          ext f; simp only [Set.mem_ofPred_eq, Set.mem_range, q']
          constructor
          · rintro ⟨j, hj, rfl⟩
            refine Fin.lastCases (fun hlt => (lt_irrefl _ hlt).elim) (fun s _ => ⟨s, by simp⟩) j hj
          · rintro ⟨s, rfl⟩; exact ⟨s.castSucc, Fin.castSucc_lt_last s, by simp⟩
        have hsub_le : ∀ r : Fin h,
            {f : BFun n | ∃ i : Fin t, before i ≤ r.val ∧ f = q i} =
            {f : BFun n | ∃ i : Fin (t + 1), before' i ≤ r.val ∧ f = q' i} := by
          intro r; ext f; simp only [Set.mem_ofPred_eq, before', q']
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨i.castSucc, by simpa using hi, by simp⟩
          · rintro ⟨i, hi, rfl⟩
            refine Fin.lastCases (fun hle => (by simp at hle; omega))
              (fun s hle => ⟨s, by simpa using hle, by simp⟩) i hi
        have hrange_q : Set.range q' = Set.range q ∪ {qnew} := by
          ext f; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, q']
          constructor
          · rintro ⟨i, rfl⟩; exact Fin.lastCases (Or.inr (by simp)) (fun s => Or.inl ⟨s, by simp⟩) i
          · rintro (⟨s, rfl⟩ | rfl)
            · exact ⟨s.castSucc, by simp⟩
            · exact ⟨Fin.last t, by simp⟩
        refine ⟨t + 1, h, by omega, H, q', before', ?_, ?_, ?_, ?_, ?_, ?_, ⟨uvH, ?_⟩,
          ⟨Fin.snoc cT cG, Fin.snoc uT uG, Fin.snoc vT vG, ?_, ?_⟩⟩
        · intro i; exact Fin.lastCases (by simp [before']) (fun s => by simpa [before'] using hble s) i
        · intro i j hij
          refine Fin.lastCases ?_ ?_ j hij
          · intro _; simp only [before', Fin.snoc_last]
            exact Fin.lastCases (by simp) (fun s => by simpa using hble s) i
          · intro js hij'
            refine Fin.lastCases ?_ ?_ i hij'
            · intro hbad; exfalso; exact not_lt.mpr hbad (Fin.castSucc_lt_last js)
            · intro is hle; simp only [before', Fin.snoc_castSucc]
              exact hbmono is js (Fin.castSucc_le_castSucc_iff.mp hle)
        · intro i; exact Fin.lastCases (by simpa [q'] using hqnewS) (fun s => by simpa [q'] using hqS s) i
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [q', Fin.snoc_last, hsub_last]; rw [← hinf]; exact hqnewnot
          · intro s; simp only [q', Fin.snoc_castSucc, ← hsub_lt s]; exact hqnot s
        · rw [wireSpan_succ P k hk, hinf_new, hinf, hrange_q, Submodule.span_union]; ac_rfl
        · rw [wireSpan_succ P k hk, hws_new, hws, hrange_q, Submodule.span_union]; ac_rfl
        · intro r; rw [← hsub_le r]; exact hHdec r
        · intro i r hbr
          refine Fin.lastCases ?_ ?_ i hbr
          · intro hbad; simp [before'] at hbad; omega
          · intro s hle; simp only [Fin.snoc_castSucc]
            exact hzero s r (by simpa [before'] using hle)
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · refine ⟨αG, βG, γG, ?_, ?_, ?_, ?_⟩
            · rw [hsub_last]; exact hαG
            · rw [hsub_last]; exact hβG
            · rw [hsub_last]; exact hγG
            · simpa [q'] using hqnew_dec
          · intro s
            simp only [q', Fin.snoc_castSucc, ← hsub_lt s]
            exact hqdec s

/-- Complete Helper-Terminal Decomposition for any circuit `C : MCCircuit n d` computing `F : Fin d → BFun n`
whose `d` outputs are linearly independent modulo `affineSubmodule n`. -/
lemma exists_helper_terminal_decomp {n d : ℕ} {F : Fin d → BFun n}
    (hF_indep : ∀ c : Fin d → ZMod 2, c ≠ 0 → linComb c F ∉ affineSubmodule n)
    (C : MCCircuit n d) (hC : C.computes F) :
    Nonempty (HelperTerminalDecomp (g := C.mcSize) F) := by
  classical
  let S : Submodule (ZMod 2) (BFun n) := affineSubmodule n ⊔ Submodule.span (ZMod 2) (Set.range F)
  have hS_le_wg : S ≤ wireSpan C.program C.mcSize := by
    refine sup_le le_sup_left ?_
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hFj : F j = fun x => (C.outputs j).eval (C.program.allWires x) := funext fun x => (hC x j).symm
    rw [hFj]; exact affine_eval_mem_wireSpan C.program (C.outputs j)
  rcases build_helper_terminal_prefix C.program S le_sup_left C.mcSize le_rfl with
    ⟨t, h, htg, H, q, before, hble, hbmono, hqS, hqnot, hinf, _, ⟨uvH, hHdec⟩, ⟨cT, uT, vT, hzero, hqdec⟩⟩
  rw [inf_eq_right.mpr hS_le_wg] at hinf
  have hfin_F : Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) (affineSubmodule n) + d := by
    have hli : LinearIndependent (ZMod 2) F := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      by_contra hne
      have hcne : c ≠ 0 := fun h0 => hne (fun i => by rw [h0]; rfl)
      have h0 : linComb c F = 0 := hc
      exact hF_indep c hcne (by rw [h0]; exact (affineSubmodule n).zero_mem)
    have hdisj : affineSubmodule n ⊓ Submodule.span (ZMod 2) (Set.range F) = ⊥ := by
      rw [eq_bot_iff]; rintro f ⟨hfV, hfF⟩
      change f ∈ Submodule.span (ZMod 2) (Set.range F) at hfF
      rw [Submodule.mem_span_range_iff_exists_fun] at hfF
      rcases hfF with ⟨c, rfl⟩
      by_cases hc : c = 0
      · subst hc; simp
      · exact (hF_indep c hc hfV).elim
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (affineSubmodule n) (Submodule.span (ZMod 2) (Set.range F))
    rw [hdisj, finrank_bot, add_zero, finrank_span_eq_card hli, Fintype.card_fin] at hsup
    exact hsup
  have hfin_q : Module.finrank (ZMod 2) ↥(affineSubmodule n ⊔ Submodule.span (ZMod 2) (Set.range q)) =
      Module.finrank (ZMod 2) (affineSubmodule n) + t := by
    have hstep : ∀ m : ℕ, m ≤ t →
        Module.finrank (ZMod 2) ↥(affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin t, j.val < m ∧ f = q j}) =
        Module.finrank (ZMod 2) (affineSubmodule n) + m := by
      intro m; induction m with
      | zero =>
          intro _
          have hempty : {f : BFun n | ∃ j : Fin t, j.val < 0 ∧ f = q j} = ∅ := by ext f; simp
          rw [hempty, Submodule.span_empty, sup_bot_eq, add_zero]
      | succ m ihm =>
          intro hm
          let im : Fin t := ⟨m, hm⟩
          have hset : {f : BFun n | ∃ j : Fin t, j.val < m + 1 ∧ f = q j} =
              {f : BFun n | ∃ j : Fin t, j.val < m ∧ f = q j} ∪ {q im} := by
            ext f; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
            constructor
            · rintro ⟨j, hj, rfl⟩
              by_cases hlt : j.val < m
              · exact Or.inl ⟨j, hlt, rfl⟩
              · exact Or.inr (congr_arg q (Fin.ext (show j.val = m by omega)))
            · rintro (⟨j, hj, rfl⟩ | rfl)
              · exact ⟨j, by omega, rfl⟩
              · exact ⟨im, show m < m + 1 by omega, rfl⟩
          rw [hset, Submodule.span_union, ← sup_assoc]
          let A := affineSubmodule n ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin t, j.val < m ∧ f = q j}
          have hqnotA : q im ∉ A := by
            have heq : {f : BFun n | ∃ j : Fin t, j < im ∧ f = q j} =
                {f : BFun n | ∃ j : Fin t, j.val < m ∧ f = q j} := by
              ext f; simp [im, Fin.lt_def]
            simpa [A, heq] using hqnot im
          have hdisj : A ⊓ Submodule.span (ZMod 2) {q im} = ⊥ := by
            rw [eq_bot_iff]; rintro x ⟨hxA, hxsp⟩
            change x ∈ Submodule.span (ZMod 2) {q im} at hxsp
            rw [Submodule.mem_span_singleton] at hxsp
            rcases hxsp with ⟨c, rfl⟩
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · simp
            · rw [one_smul] at hxA; exact (hqnotA hxA).elim
          have hqne : q im ≠ 0 := fun h0 => hqnotA (h0 ▸ A.zero_mem)
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span (ZMod 2) {q im})
          rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hqne] at hsup
          rw [hsup, ihm (Nat.le_of_succ_le hm)]; omega
    have hfull : {f : BFun n | ∃ j : Fin t, j.val < t ∧ f = q j} = Set.range q := by
      ext f; simp [eq_comm]
    rw [← hfull]; exact hstep t le_rfl
  have htd : t = d := by rw [← hinf, hfin_F] at hfin_q; omega
  subst htd
  refine ⟨⟨h, htg, H, q, before, hble, hbmono, hqS, hqnot, ?_, uvH, hHdec, cT, uT, vT,
    fun i r hr => (hzero i r hr).1, fun i r hr => (hzero i r hr).2.1, fun i r hr => (hzero i r hr).2.2,
    hqdec⟩⟩
  intro j
  rw [← hinf]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)

/-! ## Section 4: Universal Bent Slack-4 Rigidity at `(n = 8, d ≥ 3, m = 4)` -/

/-- Convenience: any `f ∈ S \ V` (for a bent quadratic map `F : Fin d → BFun 8` where every nonzero
`linComb c F` has `quadRank = 8`) is quadratic, has `quadRank f = 8`, and satisfies `|biasSum f| ≤ 16`. -/
lemma bent8_mem_S_props {d : ℕ} {F : Fin d → BFun 8}
    (hF_quad : ∀ j, IsQuad (F j))
    (hF_rk8 : ∀ c : Fin d → ZMod 2, c ≠ 0 → quadRank (linComb c F) = 8)
    {f : BFun 8} (hfS : f ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F)) :
    IsQuad f ∧ (f ∉ affineSubmodule 8 → quadRank f = 8 ∧ |biasSum f| ≤ 16) := by
  rcases Submodule.mem_sup.mp hfS with ⟨aff, haff, g, hg, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hg
  rcases hg with ⟨c, rfl⟩
  have haff_q : IsQuad aff := isQuad_of_isAffine haff
  have hc_q : IsQuad (linComb c F) := isQuad_sum Finset.univ _ fun j _ => isQuad_smul (c j) (hF_quad j)
  have hfq : IsQuad (aff + linComb c F) := isQuad_add haff_q hc_q
  refine ⟨hfq, fun hnot => ?_⟩
  have hc_ne : c ≠ 0 := by
    intro h0; subst h0; apply hnot
    simpa [linComb] using haff
  have hpm : polarMat (aff + linComb c F) = polarMat (linComb c F) := by
    rw [polarMat_add, ((isAffine_iff_isQuad_polarMat_zero aff).mp haff).2, zero_add]
  have hrk : quadRank (aff + linComb c F) = 8 := by
    unfold quadRank; rw [hpm]; exact hF_rk8 c hc_ne
  have hbias : |biasSum (aff + linComb c F)| ≤ 16 := by
    have h16 := sixteen_mul_abs_biasSum_le_of_quadRank_ge_eight hfq (by omega)
    norm_num at h16; omega
  exact ⟨hrk, hbias⟩

/-- Helper: convert `polarMat f` for a quadratic function with `quadRank f ≤ 2` into a `wedgeMat u v`. -/
lemma polarMat_eq_wedgeMat_of_quadRank_le_two {n : ℕ} {f : BFun n} (hf : IsQuad f) (hr : quadRank f ≤ 2) :
    ∃ u v : Vec n, polarMat f = wedgeMat u v := by
  rcases exists_aff_mul_of_quadRank_le_two hf hr with ⟨u, v, g, hg, heq⟩
  refine ⟨u, v, ?_⟩
  have hfeq : f = (fun x => (0 + dotProduct u x) * (0 + dotProduct v x)) + g :=
    funext fun x => by simpa [Pi.add_apply] using heq x
  rw [hfeq, polarMat_add, polarMat_aff_mul 0 0 u v, ((isAffine_iff_isQuad_polarMat_zero g).mp hg).2, add_zero]

/-- Helper: `canonPair a b = (0, 0) ↔ a = 0 ∧ b = 0` for `a, b : Fin 16`. -/
lemma canonPair_eq_zero_iff16 (a b : Fin 16) :
    canonPair a.val b.val = (0, 0) ↔ a.val = 0 ∧ b.val = 0 := by
  decide +revert

lemma vecToNat_eq_zero_iff {k : ℕ} (v : Vec k) : vecToNat v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have := natToVec_vecToNat v
    rw [h] at this
    ext i; rw [← this]; simp [natToVec]
  · rintro rfl; exact vecToNat_zero

lemma canonPair_snd_zero16 (a b : Fin 16) :
    (canonPair a.val b.val).2 = 0 → a.val = 0 ∨ b.val = 0 ∨ a.val = b.val := by
  decide +revert

/-- Helper: if `k ≤ 4` and `(canonPair (vecToNat u) (vecToNat v)).2 = 0`, then `u = 0 ∨ v = 0 ∨ u = v`. -/
lemma dim_le_one_of_canonPair_snd_zero {k : ℕ} (hk : k ≤ 4) (u v : Vec k)
    (h : (canonPair (vecToNat u) (vecToNat v)).2 = 0) :
    u = 0 ∨ v = 0 ∨ u = v := by
  have hu16 : vecToNat u < 16 := lt_of_lt_of_le (vecToNat_lt u) (Nat.pow_le_pow_right (by omega) hk)
  have hv16 : vecToNat v < 16 := lt_of_lt_of_le (vecToNat_lt v) (Nat.pow_le_pow_right (by omega) hk)
  rcases canonPair_snd_zero16 ⟨vecToNat u, hu16⟩ ⟨vecToNat v, hv16⟩ h with hu | hv | huv
  · exact Or.inl ((vecToNat_eq_zero_iff u).mp hu)
  · exact Or.inr (Or.inl ((vecToNat_eq_zero_iff v).mp hv))
  · right; right; dsimp only at huv; rw [← natToVec_vecToNat u, ← natToVec_vecToNat v, huv]

/-- Helper: algebraic rewrite of a product `(X + α) * (Y + β)` when `X = 0 ∨ Y = 0 ∨ X = Y`
so that the second factor has zero `X`-part! -/
lemma mul_factor_elim {n : ℕ} (X α β : BFun n) (c₁ c₂ : ZMod 2) :
    ∃ (P R : BFun n),
      (P = X + α ∨ P = X + β ∨ P = α) ∧
      (R = α ∨ R = β ∨ R = α + β + fun _ => 1) ∧
      (c₁ • X + α) * (c₂ • X + β) = P * R := by
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;> rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
  · exact ⟨α, β, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), by simp⟩
  · refine ⟨X + β, α, Or.inr (Or.inl rfl), Or.inl rfl, ?_⟩
    ext x; simp [Pi.mul_apply, mul_comm]
  · refine ⟨X + α, β, Or.inl rfl, Or.inr (Or.inl rfl), ?_⟩
    ext x; simp
  · refine ⟨X + α, α + β + fun _ => 1, Or.inl rfl, Or.inr (Or.inr rfl), ?_⟩
    ext x; simp only [Pi.add_apply, Pi.mul_apply, one_smul]
    have key : ∀ x a b : ZMod 2, (x + a) * (x + b) = (x + a) * (a + b + 1) := by
      intro x a b; fin_cases x <;> fin_cases a <;> fin_cases b <;> decide
    exact key (X x) (α x) (β x)

/-- Helper: `D.before 0 ≥ 3` for any `d ≥ 1` bent quadratic map on `𝔽₂⁸`. -/
lemma bent8_before0_ge_3 {d g : ℕ} (hd : 1 ≤ d) {F : Fin d → BFun 8}
    (hF_quad : ∀ j, IsQuad (F j))
    (hF_rk8 : ∀ c : Fin d → ZMod 2, c ≠ 0 → quadRank (linComb c F) = 8)
    (D : HelperTerminalDecomp (g := g) F) :
    3 ≤ D.before ⟨0, by omega⟩ := by
  let i0 : Fin d := ⟨0, by omega⟩
  let k := D.before i0
  have hk_le : k ≤ D.h := D.before_le i0
  by_contra hlt
  have hk_lt3 : k < 3 := by dsimp only [k, i0]; omega
  rcases D.q_decomp i0 with ⟨α, β, γ, hα, hβ, hγ, hq0⟩
  have hlt0_empty : {f : BFun 8 | ∃ j : Fin d, j < i0 ∧ f = D.q j} = ∅ := by
    ext f; simp [i0, Fin.lt_def]
  rw [hlt0_empty, Submodule.span_empty, sup_bot_eq] at hα hβ hγ
  have hq0_notV : D.q i0 ∉ affineSubmodule 8 := by
    have := D.q_not_prev i0; rwa [hlt0_empty, Submodule.span_empty, sup_bot_eq] at this
  have hH_lt : ∀ r : Fin D.h, r.val < k →
      ∃ α' β' : BFun 8, α' ∈ affineSubmodule 8 ∧ β' ∈ affineSubmodule 8 ∧
        D.H r = (∑ s : Fin r.val, (D.uvH r).1 s • D.H ⟨s.val, lt_trans s.isLt r.isLt⟩ + α') *
                (∑ s : Fin r.val, (D.uvH r).2 s • D.H ⟨s.val, lt_trans s.isLt r.isLt⟩ + β') := by
    intro r hr
    rcases D.H_decomp r with ⟨α', β', hα', hβ', hHr⟩
    have hempty : {f : BFun 8 | ∃ i : Fin d, D.before i ≤ r.val ∧ f = D.q i} = ∅ := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro i hi _
      have := D.before_mono i0 i (show i0 ≤ i from Nat.zero_le i.val)
      omega
    rw [hempty, Submodule.span_empty, sup_bot_eq] at hα' hβ'
    exact ⟨α', β', hα', hβ', hHr⟩
  have hq0_bias : ∀ w ∈ affineSubmodule 8, |biasSum (D.q i0 + w)| ≤ 16 := by
    intro w hw
    have hmem : D.q i0 + w ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F) :=
      Submodule.add_mem _ (D.q_mem_S i0) (Submodule.mem_sup_left hw)
    have hnot : D.q i0 + w ∉ affineSubmodule 8 := by
      intro hV; apply hq0_notV
      have heq : D.q i0 = (D.q i0 + w) + w := by ext x; simp [add_assoc, zmod2_add_self]
      rw [heq]; exact (affineSubmodule 8).add_mem hV hw
    exact ((bent8_mem_S_props hF_quad hF_rk8 hmem).2 hnot).2
  have hsum_trunc : ∀ v : Vec D.h, (∀ r : Fin D.h, k ≤ r.val → v r = 0) →
      (∑ r : Fin D.h, v r • D.H r) =
      ∑ r : Fin k, v ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩ • D.H ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩ := by
    intro v hv
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D.h => r.val < k)]
    have hzero_hi : (∑ r ∈ Finset.univ.filter (fun r : Fin D.h => ¬ r.val < k), v r • D.H r) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        rw [hv r (by have := (Finset.mem_filter.mp hr).2; omega), zero_smul]
    rw [hzero_hi, add_zero]
    refine Finset.sum_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (by simpa using congr_arg Fin.val hab)
    · intro b _
      exact ⟨⟨b.val, lt_of_lt_of_le b.isLt hk_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
    · intro _ _; rfl
  let c0 : Vec k := fun r => D.cT i0 ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩
  let u0 : Vec k := fun r => D.uT i0 ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩
  let v0 : Vec k := fun r => D.vT i0 ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩
  have hq0_k : D.q i0 = (∑ r : Fin k, c0 r • D.H ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩) +
      (∑ r : Fin k, u0 r • D.H ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩ + α) *
      (∑ r : Fin k, v0 r • D.H ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩ + β) + γ := by
    rw [hq0, hsum_trunc _ (D.cT_zero_ge i0), hsum_trunc _ (D.uT_zero_ge i0), hsum_trunc _ (D.vT_zero_ge i0)]
  have hdp := single_terminal_dp_bound hk_le (affineSubmodule 8) D.H D.uvH hH_lt (by norm_num) hq0_bias
    c0 u0 v0 α β γ hα hβ hγ hq0_k
  have hsum_le : dpEval D.uvH k hk_le c0 + dpEval D.uvH k hk_le (c0 + u0) +
      dpEval D.uvH k hk_le (c0 + v0) + dpEval D.uvH k hk_le (c0 + u0 + v0) ≤ 4 * 4 ^ k := by
    have h0 := dpEval_le_pow D.uvH k hk_le c0
    have h1 := dpEval_le_pow D.uvH k hk_le (c0 + u0)
    have h2 := dpEval_le_pow D.uvH k hk_le (c0 + v0)
    have h3 := dpEval_le_pow D.uvH k hk_le (c0 + u0 + v0)
    omega
  have hbound_nat : 2 * 2 ^ k * 256 ≤ (4 * 4 ^ k) * 16 := by
    have hcast : ((dpEval D.uvH k hk_le c0 + dpEval D.uvH k hk_le (c0 + u0) +
        dpEval D.uvH k hk_le (c0 + v0) + dpEval D.uvH k hk_le (c0 + u0 + v0) : ℕ) : ℤ) ≤
        ((4 * 4 ^ k : ℕ) : ℤ) := by exact_mod_cast hsum_le
    have h28 : (2 : ℤ) ^ 8 = 256 := by norm_num
    rw [h28] at hdp
    have h1 : (2 * 2 ^ k * 256 : ℤ) ≤ ((4 * 4 ^ k : ℕ) : ℤ) * 16 := by nlinarith
    exact_mod_cast h1
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with hk0 | hk1 | hk2
  · rw [hk0] at hbound_nat; omega
  · rw [hk1] at hbound_nat; omega
  · rw [hk2] at hbound_nat; omega

/-- Helper: when `D.before i = 3` (for any `i : Fin d`), the `h = 3` DP forces `H_0, H_1, H_2`
to have `uvH = (0, 0)`, and forces `uT i = vT i = 0` and `cT i = (1, 1, 1)` on `{0, 1, 2}`! -/
lemma bent8_before_eq_3_pin {d g : ℕ} {F : Fin d → BFun 8}
    (hF_quad : ∀ j, IsQuad (F j))
    (hF_rk8 : ∀ c : Fin d → ZMod 2, c ≠ 0 → quadRank (linComb c F) = 8)
    (D : HelperTerminalDecomp (g := g) F)
    (i : Fin d) (hbi : D.before i = 3) :
    have h3 : 3 ≤ D.h := hbi ▸ D.before_le i
    (D.uvH ⟨1, by omega⟩ = (0, 0)) ∧
    (D.uvH ⟨2, by omega⟩ = (0, 0)) ∧
    (∀ r : Fin D.h, D.uT i r = 0 ∧ D.vT i r = 0) ∧
    (∀ r : Fin 3, D.cT i ⟨r.val, by omega⟩ = 1) := by
  have h3 : 3 ≤ D.h := hbi ▸ D.before_le i
  let W : Submodule (ZMod 2) (BFun 8) :=
    affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = D.q j}
  have hW_le_S : W ≤ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F) := by
    refine sup_le le_sup_left ?_
    rw [Submodule.span_le]; rintro _ ⟨j, _, rfl⟩; exact D.q_mem_S j
  have hH_lt : ∀ r : Fin D.h, r.val < 3 →
      ∃ α' β' : BFun 8, α' ∈ W ∧ β' ∈ W ∧
        D.H r = (∑ s : Fin r.val, (D.uvH r).1 s • D.H ⟨s.val, lt_trans s.isLt r.isLt⟩ + α') *
                (∑ s : Fin r.val, (D.uvH r).2 s • D.H ⟨s.val, lt_trans s.isLt r.isLt⟩ + β') := by
    intro r hr
    rcases D.H_decomp r with ⟨α', β', hα', hβ', hHr⟩
    have hsub : {f : BFun 8 | ∃ j : Fin d, D.before j ≤ r.val ∧ f = D.q j} ≤
        {f : BFun 8 | ∃ j : Fin d, j < i ∧ f = D.q j} := by
      rintro _ ⟨j, hj, rfl⟩
      refine ⟨j, ?_, rfl⟩
      by_contra hnot
      have hle : i ≤ j := not_lt.mp hnot
      have := D.before_mono i j hle
      omega
    exact ⟨α', β', (sup_le_sup_left (Submodule.span_mono hsub) (affineSubmodule 8)) hα',
      (sup_le_sup_left (Submodule.span_mono hsub) (affineSubmodule 8)) hβ', hHr⟩
  have hqi_bias : ∀ w ∈ W, |biasSum (D.q i + w)| ≤ 16 := by
    intro w hw
    have hmem : D.q i + w ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F) :=
      Submodule.add_mem _ (D.q_mem_S i) (hW_le_S hw)
    have hnot : D.q i + w ∉ affineSubmodule 8 := by
      intro hV; apply D.q_not_prev i
      have heq : D.q i = (D.q i + w) + w := by ext x; simp [add_assoc, zmod2_add_self]
      rw [heq]; exact W.add_mem (Submodule.mem_sup_left hV) hw
    exact ((bent8_mem_S_props hF_quad hF_rk8 hmem).2 hnot).2
  rcases D.q_decomp i with ⟨α, β, γ, hα, hβ, hγ, hqi⟩
  have hsum_trunc : ∀ v : Vec D.h, (∀ r : Fin D.h, 3 ≤ r.val → v r = 0) →
      (∑ r : Fin D.h, v r • D.H r) =
      ∑ r : Fin 3, v ⟨r.val, by omega⟩ • D.H ⟨r.val, by omega⟩ := by
    intro v hv
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D.h => r.val < 3)]
    have hzero_hi : (∑ r ∈ Finset.univ.filter (fun r : Fin D.h => ¬ r.val < 3), v r • D.H r) = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [hv r (by have := (Finset.mem_filter.mp hr).2; omega), zero_smul]
    rw [hzero_hi, add_zero]
    refine Finset.sum_bij (fun r hr => (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin 3)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (by simpa using congr_arg Fin.val hab)
    · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
    · intro _ _; rfl
  let c3 : Vec 3 := fun r => D.cT i ⟨r.val, by omega⟩
  let u3 : Vec 3 := fun r => D.uT i ⟨r.val, by omega⟩
  let v3 : Vec 3 := fun r => D.vT i ⟨r.val, by omega⟩
  have hqi_3 : D.q i = (∑ r : Fin 3, c3 r • D.H ⟨r.val, by omega⟩) +
      (∑ r : Fin 3, u3 r • D.H ⟨r.val, by omega⟩ + α) *
      (∑ r : Fin 3, v3 r • D.H ⟨r.val, by omega⟩ + β) + γ := by
    rw [hqi, hsum_trunc _ (by intro r hr; exact D.cT_zero_ge i r (by omega)),
        hsum_trunc _ (by intro r hr; exact D.uT_zero_ge i r (by omega)),
        hsum_trunc _ (by intro r hr; exact D.vT_zero_ge i r (by omega))]
  have hdp := single_terminal_dp_bound h3 W D.H D.uvH hH_lt (by norm_num) hqi_bias
    c3 u3 v3 α β γ hα hβ hγ hqi_3
  let uv3 : ∀ j : Fin 3, Vec j.val × Vec j.val := fun j => D.uvH ⟨j.val, by omega⟩
  have hdp_eq : ∀ s : Vec 3, dpEval D.uvH 3 h3 s = dpEval uv3 3 le_rfl s := fun _ => rfl
  rw [hdp_eq, hdp_eq, hdp_eq, hdp_eq,
      dpEval3_eq_dp3Nat, dpEval3_eq_dp3Nat, dpEval3_eq_dp3Nat, dpEval3_eq_dp3Nat] at hdp
  have h256 : 256 ≤ dp3Nat (vecToNat (uv3 1).1) (vecToNat (uv3 1).2)
      (vecToNat (uv3 2).1) (vecToNat (uv3 2).2) (vecToNat c3) +
      dp3Nat (vecToNat (uv3 1).1) (vecToNat (uv3 1).2)
      (vecToNat (uv3 2).1) (vecToNat (uv3 2).2) (vecToNat (c3 + u3)) +
      dp3Nat (vecToNat (uv3 1).1) (vecToNat (uv3 1).2)
      (vecToNat (uv3 2).1) (vecToNat (uv3 2).2) (vecToNat (c3 + v3)) +
      dp3Nat (vecToNat (uv3 1).1) (vecToNat (uv3 1).2)
      (vecToNat (uv3 2).1) (vecToNat (uv3 2).2) (vecToNat (c3 + u3 + v3)) := by
    have h28 : (2 : ℤ) ^ 8 = 256 := by norm_num
    have h23 : (2 : ℤ) ^ 3 = 8 := by norm_num
    rw [h28, h23] at hdp
    have hZ : (256 : ℤ) ≤ ((dp3Nat (vecToNat (uv3 1).1) (vecToNat (uv3 1).2)
        (vecToNat (uv3 2).1) (vecToNat (uv3 2).2) (vecToNat c3) +
        dp3Nat (vecToNat (uv3 1).1) (vecToNat (uv3 1).2)
        (vecToNat (uv3 2).1) (vecToNat (uv3 2).2) (vecToNat (c3 + u3)) +
        dp3Nat (vecToNat (uv3 1).1) (vecToNat (uv3 1).2)
        (vecToNat (uv3 2).1) (vecToNat (uv3 2).2) (vecToNat (c3 + v3)) +
        dp3Nat (vecToNat (uv3 1).1) (vecToNat (uv3 1).2)
        (vecToNat (uv3 2).1) (vecToNat (uv3 2).2) (vecToNat (c3 + u3 + v3)) : ℕ) : ℤ) := by linarith
    exact_mod_cast hZ
  let u1F : Fin 2 := ⟨vecToNat (uv3 1).1, vecToNat_lt _⟩
  let v1F : Fin 2 := ⟨vecToNat (uv3 1).2, vecToNat_lt _⟩
  let u2F : Fin 4 := ⟨vecToNat (uv3 2).1, vecToNat_lt _⟩
  let v2F : Fin 4 := ⟨vecToNat (uv3 2).2, vecToNat_lt _⟩
  rcases canonPair_1_mem u1F v1F with ⟨p1, hp1⟩
  rcases canonPair_2_mem u2F v2F with ⟨p2, hp2⟩
  let cF : Fin 8 := ⟨vecToNat c3, vecToNat_lt c3⟩
  let uF : Fin 8 := ⟨vecToNat u3, vecToNat_lt u3⟩
  let vF : Fin 8 := ⟨vecToNat v3, vecToNat_lt v3⟩
  have hdp3_canon : ∀ s : Fin 8,
      dp3Nat u1F.val v1F.val u2F.val v2F.val s.val =
      dp3Nat ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).1 ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).2
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).1
             ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).2 s.val := by
    intro s; rw [dp3Nat_canon u1F v1F u2F v2F s, hp1, hp2]
  have h256' : 256 ≤
      let d := dp3Nat ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).1 ((![(0,0), (1,0)] : Fin 2 → ℕ × ℕ) p1).2
                      ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).1
                      ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).2
      d cF.val + d (cF.val ^^^ uF.val) + d (cF.val ^^^ vF.val) + d (cF.val ^^^ uF.val ^^^ vF.val) := by
    have h0 := hdp3_canon cF
    have h1 := hdp3_canon ⟨vecToNat (c3 + u3), vecToNat_lt _⟩
    have h2 := hdp3_canon ⟨vecToNat (c3 + v3), vecToNat_lt _⟩
    have h3' := hdp3_canon ⟨vecToNat (c3 + u3 + v3), vecToNat_lt _⟩
    simp only [vecToNat_add] at h1 h2 h3' h256
    dsimp only [cF, uF, vF, u1F, v1F, u2F, v2F] at h0 h1 h2 h3' ⊢
    omega
  rcases h3_m4_dp_classify p1 p2 cF uF vF h256' with ⟨hp10, hp20, hcF7, huF0, hvF0⟩
  subst hp10; subst hp20
  have huv1 : D.uvH ⟨1, by omega⟩ = (0, 0) := by
    have hcp : canonPair u1F.val v1F.val = (0, 0) := by simpa using hp1
    rcases (canonPair_eq_zero_iff16 ⟨u1F.val, by omega⟩ ⟨v1F.val, by omega⟩).mp hcp with ⟨ha, hb⟩
    exact Prod.ext ((vecToNat_eq_zero_iff _).mp ha) ((vecToNat_eq_zero_iff _).mp hb)
  have huv2 : D.uvH ⟨2, by omega⟩ = (0, 0) := by
    have hcp : canonPair u2F.val v2F.val = (0, 0) := by simpa using hp2
    rcases (canonPair_eq_zero_iff16 ⟨u2F.val, by omega⟩ ⟨v2F.val, by omega⟩).mp hcp with ⟨ha, hb⟩
    exact Prod.ext ((vecToNat_eq_zero_iff _).mp ha) ((vecToNat_eq_zero_iff _).mp hb)
  have hu30 : u3 = 0 := (vecToNat_eq_zero_iff u3).mp (congr_arg Fin.val huF0)
  have hv30 : v3 = 0 := (vecToNat_eq_zero_iff v3).mp (congr_arg Fin.val hvF0)
  have hc37 : c3 = natToVec 3 7 := by
    rw [← natToVec_vecToNat c3, show vecToNat c3 = 7 from congr_arg Fin.val hcF7]
  refine ⟨huv1, huv2, ?_, ?_⟩
  · intro r
    by_cases hr : r.val < 3
    · have hu := congr_fun hu30 ⟨r.val, hr⟩
      have hv := congr_fun hv30 ⟨r.val, hr⟩
      exact ⟨hu, hv⟩
    · exact ⟨D.uT_zero_ge i r (by omega), D.vT_zero_ge i r (by omega)⟩
  · intro r
    have := congr_fun hc37 r
    change D.cT i ⟨r.val, by omega⟩ = natToVec 3 7 r at this
    rw [this]; fin_cases r <;> decide

/-- **Pinning `D.before 1 ≥ 4` for Every `d ≥ 2` Bent Quadratic Map on `𝔽₂⁸`:**
If `D.before 1 = 3`, then `D.before 0 = 3`, both `q_0` and `q_1` have `c = (1,1,1)` and `uT = vT = 0`,
so `q_0 + q_1 = T_0 + T_1 + aff`, contradicting `quadRank ≥ 8` by `deg2_product_polar_rank_le_2`! -/
lemma bent8_before1_ge_4 {d g : ℕ} (hd : 2 ≤ d) {F : Fin d → BFun 8}
    (hF_quad : ∀ j, IsQuad (F j))
    (hF_rk8 : ∀ c : Fin d → ZMod 2, c ≠ 0 → quadRank (linComb c F) = 8)
    (D : HelperTerminalDecomp (g := g) F) :
    4 ≤ D.before ⟨1, by omega⟩ := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hb0_ge : 3 ≤ D.before i0 := bent8_before0_ge_3 (by omega) hF_quad hF_rk8 D
  have hb0_le_b1 : D.before i0 ≤ D.before i1 := D.before_mono i0 i1 (by simp [i0, i1, Fin.le_def])
  by_contra hlt
  have hlt' : ¬ 4 ≤ D.before i1 := hlt
  have hb1_eq : D.before i1 = 3 := by omega
  have hb0_eq : D.before i0 = 3 := by omega
  have h3 : 3 ≤ D.h := hb0_eq ▸ D.before_le i0
  rcases bent8_before_eq_3_pin hF_quad hF_rk8 D i0 hb0_eq with ⟨_, _, huv0, hc0⟩
  rcases bent8_before_eq_3_pin hF_quad hF_rk8 D i1 hb1_eq with ⟨_, _, huv1, hc1⟩
  have hceq : D.cT i0 = D.cT i1 := by
    ext r
    by_cases hr : r.val < 3
    · rw [hc0 ⟨r.val, hr⟩, hc1 ⟨r.val, hr⟩]
    · rw [D.cT_zero_ge i0 r (by omega), D.cT_zero_ge i1 r (by omega)]
  rcases D.q_decomp i0 with ⟨α0, β0, γ0, hα0, hβ0, hγ0, hq0⟩
  rcases D.q_decomp i1 with ⟨α1, β1, γ1, hα1, hβ1, hγ1, hq1⟩
  have hlt0_empty : {f : BFun 8 | ∃ j : Fin d, j < i0 ∧ f = D.q j} = ∅ := by ext f; simp [i0, Fin.lt_def]
  rw [hlt0_empty, Submodule.span_empty, sup_bot_eq] at hα0 hβ0 hγ0
  have hlt1_eq : {f : BFun 8 | ∃ j : Fin d, j < i1 ∧ f = D.q j} = {D.q i0} := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, i0, i1, Fin.lt_def]
    constructor
    · rintro ⟨j, hj, rfl⟩; congr 1; exact Fin.ext (show j.val = 0 by omega)
    · rintro rfl; exact ⟨⟨0, by omega⟩, show 0 < 1 by omega, rfl⟩
  rw [hlt1_eq] at hα1 hβ1 hγ1
  have hu0z : (∑ r : Fin D.h, D.uT i0 r • D.H r) = 0 := Finset.sum_eq_zero fun r _ => by rw [(huv0 r).1, zero_smul]
  have hv0z : (∑ r : Fin D.h, D.vT i0 r • D.H r) = 0 := Finset.sum_eq_zero fun r _ => by rw [(huv0 r).2, zero_smul]
  have hu1z : (∑ r : Fin D.h, D.uT i1 r • D.H r) = 0 := Finset.sum_eq_zero fun r _ => by rw [(huv1 r).1, zero_smul]
  have hv1z : (∑ r : Fin D.h, D.vT i1 r • D.H r) = 0 := Finset.sum_eq_zero fun r _ => by rw [(huv1 r).2, zero_smul]
  rw [hu0z, hv0z, zero_add, zero_add] at hq0
  rw [hu1z, hv1z, zero_add, zero_add, ← hceq] at hq1
  have hdiff : D.q i0 + D.q i1 = α0 * β0 + α1 * β1 + (γ0 + γ1) := by
    rw [hq0, hq1]
    ext x; simp only [Pi.add_apply, Pi.mul_apply]
    have h2 : (2 : ZMod 2) = 0 := rfl
    set S0 := (∑ r : Fin D.h, D.cT i0 r • D.H r) x
    calc S0 + α0 x * β0 x + γ0 x + (S0 + α1 x * β1 x + γ1 x)
        = α0 x * β0 x + α1 x * β1 x + (γ0 x + γ1 x) + 2 * S0 := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  have hq0_quad : IsQuad (D.q i0) := (bent8_mem_S_props hF_quad hF_rk8 (D.q_mem_S i0)).1
  have hq1_quad : IsQuad (D.q i1) := (bent8_mem_S_props hF_quad hF_rk8 (D.q_mem_S i1)).1
  have hmem_span : ∀ f ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {D.q i0},
      ∃ (e : ZMod 2) (L : BFun 8), IsAffine L ∧ f = e • D.q i0 + L := by
    intro f hf
    rcases Submodule.mem_sup.mp hf with ⟨L, hL, z, hz, rfl⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨e, rfl⟩
    exact ⟨e, L, hL, by abel⟩
  rcases hmem_span α1 hα1 with ⟨eα, Lα, hLα, rfl⟩
  rcases hmem_span β1 hβ1 with ⟨eβ, Lβ, hLβ, rfl⟩
  rcases hmem_span γ1 hγ1 with ⟨eγ, Lγ, hLγ, rfl⟩
  have hα1q : IsQuad (eα • D.q i0 + Lα) := isQuad_add (isQuad_smul eα hq0_quad) (isQuad_of_isAffine hLα)
  have hβ1q : IsQuad (eβ • D.q i0 + Lβ) := isQuad_add (isQuad_smul eβ hq0_quad) (isQuad_of_isAffine hLβ)
  have hT0q : IsQuad (α0 * β0) := isAffine_mul_isQuad hα0 hβ0
  have hT1_eq : (eα • D.q i0 + Lα) * (eβ • D.q i0 + Lβ) =
      (1 + eγ) • D.q i0 + D.q i1 + α0 * β0 + (γ0 + Lγ) := by
    ext x
    have hd' := congr_fun hdiff x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hd' ⊢
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc (eα * D.q i0 x + Lα x) * (eβ * D.q i0 x + Lβ x)
        = (eα * D.q i0 x + Lα x) * (eβ * D.q i0 x + Lβ x) +
          2 * (α0 x * β0 x + γ0 x + eγ * D.q i0 x + Lγ x) := by rw [h2, zero_mul, add_zero]
      _ = (α0 x * β0 x + (eα * D.q i0 x + Lα x) * (eβ * D.q i0 x + Lβ x) + (γ0 x + (eγ * D.q i0 x + Lγ x))) +
          α0 x * β0 x + (γ0 x + (eγ * D.q i0 x + Lγ x)) := by ring
      _ = (D.q i0 x + D.q i1 x) + α0 x * β0 x + (γ0 x + (eγ * D.q i0 x + Lγ x)) := by rw [← hd']
      _ = (1 + eγ) * D.q i0 x + D.q i1 x + α0 x * β0 x + (γ0 x + Lγ x) := by ring
  have hT1q : IsQuad ((eα • D.q i0 + Lα) * (eβ • D.q i0 + Lβ)) := by
    rw [hT1_eq]
    exact isQuad_add (isQuad_add (isQuad_add (isQuad_smul _ hq0_quad) hq1_quad) hT0q)
      (isQuad_of_isAffine (isAffine_add hγ0 hLγ))
  rcases deg2_product_polar_rank_le_2 hα1q hβ1q hT1q with ⟨a, b, hrk⟩
  have hT0_rk : quadRank (α0 * β0) ≤ 2 := by
    rcases hα0 with ⟨c1, u1, h1⟩; rcases hβ0 with ⟨c2, u2, h2⟩
    have heq : α0 * β0 = fun x => (c1 + dotProduct u1 x) * (c2 + dotProduct u2 x) := funext fun x => by simp [h1, h2]
    unfold quadRank; rw [heq, polarMat_aff_mul]; exact wedgeMat_rank_le_two u1 u2
  let e : ZMod 2 := 1 + eγ + a * eα + b * eβ
  let target : BFun 8 := e • D.q i0 + D.q i1
  have htarget_pm : polarMat target =
      polarMat (α0 * β0) +
      polarMat ((eα • D.q i0 + Lα) * (eβ • D.q i0 + Lβ) + a • (eα • D.q i0 + Lα) + b • (eβ • D.q i0 + Lβ)) := by
    have hL_aff : IsAffine (γ0 + Lγ + a • Lα + b • Lβ) :=
      isAffine_add (isAffine_add (isAffine_add hγ0 hLγ) (isAffine_smul a hLα)) (isAffine_smul b hLβ)
    have hsum : target + (α0 * β0 + ((eα • D.q i0 + Lα) * (eβ • D.q i0 + Lβ) +
        a • (eα • D.q i0 + Lα) + b • (eβ • D.q i0 + Lβ))) = γ0 + Lγ + a • Lα + b • Lβ := by
      rw [hT1_eq]
      ext x; simp only [target, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc (1 + eγ + a * eα + b * eβ) * D.q i0 x + D.q i1 x +
            (α0 x * β0 x + ((1 + eγ) * D.q i0 x + D.q i1 x + α0 x * β0 x + (γ0 x + Lγ x) +
              a * (eα * D.q i0 x + Lα x) + b * (eβ * D.q i0 x + Lβ x)))
          = γ0 x + Lγ x + a * Lα x + b * Lβ x +
            2 * ((1 + eγ + a * eα + b * eβ) * D.q i0 x + D.q i1 x + α0 x * β0 x) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    have hpm0 : polarMat (target + (α0 * β0 + ((eα • D.q i0 + Lα) * (eβ • D.q i0 + Lβ) +
        a • (eα • D.q i0 + Lα) + b • (eβ • D.q i0 + Lβ)))) = 0 := by
      rw [hsum]; exact ((isAffine_iff_isQuad_polarMat_zero _).mp hL_aff).2
    rw [polarMat_add target, polarMat_add (α0 * β0)] at hpm0
    ext p q
    have hpq := congr_fun (congr_fun hpm0 p) q
    simp only [Matrix.add_apply, Matrix.zero_apply] at hpq ⊢
    calc polarMat target p q
        = (polarMat target p q + (polarMat (α0 * β0) p q +
            polarMat ((eα • D.q i0 + Lα) * (eβ • D.q i0 + Lβ) +
              a • (eα • D.q i0 + Lα) + b • (eβ • D.q i0 + Lβ)) p q)) +
          (polarMat (α0 * β0) p q +
            polarMat ((eα • D.q i0 + Lα) * (eβ • D.q i0 + Lβ) +
              a • (eα • D.q i0 + Lα) + b • (eβ • D.q i0 + Lβ)) p q) := by
          rw [add_assoc, zmod2_add_self, add_zero]
      _ = _ := by rw [hpq, zero_add]
  have htarget_rk : quadRank target ≤ 4 := by
    unfold quadRank; rw [htarget_pm]
    have := matrix_rank_add_le (polarMat (α0 * β0))
      (polarMat ((eα • D.q i0 + Lα) * (eβ • D.q i0 + Lβ) + a • (eα • D.q i0 + Lα) + b • (eβ • D.q i0 + Lβ)))
    unfold quadRank at hT0_rk hrk; omega
  have htarget_S : target ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F) :=
    Submodule.add_mem _ (Submodule.smul_mem _ e (D.q_mem_S i0)) (D.q_mem_S i1)
  have htarget_notV : target ∉ affineSubmodule 8 := by
    intro hV; apply D.q_not_prev i1
    rw [hlt1_eq]
    have heq : D.q i1 = target + e • D.q i0 := by
      ext x; simp only [target, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc D.q i1 x = D.q i1 x + 2 * (e * D.q i0 x) := by rw [h2, zero_mul, add_zero]
        _ = e * D.q i0 x + D.q i1 x + e * D.q i0 x := by ring
    rw [heq]
    exact Submodule.add_mem_sup hV (Submodule.smul_mem _ e (Submodule.subset_span rfl))
  have h8 := ((bent8_mem_S_props hF_quad hF_rk8 htarget_S).2 htarget_notV).1
  omega

/-- **Universal Lower Bound `MC(F) ≥ d + 4` for Every `d ≥ 2` Bent Quadratic Map on `𝔽₂⁸`!** -/
theorem bent8_mc_ge_d_add_4 {d : ℕ} (hd : 2 ≤ d) {F : Fin d → BFun 8}
    (hF_quad : ∀ j, IsQuad (F j))
    (hF_rk8 : ∀ c : Fin d → ZMod 2, c ≠ 0 → quadRank (linComb c F) = 8)
    (C : MCCircuit 8 d) (hC : C.computes F) :
    d + 4 ≤ C.mcSize := by
  have hF_indep : ∀ c : Fin d → ZMod 2, c ≠ 0 → linComb c F ∉ affineSubmodule 8 := by
    intro c hc haff
    have h0 := ((isAffine_iff_isQuad_polarMat_zero _).mp haff).2
    have hr0 : quadRank (linComb c F) = 0 := by unfold quadRank; rw [h0, (matrix_rank_eq_zero_iff 0).mpr rfl]
    have hr8 := hF_rk8 c hc; omega
  rcases exists_helper_terminal_decomp hF_indep C hC with ⟨D⟩
  have h4 := bent8_before1_ge_4 hd hF_quad hF_rk8 D
  have hle := D.before_le ⟨1, by omega⟩
  have hhg := D.hg
  omega

/-- Helper: given a `HelperTerminalDecomp` with `D.h = 4`, `3 ≤ D.before 0`, and `∀ i ≥ 1, D.before i = 4`,
convert any wedge span containing all `polarMat (D.q i)` into `HasDepth1QMC F k`. -/
lemma hasDepth1QMC_of_q_polarMat_span {d g k : ℕ} {F : Fin d → BFun 8}
    (hF_quad : ∀ j, IsQuad (F j))
    (D : HelperTerminalDecomp (g := g) F)
    (u v : Fin k → Vec 8)
    (hq_span : ∀ i : Fin d,
      polarMat (D.q i) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin k => wedgeMat (u t) (v t))) :
    HasDepth1QMC F k := by
  rw [hasDepth1QMC_iff_polarMat_span hF_quad]
  refine ⟨u, v, fun j => ?_⟩
  rcases Submodule.mem_sup.mp (D.span_F_le j) with ⟨aff, haff, gpart, hgpart, hEq⟩
  rw [← hEq, polarMat_add, ((isAffine_iff_isQuad_polarMat_zero aff).mp haff).2, zero_add]
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => by rw [polarMat_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ _ h1 => by rw [polarMat_smul]; exact Submodule.smul_mem _ c h1)
    hgpart
  rintro _ ⟨i, rfl⟩
  exact hq_span i

/-- Helper: polar matrix of a finite sum of `c r • f r`. -/
lemma polarMat_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BFun n) :
    polarMat (∑ r ∈ s, f r) = ∑ r ∈ s, polarMat (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polarMat_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, polarMat_add, ih, Finset.sum_insert ha]

/-- Helper: if `f ∈ affineSubmodule 8 ⊔ span{q j | j < cur}`, then `IsQuad f` and `polarMat f ∈ W`
whenever `W` contains `polarMat (q j)` for all `j < cur`. -/
lemma isQuad_and_polarMat_mem_of_mem_prev {d : ℕ} {q : Fin d → BFun 8}
    (hq_quad : ∀ i : Fin d, IsQuad (q i))
    (W : Submodule (ZMod 2) (Matrix (Fin 8) (Fin 8) (ZMod 2)))
    (cur : Fin d) (hW_prev : ∀ j : Fin d, j < cur → polarMat (q j) ∈ W)
    {f : BFun 8} (hf : f ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {g | ∃ j : Fin d, j < cur ∧ g = q j}) :
    IsQuad f ∧ polarMat f ∈ W := by
  rcases Submodule.mem_sup.mp hf with ⟨aff, haff, g, hg, rfl⟩
  have haff_q : IsQuad aff := isQuad_of_isAffine haff
  have haff_m : polarMat aff = 0 := ((isAffine_iff_isQuad_polarMat_zero aff).mp haff).2
  have hg_both : IsQuad g ∧ polarMat g ∈ W := by
    refine Submodule.span_induction ?_ ⟨isQuad_zero, by rw [polarMat_zero]; exact W.zero_mem⟩
      (fun _ _ _ _ ⟨hq1, hm1⟩ ⟨hq2, hm2⟩ => ⟨isQuad_add hq1 hq2, by rw [polarMat_add]; exact W.add_mem hm1 hm2⟩)
      (fun c _ _ ⟨hq1, hm1⟩ => ⟨isQuad_smul c hq1, by rw [polarMat_smul]; exact W.smul_mem c hm1⟩)
      hg
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨hq_quad j, hW_prev j hj⟩
  exact ⟨isQuad_add haff_q hg_both.1, by rw [polarMat_add, haff_m, zero_add]; exact hg_both.2⟩

/-- Helper: append one rank-`≤ 2` wedge `(u_new, v_new)` to `(u, v : Fin k → Vec 8)`. -/
lemma span_wedge_snoc_le {k : ℕ} (u v : Fin k → Vec 8) (un vn : Vec 8) :
    Submodule.span (ZMod 2) (Set.range fun t : Fin k => wedgeMat (u t) (v t)) ≤
    Submodule.span (ZMod 2) (Set.range fun t : Fin (k + 1) =>
      wedgeMat ((Fin.snoc u un : Fin (k + 1) → Vec 8) t) ((Fin.snoc v vn : Fin (k + 1) → Vec 8) t)) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨t.castSucc, by simp⟩

lemma wedge_snoc_last_mem {k : ℕ} (u v : Fin k → Vec 8) (un vn : Vec 8) :
    wedgeMat un vn ∈
      Submodule.span (ZMod 2) (Set.range fun t : Fin (k + 1) =>
        wedgeMat ((Fin.snoc u un : Fin (k + 1) → Vec 8) t) ((Fin.snoc v vn : Fin (k + 1) → Vec 8) t)) :=
  Submodule.subset_span ⟨Fin.last k, by simp⟩

/-- Helper: if `polarMat (A + B) = wedgeMat un vn` and `polarMat B ∈ W`, then `polarMat A ∈ W'`
where `W' = span(Fin.snoc u un, Fin.snoc v vn)` extends `W`. -/
lemma polarMat_mem_snoc_of_add_wedge {k : ℕ} (u v : Fin k → Vec 8) (un vn : Vec 8)
    {A B : BFun 8}
    (hB : polarMat B ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin k => wedgeMat (u t) (v t)))
    (hAB : polarMat (A + B) = wedgeMat un vn) :
    polarMat A ∈
      Submodule.span (ZMod 2) (Set.range fun t : Fin (k + 1) =>
        wedgeMat ((Fin.snoc u un : Fin (k + 1) → Vec 8) t) ((Fin.snoc v vn : Fin (k + 1) → Vec 8) t)) := by
  have heq : polarMat A = wedgeMat un vn + polarMat B := by
    rw [← hAB, polarMat_add]
    ext p q; simp only [Matrix.add_apply]
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc polarMat A p q = polarMat A p q + 2 * polarMat B p q := by rw [h2, zero_mul, add_zero]
      _ = polarMat A p q + polarMat B p q + polarMat B p q := by ring
  rw [heq]
  exact Submodule.add_mem _ (wedge_snoc_last_mem u v un vn) (span_wedge_snoc_le u v un vn hB)

/-- Helper: inductive wedge-flattening step when ALL 4 helpers are quadratic, starting from `m0` base wedges
spanning all 4 helpers and `q_0 .. q_{i_start - 1}`. -/
lemma flatten_terminals_all_quad {d : ℕ}
    (H : Fin 4 → BFun 8) (q : Fin d → BFun 8) (cT uT vT : Fin d → Vec 4)
    (hH_quad : ∀ r : Fin 4, IsQuad (H r))
    (hq_quad : ∀ i : Fin d, IsQuad (q i))
    (hq_decomp : ∀ i : Fin d,
      ∃ α β γ : BFun 8,
        α ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        β ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        γ ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        q i = (∑ r : Fin 4, cT i r • H r) +
              (∑ r : Fin 4, uT i r • H r + α) * (∑ r : Fin 4, vT i r • H r + β) + γ)
    (m0 : ℕ) (u0 v0 : Fin m0 → Vec 8)
    (hW0_H : ∀ r : Fin 4,
      polarMat (H r) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin m0 => wedgeMat (u0 t) (v0 t)))
    (i_start : ℕ) (hi_start : i_start ≤ d)
    (hW0_init : ∀ j : Fin d, j.val < i_start →
      polarMat (q j) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin m0 => wedgeMat (u0 t) (v0 t))) :
    ∃ (u v : Fin (m0 + (d - i_start)) → Vec 8), ∀ i : Fin d,
      polarMat (q i) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin (m0 + (d - i_start)) => wedgeMat (u t) (v t)) := by
  let W0 := Submodule.span (ZMod 2) (Set.range fun t : Fin m0 => wedgeMat (u0 t) (v0 t))
  suffices ∀ m : ℕ, m ≤ d - i_start →
      ∃ (u v : Fin (m0 + m) → Vec 8),
        W0 ≤ Submodule.span (ZMod 2) (Set.range fun t : Fin (m0 + m) => wedgeMat (u t) (v t)) ∧
        (∀ i : Fin d, i.val < i_start + m →
          polarMat (q i) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin (m0 + m) => wedgeMat (u t) (v t))) by
    rcases this (d - i_start) le_rfl with ⟨u, v, _, huv⟩
    exact ⟨u, v, fun i => huv i (by omega)⟩
  intro m; induction m with
  | zero => exact fun _ => ⟨u0, v0, le_rfl, fun i hi => hW0_init i (by omega)⟩
  | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨u, v, hW0_le, huv⟩
      let cur : Fin d := ⟨i_start + m, by omega⟩
      let W := Submodule.span (ZMod 2) (Set.range fun t : Fin (m0 + m) => wedgeMat (u t) (v t))
      have hW_prev : ∀ j : Fin d, j < cur → polarMat (q j) ∈ W := fun j hj => huv j hj
      rcases hq_decomp cur with ⟨α, β, γ, hα, hβ, hγ, hqcur⟩
      have hαp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W cur hW_prev hα
      have hβp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W cur hW_prev hβ
      have hγp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W cur hW_prev hγ
      have hsum_props : ∀ w : Vec 4, IsQuad (∑ r : Fin 4, w r • H r) ∧ polarMat (∑ r : Fin 4, w r • H r) ∈ W := by
        intro w
        refine ⟨isQuad_sum Finset.univ _ fun r _ => isQuad_smul (w r) (hH_quad r), ?_⟩
        rw [polarMat_sum]
        exact Submodule.sum_mem _ fun r _ => by rw [polarMat_smul]; exact W.smul_mem (w r) (hW0_le (hW0_H r))
      let Sc := ∑ r : Fin 4, cT cur r • H r
      let P := (∑ r : Fin 4, uT cur r • H r) + α
      let Q := (∑ r : Fin 4, vT cur r • H r) + β
      have hSc := hsum_props (cT cur)
      have hP : IsQuad P ∧ polarMat P ∈ W := ⟨isQuad_add (hsum_props (uT cur)).1 hαp.1,
        by rw [polarMat_add]; exact W.add_mem (hsum_props (uT cur)).2 hαp.2⟩
      have hQ : IsQuad Q ∧ polarMat Q ∈ W := ⟨isQuad_add (hsum_props (vT cur)).1 hβp.1,
        by rw [polarMat_add]; exact W.add_mem (hsum_props (vT cur)).2 hβp.2⟩
      have hPQ_eq : P * Q = q cur + (Sc + γ) := by
        rw [hqcur]; ext x; simp only [Pi.add_apply, Pi.mul_apply, Sc, P, Q]
        have h2 : (2 : ZMod 2) = 0 := rfl
        calc P x * Q x = P x * Q x + 2 * (Sc x + γ x) := by rw [h2, zero_mul, add_zero]
          _ = Sc x + P x * Q x + γ x + (Sc x + γ x) := by ring
      have hPQ_quad : IsQuad (P * Q) := by rw [hPQ_eq]; exact isQuad_add (hq_quad cur) (isQuad_add hSc.1 hγp.1)
      rcases deg2_product_polar_rank_le_2 hP.1 hQ.1 hPQ_quad with ⟨a, b, hrk⟩
      rcases polarMat_eq_wedgeMat_of_quadRank_le_two
        (isQuad_add (isQuad_add hPQ_quad (isQuad_smul a hP.1)) (isQuad_smul b hQ.1)) hrk with ⟨un, vn, hwm⟩
      let B : BFun 8 := Sc + γ + a • P + b • Q
      have hB_mem : polarMat B ∈ W := by
        simp only [B, polarMat_add, polarMat_smul]
        exact W.add_mem (W.add_mem (W.add_mem hSc.2 hγp.2) (W.smul_mem a hP.2)) (W.smul_mem b hQ.2)
      have hqB : q cur + B = P * Q + a • P + b • Q := by
        rw [hPQ_eq]; ext x; simp only [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      refine ⟨Fin.snoc u un, Fin.snoc v vn, hW0_le.trans (span_wedge_snoc_le u v un vn), fun i hi => ?_⟩
      by_cases hlt : i.val < i_start + m
      · exact span_wedge_snoc_le u v un vn (huv i hlt)
      · have hieq : i = cur := Fin.ext (show i.val = i_start + m by omega)
        subst hieq
        exact polarMat_mem_snoc_of_add_wedge u v un vn hB_mem (by rw [hqB, hwm])

/-- Helper: inductive wedge-flattening step for a single non-quadratic helper `H k = P_H * Q_H`
with strict-bias shift `qstar` (`2^8 < 2 * |biasSum (H k + qstar)|`), given `m0` base wedges
spanning `polarMat (H r)` (`r ≠ k`), `polarMat qstar`, and `polarMat (q j)` (`j < i_start`). -/
lemma flatten_terminals_single_nonquad_helper {d : ℕ}
    (H : Fin 4 → BFun 8) (q : Fin d → BFun 8) (cT uT vT : Fin d → Vec 4)
    (k : Fin 4)
    (hH_other_quad : ∀ r : Fin 4, r ≠ k → IsQuad (H r))
    (hq_quad : ∀ i : Fin d, IsQuad (q i))
    (hq_decomp : ∀ i : Fin d,
      ∃ α β γ : BFun 8,
        α ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        β ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        γ ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        q i = (∑ r : Fin 4, cT i r • H r) +
              (∑ r : Fin 4, uT i r • H r + α) * (∑ r : Fin 4, vT i r • H r + β) + γ)
    (P_H Q_H qstar : BFun 8) (hPH : IsQuad P_H) (hQH : IsQuad Q_H) (hqs : IsQuad qstar)
    (hHk_eq : H k = P_H * Q_H)
    (hbias : (2 : ℤ) ^ 8 < 2 * |biasSum (H k + qstar)|)
    (m0 : ℕ) (u0 v0 : Fin m0 → Vec 8)
    (hW0_H : ∀ r : Fin 4, r ≠ k →
      polarMat (H r) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin m0 => wedgeMat (u0 t) (v0 t)))
    (hW0_qs : polarMat qstar ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin m0 => wedgeMat (u0 t) (v0 t)))
    (hPQ_mem : ∀ i : Fin d, (uT i k ≠ 0 ∨ vT i k ≠ 0) →
      polarMat P_H ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin m0 => wedgeMat (u0 t) (v0 t)) ⊔
        Submodule.span (ZMod 2) {M | ∃ j : Fin d, j < i ∧ M = polarMat (q j)} ∧
      polarMat Q_H ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin m0 => wedgeMat (u0 t) (v0 t)) ⊔
        Submodule.span (ZMod 2) {M | ∃ j : Fin d, j < i ∧ M = polarMat (q j)})
    (i_start : ℕ) (hi_start : i_start ≤ d)
    (hW0_init : ∀ j : Fin d, j.val < i_start →
      polarMat (q j) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin m0 => wedgeMat (u0 t) (v0 t))) :
    ∃ (u v : Fin (m0 + (d - i_start)) → Vec 8), ∀ i : Fin d,
      polarMat (q i) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin (m0 + (d - i_start)) => wedgeMat (u t) (v t)) := by
  let W0 := Submodule.span (ZMod 2) (Set.range fun t : Fin m0 => wedgeMat (u0 t) (v0 t))
  suffices ∀ m : ℕ, m ≤ d - i_start →
      ∃ (u v : Fin (m0 + m) → Vec 8),
        W0 ≤ Submodule.span (ZMod 2) (Set.range fun t : Fin (m0 + m) => wedgeMat (u t) (v t)) ∧
        (∀ i : Fin d, i.val < i_start + m →
          polarMat (q i) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin (m0 + m) => wedgeMat (u t) (v t))) by
    rcases this (d - i_start) le_rfl with ⟨u, v, _, huv⟩
    exact ⟨u, v, fun i => huv i (by omega)⟩
  intro m; induction m with
  | zero => exact fun _ => ⟨u0, v0, le_rfl, fun i hi => hW0_init i (by omega)⟩
  | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨u, v, hW0_le, huv⟩
      let cur : Fin d := ⟨i_start + m, by omega⟩
      let W := Submodule.span (ZMod 2) (Set.range fun t : Fin (m0 + m) => wedgeMat (u t) (v t))
      have hW_prev : ∀ j : Fin d, j < cur → polarMat (q j) ∈ W := fun j hj => huv j hj
      rcases hq_decomp cur with ⟨α, β, γ, hα, hβ, hγ, hqcur⟩
      have hαp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W cur hW_prev hα
      have hβp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W cur hW_prev hβ
      have hγp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W cur hW_prev hγ
      have hsum_erase : ∀ w : Vec 4,
          (∑ r : Fin 4, w r • H r) = w k • H k + ∑ r ∈ Finset.univ.erase k, w r • H r :=
        fun w => (Finset.add_sum_erase Finset.univ (fun r => w r • H r) (Finset.mem_univ k)).symm
      have herase_props : ∀ w : Vec 4,
          IsQuad (∑ r ∈ Finset.univ.erase k, w r • H r) ∧
          polarMat (∑ r ∈ Finset.univ.erase k, w r • H r) ∈ W := by
        intro w
        refine ⟨isQuad_sum _ _ fun r hr => isQuad_smul (w r) (hH_other_quad r (Finset.ne_of_mem_erase hr)), ?_⟩
        rw [polarMat_sum]
        exact Submodule.sum_mem _ fun r hr => by
          rw [polarMat_smul]
          exact W.smul_mem (w r) (hW0_le (hW0_H r (Finset.ne_of_mem_erase hr)))
      let Sc := ∑ r ∈ Finset.univ.erase k, cT cur r • H r
      let P₂ := (∑ r ∈ Finset.univ.erase k, uT cur r • H r) + α
      let Q₂ := (∑ r ∈ Finset.univ.erase k, vT cur r • H r) + β
      have hSc := herase_props (cT cur)
      have hP₂ : IsQuad P₂ ∧ polarMat P₂ ∈ W := ⟨isQuad_add (herase_props (uT cur)).1 hαp.1,
        by rw [polarMat_add]; exact W.add_mem (herase_props (uT cur)).2 hαp.2⟩
      have hQ₂ : IsQuad Q₂ ∧ polarMat Q₂ ∈ W := ⟨isQuad_add (herase_props (vT cur)).1 hβp.1,
        by rw [polarMat_add]; exact W.add_mem (herase_props (vT cur)).2 hβp.2⟩
      let T : BFun 8 := (uT cur k • H k + P₂) * (vT cur k • H k + Q₂) + cT cur k • H k
      have hT_eq : T = q cur + (Sc + γ) := by
        rw [hqcur, hsum_erase (cT cur), hsum_erase (uT cur), hsum_erase (vT cur)]
        ext x; simp only [T, Sc, P₂, Q₂, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        have h2 : (2 : ZMod 2) = 0 := rfl
        set s1 := (∑ r ∈ Finset.univ.erase k, cT cur r • H r) x
        set s2 := (∑ r ∈ Finset.univ.erase k, uT cur r • H r) x
        set s3 := (∑ r ∈ Finset.univ.erase k, vT cur r • H r) x
        calc (uT cur k * H k x + (s2 + α x)) * (vT cur k * H k x + (s3 + β x)) + cT cur k * H k x
            = (uT cur k * H k x + (s2 + α x)) * (vT cur k * H k x + (s3 + β x)) + cT cur k * H k x +
              2 * (s1 + γ x) := by rw [h2, zero_mul, add_zero]
          _ = cT cur k * H k x + s1 + (uT cur k * H k x + s2 + α x) * (vT cur k * H k x + s3 + β x) +
              γ x + (s1 + γ x) := by ring
      have hT_quad : IsQuad T := by rw [hT_eq]; exact isQuad_add (hq_quad cur) (isQuad_add hSc.1 hγp.1)
      -- Split into nested reuse (`uT cur k ≠ 0 ∨ vT cur k ≠ 0`) vs unnested (`uT cur k = vT cur k = 0`).
      have hex_wedge : ∃ (un vn : Vec 8) (B : BFun 8),
          polarMat B ∈ W ∧ polarMat (q cur + B) = wedgeMat un vn := by
        by_cases hnest : uT cur k ≠ 0 ∨ vT cur k ≠ 0
        · have hPQW : polarMat P_H ∈ W ∧ polarMat Q_H ∈ W := by
            have hle : W0 ⊔ Submodule.span (ZMod 2) {M | ∃ j : Fin d, j < cur ∧ M = polarMat (q j)} ≤ W := by
              refine sup_le hW0_le ?_
              rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; exact hW_prev j hj
            rcases hPQ_mem cur hnest with ⟨hp1, hq1⟩
            exact ⟨hle hp1, hle hq1⟩
          have hT_quad' : IsQuad ((uT cur k • (P_H * Q_H) + P₂) * (vT cur k • (P_H * Q_H) + Q₂) + cT cur k • (P_H * Q_H)) := by
            simpa only [T, hHk_eq] using hT_quad
          rcases nested_depth2_all_variants hPH hQH hP₂.1 hQ₂.1 (uT cur k) (vT cur k) (cT cur k) hnest hT_quad' with
            ⟨c₁, c₂, c₃, c₄, hrk⟩
          have hq' : IsQuad (T + c₁ • P_H + c₂ • Q_H + c₃ • P₂ + c₄ • Q₂) :=
            isQuad_add (isQuad_add (isQuad_add (isQuad_add hT_quad (isQuad_smul c₁ hPH)) (isQuad_smul c₂ hQH))
              (isQuad_smul c₃ hP₂.1)) (isQuad_smul c₄ hQ₂.1)
          have hrk' : quadRank (T + c₁ • P_H + c₂ • Q_H + c₃ • P₂ + c₄ • Q₂) ≤ 2 := by
            simpa only [T, hHk_eq] using hrk
          rcases polarMat_eq_wedgeMat_of_quadRank_le_two hq' hrk' with ⟨un, vn, hwm⟩
          refine ⟨un, vn, Sc + γ + c₁ • P_H + c₂ • Q_H + c₃ • P₂ + c₄ • Q₂, ?_, ?_⟩
          · simp only [polarMat_add, polarMat_smul]
            exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem hSc.2 hγp.2)
              (W.smul_mem c₁ hPQW.1)) (W.smul_mem c₂ hPQW.2)) (W.smul_mem c₃ hP₂.2)) (W.smul_mem c₄ hQ₂.2)
          · have heq : q cur + (Sc + γ + c₁ • P_H + c₂ • Q_H + c₃ • P₂ + c₄ • Q₂) =
                T + c₁ • P_H + c₂ • Q_H + c₃ • P₂ + c₄ • Q₂ := by
              rw [hT_eq]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [heq, hwm]
        · push Not at hnest
          rcases hnest with ⟨hu0, hv0⟩
          rcases zmod2_eq_zero_or_one (cT cur k) with hc0 | hc1
          · have hTeq : T = P₂ * Q₂ := by simp [T, hu0, hv0, hc0]
            have hPQq : IsQuad (P₂ * Q₂) := hTeq ▸ hT_quad
            rcases deg2_product_polar_rank_le_2 hP₂.1 hQ₂.1 hPQq with ⟨a, b, hrk⟩
            rcases polarMat_eq_wedgeMat_of_quadRank_le_two
              (isQuad_add (isQuad_add hPQq (isQuad_smul a hP₂.1)) (isQuad_smul b hQ₂.1)) hrk with ⟨un, vn, hwm⟩
            refine ⟨un, vn, Sc + γ + a • P₂ + b • Q₂, ?_, ?_⟩
            · simp only [polarMat_add, polarMat_smul]
              exact W.add_mem (W.add_mem (W.add_mem hSc.2 hγp.2) (W.smul_mem a hP₂.2)) (W.smul_mem b hQ₂.2)
            · have heq : q cur + (Sc + γ + a • P₂ + b • Q₂) = P₂ * Q₂ + a • P₂ + b • Q₂ := by
                rw [← hTeq, hT_eq]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [heq, hwm]
          · have hTeq : T = H k + P₂ * Q₂ := by
              simp only [T, hu0, hv0, hc1, zero_smul, zero_add, one_smul]; abel
            have hcol : IsQuad (H k + P₂ * Q₂) := hTeq ▸ hT_quad
            rcases strict_bias_colliding_rank_le_2 hqs hbias hP₂.1 hQ₂.1 hcol with ⟨a, b, hrk⟩
            rcases polarMat_eq_wedgeMat_of_quadRank_le_two
              (isQuad_add (isQuad_add (isQuad_add hcol hqs) (isQuad_smul a hP₂.1)) (isQuad_smul b hQ₂.1)) hrk with
              ⟨un, vn, hwm⟩
            refine ⟨un, vn, Sc + γ + qstar + a • P₂ + b • Q₂, ?_, ?_⟩
            · simp only [polarMat_add, polarMat_smul]
              exact W.add_mem (W.add_mem (W.add_mem (W.add_mem hSc.2 hγp.2) (hW0_le hW0_qs))
                (W.smul_mem a hP₂.2)) (W.smul_mem b hQ₂.2)
            · have heq : q cur + (Sc + γ + qstar + a • P₂ + b • Q₂) = (H k + P₂ * Q₂) + qstar + a • P₂ + b • Q₂ := by
                rw [← hTeq, hT_eq]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
              rw [heq, hwm]
      rcases hex_wedge with ⟨un, vn, B, hB_mem, hwm⟩
      refine ⟨Fin.snoc u un, Fin.snoc v vn, hW0_le.trans (span_wedge_snoc_le u v un vn), fun i hi => ?_⟩
      by_cases hlt : i.val < i_start + m
      · exact span_wedge_snoc_le u v un vn (huv i hlt)
      · have hieq : i = cur := Fin.ext (show i.val = i_start + m by omega)
        subst hieq
        exact polarMat_mem_snoc_of_add_wedge u v un vn hB_mem hwm

lemma pairSumArr_comm (arr : Fin 16 → ℕ) (c1 u1 v1 c2 u2 v2 : Fin 16) :
    pairSumArr arr c1 u1 v1 c2 u2 v2 = pairSumArr arr c2 u2 v2 c1 u1 v1 := by
  unfold pairSumArr
  dsimp only
  have hcomm : ∀ x y : ℕ, arrGet arr (x ^^^ y) = arrGet arr (y ^^^ x) := fun x y => by rw [Nat.xor_comm x y]
  rw [hcomm c1.val c2.val, hcomm c1.val (c2.val ^^^ u2.val),
      hcomm c1.val (c2.val ^^^ v2.val), hcomm c1.val (c2.val ^^^ u2.val ^^^ v2.val),
      hcomm (c1.val ^^^ u1.val) c2.val, hcomm (c1.val ^^^ u1.val) (c2.val ^^^ u2.val),
      hcomm (c1.val ^^^ u1.val) (c2.val ^^^ v2.val), hcomm (c1.val ^^^ u1.val) (c2.val ^^^ u2.val ^^^ v2.val),
      hcomm (c1.val ^^^ v1.val) c2.val, hcomm (c1.val ^^^ v1.val) (c2.val ^^^ u2.val),
      hcomm (c1.val ^^^ v1.val) (c2.val ^^^ v2.val), hcomm (c1.val ^^^ v1.val) (c2.val ^^^ u2.val ^^^ v2.val),
      hcomm (c1.val ^^^ u1.val ^^^ v1.val) c2.val, hcomm (c1.val ^^^ u1.val ^^^ v1.val) (c2.val ^^^ u2.val),
      hcomm (c1.val ^^^ u1.val ^^^ v1.val) (c2.val ^^^ v2.val),
      hcomm (c1.val ^^^ u1.val ^^^ v1.val) (c2.val ^^^ u2.val ^^^ v2.val)]
  ring

/-- Helper: build `3` rank-`≤ 2` wedges spanning `polarMat (H r)` for all `r ≠ k` (`r : Fin 4`),
when every `H r` (`r ≠ k`) has `IsQuad (H r) ∧ quadRank (H r) ≤ 2`. -/
lemma three_wedges_of_other_helpers (H : Fin 4 → BFun 8) (k : Fin 4)
    (hother : ∀ r : Fin 4, r ≠ k → IsQuad (H r) ∧ quadRank (H r) ≤ 2) :
    ∃ u3 v3 : Fin 3 → Vec 8, ∀ r : Fin 4, r ≠ k →
      polarMat (H r) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin 3 => wedgeMat (u3 t) (v3 t)) := by
  let idx : Fin 3 → Fin 4 := fun t => if t.val < k.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
  have hne : ∀ t : Fin 3, idx t ≠ k := by
    intro t; dsimp only [idx]; split_ifs <;> intro h <;> have hv := congr_arg Fin.val h <;> dsimp only at hv <;> omega
  have hsurj : ∀ r : Fin 4, r ≠ k → ∃ t : Fin 3, idx t = r := by
    intro r hr
    by_cases hlt : r.val < k.val
    · exact ⟨⟨r.val, by omega⟩, by dsimp only [idx]; simp only [hlt, ↓reduceIte]⟩
    · have hgt : k.val < r.val := by have : r.val ≠ k.val := fun h => hr (Fin.ext h); omega
      refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
      dsimp only [idx]
      have hnot : ¬ (r.val - 1) < k.val := by omega
      simp only [hnot, ↓reduceIte]
      exact Fin.ext (show r.val - 1 + 1 = r.val by omega)
  have hex : ∀ t : Fin 3, ∃ p : Vec 8 × Vec 8, polarMat (H (idx t)) = wedgeMat p.1 p.2 := by
    intro t
    rcases polarMat_eq_wedgeMat_of_quadRank_le_two (hother _ (hne t)).1 (hother _ (hne t)).2 with ⟨u, v, h⟩
    exact ⟨(u, v), h⟩
  choose p hp using hex
  refine ⟨fun t => (p t).1, fun t => (p t).2, fun r hr => ?_⟩
  rcases hsurj r hr with ⟨t, rfl⟩
  rw [hp t]; exact Submodule.subset_span ⟨t, rfl⟩

/-- Helper: given `P * R` with `IsQuad P`, `IsAffine R`, and `¬ IsQuad (P * R)`,
produces `qstar` with `IsQuad qstar`, `quadRank qstar ≤ 2`, and `2^8 < 2 * |biasSum (P * R + qstar)|`. -/
lemma strict_bias_of_quad_mul_affine_nonquad {P R : BFun 8}
    (hP : IsQuad P) (hR : IsAffine R) (hnq : ¬ IsQuad (P * R)) :
    ∃ qstar : BFun 8, IsQuad qstar ∧ quadRank qstar ≤ 2 ∧
      (2 : ℤ) ^ 8 < 2 * |biasSum (P * R + qstar)| := by
  rcases hR with ⟨c, u, hReq⟩
  have hu : u ≠ 0 := by
    intro hu0; apply hnq
    have hPR : P * R = c • P := by ext x; simp [Pi.mul_apply, hReq x, hu0, mul_comm]
    rw [hPR]; exact isQuad_smul c hP
  rcases exists_affine_strict_bias_on_halfspace c hu P with ⟨m, hm, hbias⟩
  let qstar : BFun 8 := R * m
  have hR_eq : R = fun x => c + dotProduct u x := funext hReq
  have hqs_q : IsQuad qstar := isAffine_mul_isQuad ⟨c, u, hReq⟩ hm
  have hqs_rk : quadRank qstar ≤ 2 := by
    rcases hm with ⟨cm, um, hmeq⟩
    have heq : qstar = fun x => (c + dotProduct u x) * (cm + dotProduct um x) :=
      funext fun x => by simp [qstar, hReq, hmeq]
    unfold quadRank; rw [heq, polarMat_aff_mul]; exact wedgeMat_rank_le_two u um
  have hsum : P * R + qstar = (fun x => c + dotProduct u x) * (P + m) := by
    ext x; simp only [qstar, Pi.add_apply, Pi.mul_apply, hReq x]; ring
  refine ⟨qstar, hqs_q, hqs_rk, ?_⟩
  rw [hsum]
  exact lt_of_lt_of_le hbias (by linarith [le_abs_self (biasSum ((fun x => c + dotProduct u x) * (P + m)))])

private lemma surviving_p1_ne : ∀ (p1 : Fin 2) (p2 : Fin 5) (p3 : Fin 15),
    isSurvivingTopo p1 p2 p3 = true → p1 ≠ 0 → p2 = 0 ∧ p3 = 0 := by decide

private lemma surviving_p2_ne : ∀ (p1 : Fin 2) (p2 : Fin 5) (p3 : Fin 15),
    isSurvivingTopo p1 p2 p3 = true → p2 ≠ 0 → p1 = 0 ∧ p3 = 0 := by decide

private lemma surviving_p3_ne : ∀ (p1 : Fin 2) (p2 : Fin 5) (p3 : Fin 15),
    isSurvivingTopo p1 p2 p3 = true → p3 ≠ 0 → p1 = 0 ∧ p2 = 0 := by decide

private lemma canonPair_1_snd_zero : ∀ u v : Fin 2, (canonPair u.val v.val).2 = 0 := by decide

private lemma surviving_dim2_p2 : ∀ (p2 : Fin 5),
    ((![(0,0), (1,0), (2,0), (3,0), (1,2)] : Fin 5 → ℕ × ℕ) p2).2 ≠ 0 → p2 = 4 := by decide

private lemma surviving_dim2_p3 (p1 : Fin 2) (p2 : Fin 5) (p3 : Fin 15)
    (h1 : isSurvivingTopo p1 p2 p3 = true) (h2 : (canonList3 p3).2 ≠ 0) :
    p1 = 0 ∧ p2 = 0 ∧ (p3 = ⟨8, by omega⟩ ∨ p3 = ⟨9, by omega⟩ ∨ p3 = ⟨11, by omega⟩) := by
  fin_cases p3 <;> simp [canonList3] at h2
  all_goals
    fin_cases p1 <;> fin_cases p2 <;> simp [isSurvivingTopo] at h1 ⊢

/-- Core `h = 4` rigidity theorem, taking a destructured `HelperTerminalDecomp` at `h = 4`. -/
lemma bent8_slack4_rigidity_h4 {d : ℕ} (hd : 3 ≤ d) {F : Fin d → BFun 8}
    (hF_quad : ∀ j, IsQuad (F j))
    (hF_rk8 : ∀ c : Fin d → ZMod 2, c ≠ 0 → quadRank (linComb c F) = 8)
    (H : Fin 4 → BFun 8) (q : Fin d → BFun 8) (before : Fin d → ℕ)
    (hb0_ge : 3 ≤ before ⟨0, by omega⟩) (hb0_le : before ⟨0, by omega⟩ ≤ 4)
    (hb_ge1 : ∀ i : Fin d, 1 ≤ i.val → before i = 4)
    (q_mem_S : ∀ i : Fin d, q i ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F))
    (q_not_prev : ∀ i : Fin d,
      q i ∉ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j})
    (span_F_le : ∀ j : Fin d, F j ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range q))
    (uvH : ∀ r : Fin 4, Vec r.val × Vec r.val)
    (H_decomp : ∀ r : Fin 4,
      ∃ α β : BFun 8,
        α ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ i : Fin d, before i ≤ r.val ∧ f = q i} ∧
        β ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ i : Fin d, before i ≤ r.val ∧ f = q i} ∧
        H r = (∑ s : Fin r.val, (uvH r).1 s • H ⟨s.val, lt_trans s.isLt r.isLt⟩ + α) *
              (∑ s : Fin r.val, (uvH r).2 s • H ⟨s.val, lt_trans s.isLt r.isLt⟩ + β))
    (cT uT vT : Fin d → Vec 4)
    (cT_zero_ge : ∀ (i : Fin d) (r : Fin 4), before i ≤ r.val → cT i r = 0)
    (uT_zero_ge : ∀ (i : Fin d) (r : Fin 4), before i ≤ r.val → uT i r = 0)
    (vT_zero_ge : ∀ (i : Fin d) (r : Fin 4), before i ≤ r.val → vT i r = 0)
    (q_decomp : ∀ i : Fin d,
      ∃ α β γ : BFun 8,
        α ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        β ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        γ ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        q i = (∑ r : Fin 4, cT i r • H r) +
              (∑ r : Fin 4, uT i r • H r + α) * (∑ r : Fin 4, vT i r • H r + β) + γ)
    (hpin3 : before ⟨0, by omega⟩ = 3 →
      uvH 1 = (0, 0) ∧ uvH 2 = (0, 0) ∧
      (∀ r : Fin 4, uT ⟨0, by omega⟩ r = 0 ∧ vT ⟨0, by omega⟩ r = 0) ∧
      (∀ r : Fin 3, cT ⟨0, by omega⟩ ⟨r.val, by omega⟩ = 1)) :
    HasDepth1QMC F (d + 4) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  have hb0_ge' : 3 ≤ before i0 := hb0_ge
  have hb0_le' : before i0 ≤ 4 := hb0_le
  have hq_quad : ∀ i : Fin d, IsQuad (q i) := fun i => (bent8_mem_S_props hF_quad hF_rk8 (q_mem_S i)).1
  have hfinish : ∀ (k : ℕ), k ≤ d + 4 →
      (∃ u v : Fin k → Vec 8, ∀ i : Fin d,
        polarMat (q i) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin k => wedgeMat (u t) (v t))) →
      HasDepth1QMC F (d + 4) := by
    intro k hk ⟨u, v, huv⟩
    refine hasDepth1QMC_mono hF_quad hk ?_
    rw [hasDepth1QMC_iff_polarMat_span hF_quad]
    refine ⟨u, v, fun j => ?_⟩
    rcases Submodule.mem_sup.mp (span_F_le j) with ⟨aff, haff, gpart, hgpart, hEq⟩
    rw [← hEq, polarMat_add, ((isAffine_iff_isQuad_polarMat_zero aff).mp haff).2, zero_add]
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => by rw [polarMat_add]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 => by rw [polarMat_smul]; exact Submodule.smul_mem _ c h1)
      hgpart
    rintro _ ⟨i, rfl⟩; exact huv i
  -- Step 1: Canonical topology (p1, p2, p3) and dp4Arr bridge.
  let u1F : Fin 2 := ⟨vecToNat (uvH 1).1, vecToNat_lt _⟩
  let v1F : Fin 2 := ⟨vecToNat (uvH 1).2, vecToNat_lt _⟩
  let u2F : Fin 4 := ⟨vecToNat (uvH 2).1, vecToNat_lt _⟩
  let v2F : Fin 4 := ⟨vecToNat (uvH 2).2, vecToNat_lt _⟩
  let u3F : Fin 8 := ⟨vecToNat (uvH 3).1, vecToNat_lt _⟩
  let v3F : Fin 8 := ⟨vecToNat (uvH 3).2, vecToNat_lt _⟩
  rcases canonPair_1_mem u1F v1F with ⟨p1, hp1⟩
  rcases canonPair_2_mem u2F v2F with ⟨p2, hp2⟩
  rcases canonPair_3_mem u3F v3F with ⟨p3, hp3⟩
  let arr := dp4Arr p1 p2 p3
  have hdp4_eq : ∀ s : Vec 4, dpEval uvH 4 le_rfl s = arr ⟨vecToNat s, vecToNat_lt s⟩ := by
    intro s
    rw [dpEval4_eq_dp4Nat uvH s]
    have hc := dp4Nat_canon u1F v1F u2F v2F u3F v3F ⟨vecToNat s, vecToNat_lt s⟩
    have ha := dp4Arr_eq_dp4Nat p1 p2 p3 ⟨vecToNat s, vecToNat_lt s⟩
    dsimp only [u1F, v1F, u2F, v2F, u3F, v3F, arr] at hc ha hp1 hp2 hp3 ⊢
    rw [hp1, hp2, hp3] at hc
    rw [hc, ← ha]
  have hpair_eq : ∀ i j : Fin d,
      pairDpSum uvH (cT i) (uT i) (vT i) (cT j) (uT j) (vT j) =
      pairSumArr arr ⟨vecToNat (cT i), vecToNat_lt _⟩ ⟨vecToNat (uT i), vecToNat_lt _⟩
                     ⟨vecToNat (vT i), vecToNat_lt _⟩ ⟨vecToNat (cT j), vecToNat_lt _⟩
                     ⟨vecToNat (uT j), vecToNat_lt _⟩ ⟨vecToNat (vT j), vecToNat_lt _⟩ := by
    intro i j
    unfold pairDpSum pairSumArr
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hdp4_eq]
    have hget : ∀ a b : Vec 4,
        arr ⟨vecToNat (a + b), vecToNat_lt _⟩ = arrGet arr (vecToNat a ^^^ vecToNat b) := by
      intro a b
      have hx : vecToNat a ^^^ vecToNat b < 16 := Nat.xor_lt_two_pow (n := 4) (vecToNat_lt a) (vecToNat_lt b)
      simp only [arrGet, hx, ↓reduceDIte]
      congr 1; exact Fin.ext (vecToNat_add a b)
    rw [hget, hget, hget, hget, hget, hget, hget, hget,
        hget, hget, hget, hget, hget, hget, hget, hget]
    simp only [vecToNat_add]; ring
  -- Helper shifts lie in W_i for any i ≥ 1 (or any i when before 0 = 4).
  have hH_in_W : ∀ (i : Fin d), (1 ≤ i.val ∨ before i0 = 4) → ∀ r : Fin 4,
      ∃ α β : BFun 8,
        α ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        β ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
        H r = (∑ s : Fin r.val, (uvH r).1 s • H ⟨s.val, lt_trans s.isLt r.isLt⟩ + α) *
              (∑ s : Fin r.val, (uvH r).2 s • H ⟨s.val, lt_trans s.isLt r.isLt⟩ + β) := by
    intro i hi r
    rcases H_decomp r with ⟨α, β, hα, hβ, hHr⟩
    have hsub : {f : BFun 8 | ∃ j : Fin d, before j ≤ r.val ∧ f = q j} ≤
        {f : BFun 8 | ∃ j : Fin d, j < i ∧ f = q j} := by
      rintro _ ⟨j, hj, rfl⟩
      have hj0 : j.val = 0 := by
        by_contra hne
        have := hb_ge1 j (by omega)
        have := r.isLt; omega
      rcases hi with hi1 | hb4
      · exact ⟨j, show j.val < i.val by omega, rfl⟩
      · have hjeq : j = i0 := Fin.ext hj0
        rw [hjeq, hb4] at hj; have := r.isLt; omega
    exact ⟨α, β, (sup_le_sup_left (Submodule.span_mono hsub) (affineSubmodule 8)) hα,
      (sup_le_sup_left (Submodule.span_mono hsub) (affineSubmodule 8)) hβ, hHr⟩
  -- Prove t1 for ALL i : Fin d.
  have ht1 : ∀ i : Fin d,
      t1Ok arr ⟨vecToNat (cT i), vecToNat_lt _⟩ ⟨vecToNat (uT i), vecToNat_lt _⟩
               ⟨vecToNat (vT i), vecToNat_lt _⟩ = true := by
    intro i
    simp only [t1Ok, decide_eq_true_eq]
    have hdp_sum_eq :
        arr ⟨vecToNat (cT i), vecToNat_lt _⟩ +
        arr ⟨vecToNat (cT i) ^^^ vecToNat (uT i), Nat.xor_lt_two_pow (n := 4) (vecToNat_lt _) (vecToNat_lt _)⟩ +
        arr ⟨vecToNat (cT i) ^^^ vecToNat (vT i), Nat.xor_lt_two_pow (n := 4) (vecToNat_lt _) (vecToNat_lt _)⟩ +
        arr ⟨vecToNat (cT i) ^^^ vecToNat (uT i) ^^^ vecToNat (vT i),
          Nat.xor_lt_two_pow (n := 4) (Nat.xor_lt_two_pow (n := 4) (vecToNat_lt _) (vecToNat_lt _)) (vecToNat_lt _)⟩ =
        dpEval uvH 4 le_rfl (cT i) + dpEval uvH 4 le_rfl (cT i + uT i) +
        dpEval uvH 4 le_rfl (cT i + vT i) + dpEval uvH 4 le_rfl (cT i + uT i + vT i) := by
      simp only [hdp4_eq]
      congr 1; congr 1; congr 1
      · congr 1; exact Fin.ext (vecToNat_add _ _).symm
      · congr 1; exact Fin.ext (vecToNat_add _ _).symm
      · congr 1; exact Fin.ext (by simp [vecToNat_add])
    rw [hdp_sum_eq]
    by_cases hcase : 1 ≤ i.val ∨ before i0 = 4
    · let W := affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j}
      have hW_le : W ≤ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F) := by
        refine sup_le le_sup_left ?_; rw [Submodule.span_le]; rintro _ ⟨j, _, rfl⟩; exact q_mem_S j
      have hbias : ∀ w ∈ W, |biasSum (q i + w)| ≤ 16 := by
        intro w hw
        have hmem := Submodule.add_mem _ (q_mem_S i) (hW_le hw)
        have hnot : q i + w ∉ affineSubmodule 8 := by
          intro hV; apply q_not_prev i
          have heq : q i = (q i + w) + w := by ext x; simp [add_assoc, zmod2_add_self]
          rw [heq]; exact W.add_mem (Submodule.mem_sup_left hV) hw
        exact ((bent8_mem_S_props hF_quad hF_rk8 hmem).2 hnot).2
      rcases q_decomp i with ⟨α, β, γ, hα, hβ, hγ, hqi⟩
      have hbd := single_terminal_dp_bound (k := 4) le_rfl W H uvH (fun r _ => hH_in_W i hcase r)
        (by norm_num) hbias (cT i) (uT i) (vT i) α β γ hα hβ hγ hqi
      have h512 : (512 : ℤ) ≤ ((dpEval uvH 4 le_rfl (cT i) + dpEval uvH 4 le_rfl (cT i + uT i) +
          dpEval uvH 4 le_rfl (cT i + vT i) + dpEval uvH 4 le_rfl (cT i + uT i + vT i) : ℕ) : ℤ) := by
        have h24 : (2 : ℤ) ^ 4 = 16 := by norm_num
        have h28 : (2 : ℤ) ^ 8 = 256 := by norm_num
        rw [h24, h28] at hbd; linarith
      exact_mod_cast h512
    · have hi_eq : i = i0 := Fin.ext (show i.val = 0 by omega)
      have hb3 : before i0 = 3 := by omega
      subst hi_eq
      rcases hpin3 hb3 with ⟨huv1, huv2, huv0, hc0⟩
      have hu0 : uT i0 = 0 := funext fun r => (huv0 r).1
      have hv0 : vT i0 = 0 := funext fun r => (huv0 r).2
      have hc03 : cT i0 3 = 0 := cT_zero_ge i0 3 (by omega)
      rw [hu0, hv0, add_zero, add_zero]
      have hlast0 : dpEval uvH 4 le_rfl (cT i0) = 2 * dpEval uvH 3 (by omega) (fun r : Fin 3 => cT i0 r.castSucc) :=
        dpEval_last_zero uvH le_rfl (cT i0) hc03
      have hdp3_val : dpEval uvH 3 (by omega) (fun r : Fin 3 => cT i0 r.castSucc) = 64 := by
        let uv3 : ∀ j : Fin 3, Vec j.val × Vec j.val := fun j => uvH j.castSucc
        have heq : dpEval uvH 3 (by omega) (fun r : Fin 3 => cT i0 r.castSucc) =
            dpEval uv3 3 le_rfl (fun r : Fin 3 => cT i0 r.castSucc) := rfl
        rw [heq, dpEval3_eq_dp3Nat]
        have hu1 : vecToNat (uv3 1).1 = 0 := by
          change vecToNat (uvH 1).1 = 0; rw [huv1]; exact vecToNat_zero
        have hv1 : vecToNat (uv3 1).2 = 0 := by
          change vecToNat (uvH 1).2 = 0; rw [huv1]; exact vecToNat_zero
        have hu2 : vecToNat (uv3 2).1 = 0 := by
          change vecToNat (uvH 2).1 = 0; rw [huv2]; exact vecToNat_zero
        have hv2 : vecToNat (uv3 2).2 = 0 := by
          change vecToNat (uvH 2).2 = 0; rw [huv2]; exact vecToNat_zero
        have hcs : vecToNat (fun r : Fin 3 => cT i0 r.castSucc) = 7 := by
          unfold vecToNat
          rw [Fin.sum_univ_three]
          have h0 : cT i0 0 = 1 := hc0 0
          have h1 : cT i0 1 = 1 := hc0 1
          have h2 : cT i0 2 = 1 := hc0 2
          simp [h0, h1, h2]
        rw [hu1, hv1, hu2, hv2, hcs]; decide
      omega
  -- Prove t2 for ALL i ≠ j : Fin d.
  have ht2_lt : ∀ i j : Fin d, i < j →
      1024 ≤ pairSumArr arr ⟨vecToNat (cT i), vecToNat_lt _⟩ ⟨vecToNat (uT i), vecToNat_lt _⟩
                            ⟨vecToNat (vT i), vecToNat_lt _⟩ ⟨vecToNat (cT j), vecToNat_lt _⟩
                            ⟨vecToNat (uT j), vecToNat_lt _⟩ ⟨vecToNat (vT j), vecToNat_lt _⟩ := by
    intro i j hij
    rw [← hpair_eq i j]
    let W := affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ m : Fin d, m < j ∧ f = q m}
    have hW_le : W ≤ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F) := by
      refine sup_le le_sup_left ?_; rw [Submodule.span_le]; rintro _ ⟨m, _, rfl⟩; exact q_mem_S m
    have hqi_mem_W : q i ∈ W := Submodule.mem_sup_right (Submodule.subset_span ⟨i, hij, rfl⟩)
    have hbias : ∀ w ∈ W, |biasSum ((q i + q j) + w)| ≤ 16 := by
      intro w hw
      have hmem := Submodule.add_mem _ (Submodule.add_mem _ (q_mem_S i) (q_mem_S j)) (hW_le hw)
      have hnot : (q i + q j) + w ∉ affineSubmodule 8 := by
        intro hV; apply q_not_prev j
        have heq : q j = ((q i + q j) + w) + (q i + w) := by
          ext x; simp only [Pi.add_apply]
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc q j x = q j x + 2 * (q i x + w x) := by rw [h2, zero_mul, add_zero]
            _ = q i x + q j x + w x + (q i x + w x) := by ring
        rw [heq]; exact W.add_mem (Submodule.mem_sup_left hV) (W.add_mem hqi_mem_W hw)
      exact ((bent8_mem_S_props hF_quad hF_rk8 hmem).2 hnot).2
    have hsub_ij : {f : BFun 8 | ∃ m : Fin d, m < i ∧ f = q m} ≤ {f : BFun 8 | ∃ m : Fin d, m < j ∧ f = q m} := by
      rintro _ ⟨m, hm, rfl⟩; exact ⟨m, lt_trans hm hij, rfl⟩
    have hWi_le : affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ m : Fin d, m < i ∧ f = q m} ≤ W :=
      sup_le_sup_left (Submodule.span_mono hsub_ij) (affineSubmodule 8)
    rcases q_decomp i with ⟨α1, β1, γ1, hα1, hβ1, hγ1, hqi⟩
    rcases q_decomp j with ⟨α2, β2, γ2, hα2, hβ2, hγ2, hqj⟩
    have hj1 : 1 ≤ j.val := by have : i.val < j.val := hij; omega
    have hbd := pair_terminal_dp_bound W H uvH (hH_in_W j (Or.inl hj1)) (by norm_num) hbias
      (cT i) (uT i) (vT i) (cT j) (uT j) (vT j) α1 β1 γ1 α2 β2 γ2
      (hWi_le hα1) (hWi_le hβ1) (hWi_le hγ1) hα2 hβ2 hγ2 hqi hqj
    have h1024 : (1024 : ℤ) ≤ (pairDpSum uvH (cT i) (uT i) (vT i) (cT j) (uT j) (vT j) : ℤ) := by
      have h24 : (2 : ℤ) ^ 4 = 16 := by norm_num
      have h28 : (2 : ℤ) ^ 8 = 256 := by norm_num
      rw [h24, h28] at hbd; linarith
    exact_mod_cast h1024
  have ht2 : ∀ i j : Fin d, i ≠ j →
      1024 ≤ pairSumArr arr ⟨vecToNat (cT i), vecToNat_lt _⟩ ⟨vecToNat (uT i), vecToNat_lt _⟩
                            ⟨vecToNat (vT i), vecToNat_lt _⟩ ⟨vecToNat (cT j), vecToNat_lt _⟩
                            ⟨vecToNat (uT j), vecToNat_lt _⟩ ⟨vecToNat (vT j), vecToNat_lt _⟩ := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht2_lt i j hlt
    · rw [pairSumArr_comm]; exact ht2_lt j i hgt
  -- Step 2: Surviving topology!
  have hsurv : isSurvivingTopo p1 p2 p3 = true := by
    by_contra hns
    have hf : isSurvivingTopo p1 p2 p3 = false := Bool.eq_false_iff.mpr hns
    exact not_triangle_of_noTriangle (h4_m4_non_surviving_noTriangle p1 p2 p3 hf)
      ⟨vecToNat (cT i0), vecToNat_lt _⟩ ⟨vecToNat (uT i0), vecToNat_lt _⟩ ⟨vecToNat (vT i0), vecToNat_lt _⟩
      ⟨vecToNat (cT i1), vecToNat_lt _⟩ ⟨vecToNat (uT i1), vecToNat_lt _⟩ ⟨vecToNat (vT i1), vecToNat_lt _⟩
      ⟨vecToNat (cT i2), vecToNat_lt _⟩ ⟨vecToNat (uT i2), vecToNat_lt _⟩ ⟨vecToNat (vT i2), vecToNat_lt _⟩
      (ht1 i0) (ht1 i1) (ht1 i2)
      (ht2 i0 i1 (by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this))
      (ht2 i0 i2 (by intro h; have := congr_arg Fin.val h; simp [i0, i2] at this))
      (ht2 i1 i2 (by intro h; have := congr_arg Fin.val h; simp [i1, i2] at this))
  -- Step 3: Split Case A (all 4 helpers quadratic) vs Case B (some helper H k is non-quadratic).
  by_cases hall_quad : ∀ r : Fin 4, IsQuad (H r)
  · -- Case A: All 4 helpers are quadratic!
    rcases (show before i0 = 4 ∨ before i0 = 3 by omega) with hb4 | hb3
    · -- Subcase A1 (`before 0 = 4`): build 4 wedges spanning H 0..3, then flatten all d terminals!
      have hH_wedges : ∀ m : ℕ, m ≤ 4 →
          ∃ u v : Fin m → Vec 8, ∀ r : Fin 4, r.val < m →
            polarMat (H r) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin m => wedgeMat (u t) (v t)) := by
        intro m; induction m with
        | zero => exact fun _ => ⟨Fin.elim0, Fin.elim0, fun _ hr => by omega⟩
        | succ m ihm =>
            intro hm
            rcases ihm (Nat.le_of_succ_le hm) with ⟨u, v, huv⟩
            let rm : Fin 4 := ⟨m, hm⟩
            let W := Submodule.span (ZMod 2) (Set.range fun t : Fin m => wedgeMat (u t) (v t))
            rcases hH_in_W i0 (Or.inr hb4) rm with ⟨α, β, hα, hβ, hHrm⟩
            have hempty : {f : BFun 8 | ∃ j : Fin d, j < i0 ∧ f = q j} = ∅ := by ext f; simp [i0, Fin.lt_def]
            rw [hempty, Submodule.span_empty, sup_bot_eq] at hα hβ
            have hsum_m : ∀ w : Vec m,
                IsQuad (∑ s : Fin m, w s • H ⟨s.val, by omega⟩) ∧
                polarMat (∑ s : Fin m, w s • H ⟨s.val, by omega⟩) ∈ W := by
              intro w
              refine ⟨isQuad_sum Finset.univ _ fun s _ => isQuad_smul (w s) (hall_quad _), ?_⟩
              rw [polarMat_sum]
              exact Submodule.sum_mem _ fun s _ => by rw [polarMat_smul]; exact W.smul_mem (w s) (huv _ s.isLt)
            let P := (∑ s : Fin m, (uvH rm).1 s • H ⟨s.val, by omega⟩) + α
            let Q := (∑ s : Fin m, (uvH rm).2 s • H ⟨s.val, by omega⟩) + β
            have hPq : IsQuad P ∧ polarMat P ∈ W := ⟨isQuad_add (hsum_m _).1 (isQuad_of_isAffine hα),
              by rw [polarMat_add, ((isAffine_iff_isQuad_polarMat_zero α).mp hα).2, add_zero]; exact (hsum_m _).2⟩
            have hQq : IsQuad Q ∧ polarMat Q ∈ W := ⟨isQuad_add (hsum_m _).1 (isQuad_of_isAffine hβ),
              by rw [polarMat_add, ((isAffine_iff_isQuad_polarMat_zero β).mp hβ).2, add_zero]; exact (hsum_m _).2⟩
            have hPQq : IsQuad (P * Q) := hHrm ▸ hall_quad rm
            rcases deg2_product_polar_rank_le_2 hPq.1 hQq.1 hPQq with ⟨a, b, hrk⟩
            rcases polarMat_eq_wedgeMat_of_quadRank_le_two
              (isQuad_add (isQuad_add hPQq (isQuad_smul a hPq.1)) (isQuad_smul b hQq.1)) hrk with ⟨un, vn, hwm⟩
            refine ⟨Fin.snoc u un, Fin.snoc v vn, fun r hr => ?_⟩
            by_cases hlt : r.val < m
            · exact span_wedge_snoc_le u v un vn (huv r hlt)
            · have hreq : r = rm := Fin.ext (show r.val = m by omega)
              subst hreq
              exact polarMat_mem_snoc_of_add_wedge u v un vn (B := a • P + b • Q)
                (by rw [polarMat_add, polarMat_smul, polarMat_smul]; exact W.add_mem (W.smul_mem a hPq.2) (W.smul_mem b hQq.2))
                (by rw [hHrm]; convert hwm using 2; ext x; simp [P, Q, Pi.add_apply]; ring)
      rcases hH_wedges 4 le_rfl with ⟨u4, v4, hu4⟩
      rcases flatten_terminals_all_quad H q cT uT vT hall_quad hq_quad q_decomp 4 u4 v4 (fun r => hu4 r r.isLt)
        0 (by omega) (fun _ hj => by omega) with ⟨u, v, huv⟩
      exact hfinish (4 + (d - 0)) (by omega) ⟨u, v, huv⟩
    · -- Subcase A2 (`before 0 = 3`): H 0, H 1, H 2, T_0 are 4 wedges spanning H 0..2 and q 0;
      -- then H 3 adds 1 wedge (= 5 wedges spanning H 0..3 and q 0), then d-1 terminals add d-1 = d+4!
      rcases hpin3 hb3 with ⟨huv1, huv2, huv0, hc0⟩
      have hH_aff : ∀ r : Fin 3, quadRank (H ⟨r.val, by omega⟩) ≤ 2 := by
        intro r
        rcases H_decomp ⟨r.val, by omega⟩ with ⟨α, β, hα, hβ, hHr⟩
        have hempty : {f : BFun 8 | ∃ i : Fin d, before i ≤ r.val ∧ f = q i} = ∅ := by
          ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro j hj _
          by_cases hj0 : j.val = 0
          · have hjeq : j = i0 := Fin.ext hj0; rw [hjeq, hb3] at hj; omega
          · have := hb_ge1 j (by omega); omega
        rw [hempty, Submodule.span_empty, sup_bot_eq] at hα hβ
        have hzero_u : (uvH ⟨r.val, by omega⟩).1 = 0 := by
          fin_cases r
          · ext s; exact Fin.elim0 s
          · exact congr_arg Prod.fst huv1
          · exact congr_arg Prod.fst huv2
        have hzero_v : (uvH ⟨r.val, by omega⟩).2 = 0 := by
          fin_cases r
          · ext s; exact Fin.elim0 s
          · exact congr_arg Prod.snd huv1
          · exact congr_arg Prod.snd huv2
        rw [hzero_u, hzero_v] at hHr
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hHr
        rcases hα with ⟨c1, u1, h1⟩; rcases hβ with ⟨c2, u2, h2⟩
        have heq : H ⟨r.val, by omega⟩ = fun x => (c1 + dotProduct u1 x) * (c2 + dotProduct u2 x) :=
          funext fun x => by rw [hHr]; simp [Pi.mul_apply, h1, h2]
        unfold quadRank; rw [heq, polarMat_aff_mul]; exact wedgeMat_rank_le_two u1 u2
      rcases three_wedges_of_other_helpers H 3 (fun r hr => ⟨hall_quad r, by
        have hlt3 : r.val < 3 := by have : r.val ≠ 3 := fun h => hr (Fin.ext h); omega
        exact hH_aff ⟨r.val, hlt3⟩⟩) with ⟨u3, v3, hu3⟩
      rcases q_decomp i0 with ⟨α0, β0, γ0, hα0, hβ0, hγ0, hq0⟩
      have hlt0_empty : {f : BFun 8 | ∃ j : Fin d, j < i0 ∧ f = q j} = ∅ := by ext f; simp [i0, Fin.lt_def]
      rw [hlt0_empty, Submodule.span_empty, sup_bot_eq] at hα0 hβ0 hγ0
      have hq0_eq : q i0 = (∑ r : Fin 4, cT i0 r • H r) + α0 * β0 + γ0 := by
        have hu0z : (∑ r : Fin 4, uT i0 r • H r) = 0 := Finset.sum_eq_zero fun r _ => by rw [(huv0 r).1, zero_smul]
        have hv0z : (∑ r : Fin 4, vT i0 r • H r) = 0 := Finset.sum_eq_zero fun r _ => by rw [(huv0 r).2, zero_smul]
        rwa [hu0z, hv0z, zero_add, zero_add] at hq0
      have hT0_wm : ∃ ua va : Vec 8, polarMat (α0 * β0) = wedgeMat ua va := by
        rcases hα0 with ⟨c1, u1, h1⟩; rcases hβ0 with ⟨c2, u2, h2⟩
        exact ⟨u1, u2, by
          have : α0 * β0 = fun x => (c1 + dotProduct u1 x) * (c2 + dotProduct u2 x) := funext fun x => by simp [h1, h2]
          rw [this, polarMat_aff_mul]⟩
      rcases hT0_wm with ⟨ua, va, hua⟩
      let u4 : Fin 4 → Vec 8 := Fin.snoc u3 ua
      let v4 : Fin 4 → Vec 8 := Fin.snoc v3 va
      let W4 := Submodule.span (ZMod 2) (Set.range fun t : Fin 4 => wedgeMat (u4 t) (v4 t))
      have hW4_H012 : ∀ r : Fin 4, r ≠ 3 → polarMat (H r) ∈ W4 :=
        fun r hr => span_wedge_snoc_le u3 v3 ua va (hu3 r hr)
      have hW4_q0 : polarMat (q i0) ∈ W4 := by
        rw [hq0_eq, polarMat_add, polarMat_add, ((isAffine_iff_isQuad_polarMat_zero γ0).mp hγ0).2, add_zero, hua]
        refine W4.add_mem ?_ (wedge_snoc_last_mem u3 v3 ua va)
        rw [polarMat_sum]
        refine Submodule.sum_mem _ fun r _ => ?_
        by_cases hr3 : r = 3
        · rw [hr3, cT_zero_ge i0 3 (by omega), zero_smul, polarMat_zero]; exact W4.zero_mem
        · rw [polarMat_smul]; exact W4.smul_mem _ (hW4_H012 r hr3)
      -- Now H 3 is quadratic with inputs in span{H 0..2, q i0} + V → add 1 wedge to get 5 wedges!
      rcases hH_in_W i1 (Or.inl (by simp [i1])) 3 with ⟨α3, β3, hα3, hβ3, hH3⟩
      have hW4_prev1 : ∀ j : Fin d, j < i1 → polarMat (q j) ∈ W4 := fun j hj => by
        have : j = i0 := Fin.ext (show j.val = 0 by have : j.val < 1 := hj; omega)
        subst this; exact hW4_q0
      have hα3p := isQuad_and_polarMat_mem_of_mem_prev hq_quad W4 i1 hW4_prev1 hα3
      have hβ3p := isQuad_and_polarMat_mem_of_mem_prev hq_quad W4 i1 hW4_prev1 hβ3
      have hsum3 : ∀ w : Vec 3, IsQuad (∑ s : Fin 3, w s • H ⟨s.val, by omega⟩) ∧
          polarMat (∑ s : Fin 3, w s • H ⟨s.val, by omega⟩) ∈ W4 := by
        intro w
        refine ⟨isQuad_sum Finset.univ _ fun s _ => isQuad_smul (w s) (hall_quad _), ?_⟩
        rw [polarMat_sum]
        exact Submodule.sum_mem _ fun s _ => by
          rw [polarMat_smul]
          exact W4.smul_mem _ (hW4_H012 ⟨s.val, by omega⟩ (by intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega))
      let P3 := (∑ s : Fin 3, (uvH 3).1 s • H ⟨s.val, by omega⟩) + α3
      let Q3 := (∑ s : Fin 3, (uvH 3).2 s • H ⟨s.val, by omega⟩) + β3
      have hP3 : IsQuad P3 ∧ polarMat P3 ∈ W4 := ⟨isQuad_add (hsum3 _).1 hα3p.1,
        by rw [polarMat_add]; exact W4.add_mem (hsum3 _).2 hα3p.2⟩
      have hQ3 : IsQuad Q3 ∧ polarMat Q3 ∈ W4 := ⟨isQuad_add (hsum3 _).1 hβ3p.1,
        by rw [polarMat_add]; exact W4.add_mem (hsum3 _).2 hβ3p.2⟩
      have hPQ3q : IsQuad (P3 * Q3) := hH3 ▸ hall_quad 3
      rcases deg2_product_polar_rank_le_2 hP3.1 hQ3.1 hPQ3q with ⟨a, b, hrk⟩
      rcases polarMat_eq_wedgeMat_of_quadRank_le_two
        (isQuad_add (isQuad_add hPQ3q (isQuad_smul a hP3.1)) (isQuad_smul b hQ3.1)) hrk with ⟨u3n, v3n, hwm3⟩
      let u5 : Fin 5 → Vec 8 := Fin.snoc u4 u3n
      let v5 : Fin 5 → Vec 8 := Fin.snoc v4 v3n
      have hW5_H : ∀ r : Fin 4, polarMat (H r) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin 5 => wedgeMat (u5 t) (v5 t)) := by
        intro r
        by_cases hr3 : r = 3
        · subst hr3
          exact polarMat_mem_snoc_of_add_wedge u4 v4 u3n v3n (B := a • P3 + b • Q3)
            (by rw [polarMat_add, polarMat_smul, polarMat_smul]; exact W4.add_mem (W4.smul_mem a hP3.2) (W4.smul_mem b hQ3.2))
            (by rw [hH3]; convert hwm3 using 2; ext x; simp [P3, Q3, Pi.add_apply]; ring)
        · exact span_wedge_snoc_le u4 v4 u3n v3n (hW4_H012 r hr3)
      have hW5_init : ∀ j : Fin d, j.val < 1 →
          polarMat (q j) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin 5 => wedgeMat (u5 t) (v5 t)) := by
        intro j hj
        have hjeq : j = i0 := Fin.ext (show j.val = 0 by omega)
        subst hjeq; exact span_wedge_snoc_le u4 v4 u3n v3n hW4_q0
      rcases flatten_terminals_all_quad H q cT uT vT hall_quad hq_quad q_decomp 5 u5 v5 hW5_H 1 (by omega) hW5_init with
        ⟨u, v, huv⟩
      exact hfinish (5 + (d - 1)) (by omega) ⟨u, v, huv⟩
  · -- Case B: There exists a non-quadratic helper `H k`!
    push Not at hall_quad
    rcases hall_quad with ⟨k, hHk_nq⟩
    -- Helper: any helper r with uvH r = (0, 0) and (∀ i, r.val < before i) is a product of two affines!
    have haff_prod_of_zero : ∀ r : Fin 4, uvH r = (0, 0) → (∀ i : Fin d, r.val < before i) →
        IsQuad (H r) ∧ quadRank (H r) ≤ 2 := by
      intro r huvr hltb
      rcases H_decomp r with ⟨α, β, hα, hβ, hHr⟩
      have hempty : {f : BFun 8 | ∃ i : Fin d, before i ≤ r.val ∧ f = q i} = ∅ := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro i hi _; have := hltb i; omega
      rw [hempty, Submodule.span_empty, sup_bot_eq] at hα hβ
      have h1 : (uvH r).1 = 0 := congr_arg Prod.fst huvr
      have h2 : (uvH r).2 = 0 := congr_arg Prod.snd huvr
      rw [h1, h2] at hHr
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hHr
      rw [hHr]
      refine ⟨isAffine_mul_isQuad hα hβ, ?_⟩
      rcases hα with ⟨c1, u1, h1'⟩; rcases hβ with ⟨c2, u2, h2'⟩
      have heq : α * β = fun x => (c1 + dotProduct u1 x) * (c2 + dotProduct u2 x) := funext fun x => by simp [h1', h2']
      unfold quadRank; rw [heq, polarMat_aff_mul]; exact wedgeMat_rank_le_two u1 u2
    have huv0_always : uvH 0 = (0, 0) := Prod.ext (funext fun s => Fin.elim0 s) (funext fun s => Fin.elim0 s)
    have hlt_b_of_lt3 : ∀ r : Fin 4, r.val < 3 → ∀ i : Fin d, r.val < before i := by
      intro r hr i
      by_cases hi0 : i.val = 0
      · have : i = i0 := Fin.ext hi0; rw [this]; omega
      · rw [hb_ge1 i (by omega)]; omega
    -- Deduce that ALL r ≠ k satisfy IsQuad (H r) ∧ quadRank (H r) ≤ 2!
    have huv_eq_zero_of_p : (p1 = 0 → uvH 1 = (0, 0)) ∧ (p2 = 0 → uvH 2 = (0, 0)) ∧ (p3 = 0 → uvH 3 = (0, 0)) := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have hcp : canonPair u1F.val v1F.val = (0, 0) := by rw [hp1, h]; rfl
        rcases (canonPair_eq_zero_iff16 ⟨u1F.val, by omega⟩ ⟨v1F.val, by omega⟩).mp hcp with ⟨ha, hb⟩
        exact Prod.ext ((vecToNat_eq_zero_iff _).mp ha) ((vecToNat_eq_zero_iff _).mp hb)
      · have hcp : canonPair u2F.val v2F.val = (0, 0) := by rw [hp2, h]; rfl
        rcases (canonPair_eq_zero_iff16 ⟨u2F.val, by omega⟩ ⟨v2F.val, by omega⟩).mp hcp with ⟨ha, hb⟩
        exact Prod.ext ((vecToNat_eq_zero_iff _).mp ha) ((vecToNat_eq_zero_iff _).mp hb)
      · have hcp : canonPair u3F.val v3F.val = (0, 0) := by rw [hp3, h]; rfl
        rcases (canonPair_eq_zero_iff16 ⟨u3F.val, by omega⟩ ⟨v3F.val, by omega⟩).mp hcp with ⟨ha, hb⟩
        exact Prod.ext ((vecToNat_eq_zero_iff _).mp ha) ((vecToNat_eq_zero_iff _).mp hb)
    have hk_ne_0 : k ≠ 0 := by
      intro hk0; subst hk0; exact hHk_nq (haff_prod_of_zero 0 huv0_always (hlt_b_of_lt3 0 (by omega))).1
    have hother : ∀ r : Fin 4, r ≠ k → IsQuad (H r) ∧ quadRank (H r) ≤ 2 := by
      rcases (show before i0 = 4 ∨ before i0 = 3 by omega) with hb4 | hb3
      · have hlt_all : ∀ r : Fin 4, ∀ i : Fin d, r.val < before i := fun r i => by
          by_cases hi0 : i.val = 0
          · have : i = i0 := Fin.ext hi0; rw [this, hb4]; exact r.isLt
          · rw [hb_ge1 i (by omega)]; exact r.isLt
        have huvk_ne : uvH k ≠ (0, 0) := fun h0 => hHk_nq (haff_prod_of_zero k h0 (hlt_all k)).1
        intro r hr
        refine haff_prod_of_zero r ?_ (hlt_all r)
        fin_cases k
        · exact (hk_ne_0 rfl).elim
        · have hp1ne : p1 ≠ 0 := fun h => huvk_ne (huv_eq_zero_of_p.1 h)
          have h23 := surviving_p1_ne p1 p2 p3 hsurv hp1ne
          fin_cases r
          · exact huv0_always
          · exact (hr rfl).elim
          · exact huv_eq_zero_of_p.2.1 h23.1
          · exact huv_eq_zero_of_p.2.2 h23.2
        · have hp2ne : p2 ≠ 0 := fun h => huvk_ne (huv_eq_zero_of_p.2.1 h)
          have h13 := surviving_p2_ne p1 p2 p3 hsurv hp2ne
          fin_cases r
          · exact huv0_always
          · exact huv_eq_zero_of_p.1 h13.1
          · exact (hr rfl).elim
          · exact huv_eq_zero_of_p.2.2 h13.2
        · have hp3ne : p3 ≠ 0 := fun h => huvk_ne (huv_eq_zero_of_p.2.2 h)
          have h12 := surviving_p3_ne p1 p2 p3 hsurv hp3ne
          fin_cases r
          · exact huv0_always
          · exact huv_eq_zero_of_p.1 h12.1
          · exact huv_eq_zero_of_p.2.1 h12.2
          · exact (hr rfl).elim
      · rcases hpin3 hb3 with ⟨huv1, huv2, _, _⟩
        have h012 : ∀ r : Fin 4, r.val < 3 → IsQuad (H r) ∧ quadRank (H r) ≤ 2 := by
          intro r hr
          refine haff_prod_of_zero r ?_ (hlt_b_of_lt3 r hr)
          fin_cases r
          · exact huv0_always
          · exact huv1
          · exact huv2
          · exact absurd hr (by decide)
        have hk3 : k = 3 := by
          by_contra hne
          exact hHk_nq (h012 k (by have : k.val ≠ 3 := fun h => hne (Fin.ext h); omega)).1
        subst hk3
        intro r hr
        exact h012 r (by have : r.val ≠ 3 := fun h => hr (Fin.ext h); omega)
    rcases three_wedges_of_other_helpers H k hother with ⟨u3, v3, hu3⟩
    let W3 := Submodule.span (ZMod 2) (Set.range fun t : Fin 3 => wedgeMat (u3 t) (v3 t))
    -- Now split on whether `uvH k` has dim = 2 or dim ≤ 1!
    by_cases hdim1 : (canonPair (vecToNat (uvH k).1) (vecToNat (uvH k).2)).2 = 0
    · -- Subcase B2 (`dim ≤ 1` for H k)!
      rcases H_decomp k with ⟨αk, βk, hαk, hβk, hHk_dec⟩
      have hfactor := dim_le_one_of_canonPair_snd_zero (by omega) (uvH k).1 (uvH k).2 hdim1
      -- Rewrite H k = P₁ * R₁ where R₁ has ZERO H_{<k}-part!
      have hHk_fac : ∃ (w : Vec k.val) (P₁ R₁ : BFun 8),
          (P₁ = (∑ s : Fin k.val, w s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) + αk ∨
           P₁ = (∑ s : Fin k.val, w s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) + βk ∨
           P₁ = αk) ∧
          (R₁ = αk ∨ R₁ = βk ∨ R₁ = αk + βk + fun _ => 1) ∧
          H k = P₁ * R₁ := by
        rcases hfactor with hu0 | hv0 | huv_eq
        · rw [hu0] at hHk_dec
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hHk_dec
          refine ⟨(uvH k).2, (∑ s : Fin k.val, (uvH k).2 s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) + βk, αk,
            Or.inr (Or.inl rfl), Or.inl rfl, ?_⟩
          rw [hHk_dec]; ext x; simp [Pi.mul_apply, mul_comm]
        · rw [hv0] at hHk_dec
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hHk_dec
          exact ⟨(uvH k).1, (∑ s : Fin k.val, (uvH k).1 s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) + αk, βk,
            Or.inl rfl, Or.inr (Or.inl rfl), hHk_dec⟩
        · rw [huv_eq] at hHk_dec
          set X := ∑ s : Fin k.val, (uvH k).2 s • H ⟨s.val, lt_trans s.isLt k.isLt⟩
          rcases mul_factor_elim X αk βk 1 1 with ⟨P₁, R₁, hP1, hR1, hmul⟩
          simp only [one_smul] at hmul
          exact ⟨(uvH k).2, P₁, R₁, hP1, hR1, by rw [hHk_dec, hmul]⟩
      rcases hHk_fac with ⟨w, P₁, R₁, hP1_cases, hR1_cases, hHk_PR⟩
      -- Note: all shifts of H k lie in V (if before 0 = 4 or k < 3) or V ⊔ span{q 0} (if before 0 = 3 and k = 3)!
      have hH_sum_quad : IsQuad (∑ s : Fin k.val, w s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) ∧
          polarMat (∑ s : Fin k.val, w s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) ∈ W3 := by
        refine ⟨isQuad_sum Finset.univ _ fun s _ => isQuad_smul (w s)
            (hother ⟨s.val, lt_trans s.isLt k.isLt⟩ (by intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega)).1, ?_⟩
        rw [polarMat_sum]
        exact Submodule.sum_mem _ fun s _ => by
          rw [polarMat_smul]
          exact W3.smul_mem _ (hu3 ⟨s.val, lt_trans s.isLt k.isLt⟩ (by intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega))
      have hαβ_in : αk ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i1 ∧ f = q j} ∧
                    βk ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i1 ∧ f = q j} := by
        have hsub : {f : BFun 8 | ∃ i : Fin d, before i ≤ k.val ∧ f = q i} ≤
            {f : BFun 8 | ∃ j : Fin d, j < i1 ∧ f = q j} := by
          rintro _ ⟨i, hi, rfl⟩
          have hi0 : i.val = 0 := by by_contra hne; have := hb_ge1 i (by omega); have := k.isLt; omega
          exact ⟨i, show i.val < 1 by omega, rfl⟩
        exact ⟨(sup_le_sup_left (Submodule.span_mono hsub) (affineSubmodule 8)) hαk,
               (sup_le_sup_left (Submodule.span_mono hsub) (affineSubmodule 8)) hβk⟩
      have hαβ_quad : IsQuad αk ∧ IsQuad βk := by
        have h1 := isQuad_and_polarMat_mem_of_mem_prev hq_quad ⊤ i1 (fun _ _ => trivial) hαβ_in.1
        have h2 := isQuad_and_polarMat_mem_of_mem_prev hq_quad ⊤ i1 (fun _ _ => trivial) hαβ_in.2
        exact ⟨h1.1, h2.1⟩
      have hP1_quad : IsQuad P₁ := by
        rcases hP1_cases with rfl | rfl | rfl
        · exact isQuad_add hH_sum_quad.1 hαβ_quad.1
        · exact isQuad_add hH_sum_quad.1 hαβ_quad.2
        · exact hαβ_quad.1
      have hR1_quad : IsQuad R₁ := by
        rcases hR1_cases with rfl | rfl | rfl
        · exact hαβ_quad.1
        · exact hαβ_quad.2
        · exact isQuad_add (isQuad_add hαβ_quad.1 hαβ_quad.2) (isQuad_const 1)
      -- Split on whether R₁ is affine (Subcase B2a) or non-affine (Subcase B2b: before 0 = 3, k = 3)!
      by_cases hR1_aff : IsAffine R₁
      · -- Subcase B2a: R₁ is affine!
        rcases strict_bias_of_quad_mul_affine_nonquad hP1_quad hR1_aff (hHk_PR ▸ hHk_nq) with
          ⟨qstar, hqs_q, hqs_rk, hqs_bias⟩
        rcases polarMat_eq_wedgeMat_of_quadRank_le_two hqs_q hqs_rk with ⟨uqs, vqs, hwqs⟩
        let u4 : Fin 4 → Vec 8 := Fin.snoc u3 uqs
        let v4 : Fin 4 → Vec 8 := Fin.snoc v3 vqs
        let W4 := Submodule.span (ZMod 2) (Set.range fun t : Fin 4 => wedgeMat (u4 t) (v4 t))
        have hW4_H : ∀ r : Fin 4, r ≠ k → polarMat (H r) ∈ W4 :=
          fun r hr => span_wedge_snoc_le u3 v3 uqs vqs (hu3 r hr)
        have hW4_qs : polarMat qstar ∈ W4 := by rw [hwqs]; exact wedge_snoc_last_mem u3 v3 uqs vqs
        have hPQ_mem : ∀ i : Fin d, (uT i k ≠ 0 ∨ vT i k ≠ 0) →
            polarMat P₁ ∈ W4 ⊔ Submodule.span (ZMod 2) {M | ∃ j : Fin d, j < i ∧ M = polarMat (q j)} ∧
            polarMat R₁ ∈ W4 ⊔ Submodule.span (ZMod 2) {M | ∃ j : Fin d, j < i ∧ M = polarMat (q j)} := by
          intro i hi_touch
          have hR1_m : polarMat R₁ = 0 := ((isAffine_iff_isQuad_polarMat_zero R₁).mp hR1_aff).2
          refine ⟨?_, by rw [hR1_m]; exact Submodule.zero_mem _⟩
          have hαβ_pm : polarMat αk ∈ W4 ⊔ Submodule.span (ZMod 2) {M | ∃ j : Fin d, j < i ∧ M = polarMat (q j)} ∧
                        polarMat βk ∈ W4 ⊔ Submodule.span (ZMod 2) {M | ∃ j : Fin d, j < i ∧ M = polarMat (q j)} := by
            have hsub_i : {f : BFun 8 | ∃ j : Fin d, before j ≤ k.val ∧ f = q j} ≤
                {f : BFun 8 | ∃ j : Fin d, j < i ∧ f = q j} := by
              rintro _ ⟨j, hj, rfl⟩
              have hj0 : j.val = 0 := by by_contra hne; have := hb_ge1 j (by omega); have := k.isLt; omega
              have hi_pos : 0 < i.val := by
                by_contra h0
                have hieq : i = i0 := Fin.ext (show i.val = 0 by omega)
                rw [hieq] at hi_touch
                have hjeq : j = i0 := Fin.ext hj0
                rw [hjeq] at hj
                rcases hi_touch with hu | hv
                · exact hu (uT_zero_ge i0 k hj)
                · exact hv (vT_zero_ge i0 k hj)
              exact ⟨j, show j.val < i.val by omega, rfl⟩
            have hWsub : ∀ j : Fin d, j < i →
                polarMat (q j) ∈ W4 ⊔ Submodule.span (ZMod 2) {M | ∃ j' : Fin d, j' < i ∧ M = polarMat (q j')} :=
              fun j hj => Submodule.mem_sup_right (Submodule.subset_span ⟨j, hj, rfl⟩)
            exact ⟨(isQuad_and_polarMat_mem_of_mem_prev hq_quad _ i hWsub
              ((sup_le_sup_left (Submodule.span_mono hsub_i) (affineSubmodule 8)) hαk)).2,
                   (isQuad_and_polarMat_mem_of_mem_prev hq_quad _ i hWsub
              ((sup_le_sup_left (Submodule.span_mono hsub_i) (affineSubmodule 8)) hβk)).2⟩
          rcases hP1_cases with rfl | rfl | rfl
          · rw [polarMat_add]
            exact Submodule.add_mem _ (Submodule.mem_sup_left (span_wedge_snoc_le u3 v3 uqs vqs hH_sum_quad.2)) hαβ_pm.1
          · rw [polarMat_add]
            exact Submodule.add_mem _ (Submodule.mem_sup_left (span_wedge_snoc_le u3 v3 uqs vqs hH_sum_quad.2)) hαβ_pm.2
          · exact hαβ_pm.1
        rcases flatten_terminals_single_nonquad_helper H q cT uT vT k (fun r hr => (hother r hr).1) hq_quad q_decomp
          P₁ R₁ qstar hP1_quad hR1_quad hqs_q hHk_PR (hHk_PR ▸ hqs_bias) 4 u4 v4 hW4_H hW4_qs hPQ_mem
          0 (by omega) (fun _ hj => by omega) with ⟨u, v, huv⟩
        exact hfinish (4 + (d - 0)) (by omega) ⟨u, v, huv⟩
      · -- Subcase B2b: ¬ IsAffine R₁! This forces before i0 = 3 and k = 3!
        have hb3 : before i0 = 3 := by
          by_contra hne
          have hb4 : before i0 = 4 := by omega
          have hsub_empty : {f : BFun 8 | ∃ i : Fin d, before i ≤ k.val ∧ f = q i} = ∅ := by
            ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro i hi _
            by_cases hi0 : i.val = 0
            · have : i = i0 := Fin.ext hi0; rw [this, hb4] at hi; have := k.isLt; omega
            · have := hb_ge1 i (by omega); have := k.isLt; omega
          rw [hsub_empty, Submodule.span_empty, sup_bot_eq] at hαk hβk
          apply hR1_aff
          rcases hR1_cases with rfl | rfl | rfl
          · exact hαk
          · exact hβk
          · exact isAffine_add (isAffine_add hαk hβk) (isAffine_const 1)
        have hk3 : k = 3 := by
          by_contra hne
          have hklt3 : k.val < 3 := by have : k.val ≠ 3 := fun h => hne (Fin.ext h); omega
          have hsub_empty : {f : BFun 8 | ∃ i : Fin d, before i ≤ k.val ∧ f = q i} = ∅ := by
            ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro i hi _
            have := hlt_b_of_lt3 k hklt3 i; omega
          rw [hsub_empty, Submodule.span_empty, sup_bot_eq] at hαk hβk
          apply hR1_aff
          rcases hR1_cases with rfl | rfl | rfl
          · exact hαk
          · exact hβk
          · exact isAffine_add (isAffine_add hαk hβk) (isAffine_const 1)
        subst hk3
        -- Write αk = eα • q i0 + Lα and βk = eβ • q i0 + Lβ, so R₁ = q i0 + LR!
        have hlt1_eq : {f : BFun 8 | ∃ j : Fin d, j < i1 ∧ f = q j} = {q i0} := by
          ext f; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, i0, i1, Fin.lt_def]
          constructor
          · rintro ⟨j, hj, rfl⟩; congr 1; exact Fin.ext (show j.val = 0 by omega)
          · rintro rfl; exact ⟨⟨0, by omega⟩, show 0 < 1 by omega, rfl⟩
        have hdecomp_q0 : ∀ f ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i1 ∧ f = q j},
            ∃ (e : ZMod 2) (L : BFun 8), IsAffine L ∧ f = e • q i0 + L := by
          intro f hf; rw [hlt1_eq] at hf
          rcases Submodule.mem_sup.mp hf with ⟨L, hL, z, hz, rfl⟩
          rw [Submodule.mem_span_singleton] at hz; rcases hz with ⟨e, rfl⟩
          exact ⟨e, L, hL, by abel⟩
        rcases hdecomp_q0 αk hαβ_in.1 with ⟨eα, Lα, hLα, hαk_eq⟩
        rcases hdecomp_q0 βk hαβ_in.2 with ⟨eβ, Lβ, hLβ, hβk_eq⟩
        -- Extract R₁ = q i0 + LR (since ¬ IsAffine R₁ forces coeff of q i0 = 1!)
        have hR1_form : ∃ LR : BFun 8, IsAffine LR ∧ R₁ = q i0 + LR := by
          have hmem : R₁ ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i1 ∧ f = q j} := by
            rcases hR1_cases with rfl | rfl | rfl
            · exact hαβ_in.1
            · exact hαβ_in.2
            · exact Submodule.add_mem _ (Submodule.add_mem _ hαβ_in.1 hαβ_in.2) (Submodule.mem_sup_left (isAffine_const 1))
          rcases hdecomp_q0 R₁ hmem with ⟨eR, LR, hLR, hR1e⟩
          rcases zmod2_eq_zero_or_one eR with rfl | rfl
          · exfalso; apply hR1_aff; simpa [hR1e] using hLR
          · exact ⟨LR, hLR, by simpa using hR1e⟩
        rcases hR1_form with ⟨LR, hLR, hR1_eq⟩
        -- Rewrite P₁ = eP • q i0 + Q_base where Q_base ∈ span{H 0, H 1, H 2} + V!
        have hP1_form : ∃ (eP : ZMod 2) (Q_base : BFun 8),
            IsQuad Q_base ∧ polarMat Q_base ∈ W3 ∧ P₁ = eP • q i0 + Q_base := by
          rcases hP1_cases with rfl | rfl | rfl
          · refine ⟨eα, (∑ s : Fin (3 : Fin 4).val, w s • H ⟨s.val, lt_trans s.isLt (3 : Fin 4).isLt⟩) + Lα,
              isQuad_add hH_sum_quad.1 (isQuad_of_isAffine hLα),
              by rw [polarMat_add, ((isAffine_iff_isQuad_polarMat_zero Lα).mp hLα).2, add_zero]; exact hH_sum_quad.2, ?_⟩
            rw [hαk_eq]; abel
          · refine ⟨eβ, (∑ s : Fin (3 : Fin 4).val, w s • H ⟨s.val, lt_trans s.isLt (3 : Fin 4).isLt⟩) + Lβ,
              isQuad_add hH_sum_quad.1 (isQuad_of_isAffine hLβ),
              by rw [polarMat_add, ((isAffine_iff_isQuad_polarMat_zero Lβ).mp hLβ).2, add_zero]; exact hH_sum_quad.2, ?_⟩
            rw [hβk_eq]; abel
          · refine ⟨eα, Lα, isQuad_of_isAffine hLα,
              by rw [((isAffine_iff_isQuad_polarMat_zero Lα).mp hLα).2]; exact W3.zero_mem, hαk_eq⟩
        rcases hP1_form with ⟨eP, Q_base, hQb_q, hQb_W3, hP1_eq⟩
        -- Absorb eP • q i0 using (q i0 + LR)^2 = q i0 + LR:
        -- H 3 = (q i0 + LR) * (Q_base + eP • LR + eP • 1)!
        let P_bent : BFun 8 := q i0 + LR
        let Q_clean : BFun 8 := Q_base + eP • LR + eP • (fun _ => 1)
        have hH3_bent : H 3 = P_bent * Q_clean := by
          rw [hHk_PR, hP1_eq, hR1_eq]
          ext x; simp only [P_bent, Q_clean, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
          have key : ∀ (e q0 l qb : ZMod 2), (e * q0 + qb) * (q0 + l) = (q0 + l) * (qb + e * l + e * 1) := by
            intro e q0 l qb; fin_cases e <;> fin_cases q0 <;> fin_cases l <;> fin_cases qb <;> decide
          exact key eP (q i0 x) (LR x) (Q_base x)
        have hPb_quad : IsQuad P_bent := isQuad_add (hq_quad i0) (isQuad_of_isAffine hLR)
        have hPb_rk8 : quadRank P_bent = 8 := by
          have hmemS : P_bent ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F) :=
            Submodule.add_mem _ (q_mem_S i0) (Submodule.mem_sup_left hLR)
          have hnotV : P_bent ∉ affineSubmodule 8 := by
            intro hV; apply q_not_prev i0
            have hlt0 : {f : BFun 8 | ∃ j : Fin d, j < i0 ∧ f = q j} = ∅ := by ext f; simp [i0, Fin.lt_def]
            rw [hlt0, Submodule.span_empty, sup_bot_eq]
            have heq : q i0 = P_bent + LR := by ext x; simp [P_bent, add_assoc, zmod2_add_self]
            rw [heq]; exact (affineSubmodule 8).add_mem hV hLR
          exact ((bent8_mem_S_props hF_quad hF_rk8 hmemS).2 hnotV).1
        have hPb_ne0 : biasSum P_bent ≠ 0 := biasSum_ne_zero_of_full_quadRank hPb_quad hPb_rk8
        rcases bent_product_strict_bias (Q := Q_clean) hPb_ne0 with ⟨ab, bb, hbias_b⟩
        let qstar : BFun 8 := ab • P_bent + bb • Q_clean
        have hQc_quad : IsQuad Q_clean :=
          isQuad_add (isQuad_add hQb_q (isQuad_smul eP (isQuad_of_isAffine hLR))) (isQuad_smul eP (isQuad_const 1))
        have hqs_q : IsQuad qstar := isQuad_add (isQuad_smul ab hPb_quad) (isQuad_smul bb hQc_quad)
        -- Build 4 wedges: H 0, H 1, H 2 (3) + T_0 (1), spanning H 0, H 1, H 2, q i0, P_bent, Q_clean, AND qstar!
        rcases hpin3 hb3 with ⟨_, _, huv0, _⟩
        rcases q_decomp i0 with ⟨α0, β0, γ0, hα0, hβ0, hγ0, hq0⟩
        have hlt0_empty : {f : BFun 8 | ∃ j : Fin d, j < i0 ∧ f = q j} = ∅ := by ext f; simp [i0, Fin.lt_def]
        rw [hlt0_empty, Submodule.span_empty, sup_bot_eq] at hα0 hβ0 hγ0
        have hq0_eq : q i0 = (∑ r : Fin 4, cT i0 r • H r) + α0 * β0 + γ0 := by
          have hu0z : (∑ r : Fin 4, uT i0 r • H r) = 0 := Finset.sum_eq_zero fun r _ => by rw [(huv0 r).1, zero_smul]
          have hv0z : (∑ r : Fin 4, vT i0 r • H r) = 0 := Finset.sum_eq_zero fun r _ => by rw [(huv0 r).2, zero_smul]
          rwa [hu0z, hv0z, zero_add, zero_add] at hq0
        have hT0_wm : ∃ ua va : Vec 8, polarMat (α0 * β0) = wedgeMat ua va := by
          rcases hα0 with ⟨c1, u1, h1⟩; rcases hβ0 with ⟨c2, u2, h2⟩
          exact ⟨u1, u2, by
            have : α0 * β0 = fun x => (c1 + dotProduct u1 x) * (c2 + dotProduct u2 x) := funext fun x => by simp [h1, h2]
            rw [this, polarMat_aff_mul]⟩
        rcases hT0_wm with ⟨ua, va, hua⟩
        let u4 : Fin 4 → Vec 8 := Fin.snoc u3 ua
        let v4 : Fin 4 → Vec 8 := Fin.snoc v3 va
        let W4 := Submodule.span (ZMod 2) (Set.range fun t : Fin 4 => wedgeMat (u4 t) (v4 t))
        have hW4_H : ∀ r : Fin 4, r ≠ 3 → polarMat (H r) ∈ W4 :=
          fun r hr => span_wedge_snoc_le u3 v3 ua va (hu3 r hr)
        have hW4_q0 : polarMat (q i0) ∈ W4 := by
          rw [hq0_eq, polarMat_add, polarMat_add, ((isAffine_iff_isQuad_polarMat_zero γ0).mp hγ0).2, add_zero, hua]
          refine W4.add_mem ?_ (wedge_snoc_last_mem u3 v3 ua va)
          rw [polarMat_sum]
          refine Submodule.sum_mem _ fun r _ => ?_
          by_cases hr3 : r = 3
          · rw [hr3, cT_zero_ge i0 3 (by omega), zero_smul, polarMat_zero]; exact W4.zero_mem
          · rw [polarMat_smul]; exact W4.smul_mem _ (hW4_H r hr3)
        have hW4_Pb : polarMat P_bent ∈ W4 := by
          rw [show polarMat P_bent = polarMat (q i0) by
            simp only [P_bent, polarMat_add, ((isAffine_iff_isQuad_polarMat_zero LR).mp hLR).2, add_zero]]
          exact hW4_q0
        have hW4_Qc : polarMat Q_clean ∈ W4 := by
          have hpm : polarMat Q_clean = polarMat Q_base := by
            simp only [Q_clean, polarMat_add, polarMat_smul,
              ((isAffine_iff_isQuad_polarMat_zero LR).mp hLR).2,
              ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const 1)).2, smul_zero, add_zero]
          rw [hpm]; exact span_wedge_snoc_le u3 v3 ua va hQb_W3
        have hW4_qs : polarMat qstar ∈ W4 := by
          simp only [qstar, polarMat_add, polarMat_smul]
          exact W4.add_mem (W4.smul_mem ab hW4_Pb) (W4.smul_mem bb hW4_Qc)
        have hbias' : (2 : ℤ) ^ 8 < 2 * |biasSum (H 3 + qstar)| := by
          rw [hH3_bent]; simpa only [qstar, add_assoc] using hbias_b
        have hW4_init : ∀ j : Fin d, j.val < 1 → polarMat (q j) ∈ W4 := by
          intro j hj; have : j = i0 := Fin.ext (show j.val = 0 by omega); subst this; exact hW4_q0
        rcases flatten_terminals_single_nonquad_helper H q cT uT vT 3 (fun r hr => (hother r hr).1) hq_quad q_decomp
          P_bent Q_clean qstar hPb_quad hQc_quad hqs_q hH3_bent hbias' 4 u4 v4 hW4_H hW4_qs
          (fun _ _ => ⟨Submodule.mem_sup_left hW4_Pb, Submodule.mem_sup_left hW4_Qc⟩)
          1 (by omega) hW4_init with ⟨u, v, huv⟩
        exact hfinish (4 + (d - 1)) (by omega) ⟨u, v, huv⟩
    · -- Subcase B1 (`dim = 2` for H k!): one of the 4 dim-2 topologies!
      have hall_d1 : allTriCosetsDepth1 arr k.val = true := by
        rcases h4_m4_dim2_allTriCosetsDepth1 with ⟨h8, h9, h11, h24⟩
        fin_cases k
        · exact (hk_ne_0 rfl).elim
        · exact (hdim1 (canonPair_1_snd_zero u1F v1F)).elim
        · have hp2_eq : p2 = 4 := by
            have hne : (canonPair u2F.val v2F.val).2 ≠ 0 := hdim1
            rw [hp2] at hne
            exact surviving_dim2_p2 p2 hne
          have hp13 := surviving_p2_ne p1 p2 p3 hsurv (by rw [hp2_eq]; decide)
          rw [show arr = dp4Arr p1 p2 p3 from rfl, hp13.1, hp2_eq, hp13.2]
          exact h24
        · have hne : (canonPair u3F.val v3F.val).2 ≠ 0 := hdim1
          rw [hp3] at hne
          rcases surviving_dim2_p3 p1 p2 p3 hsurv hne with ⟨hp10, hp20, hp3_cases⟩
          rw [show arr = dp4Arr p1 p2 p3 from rfl, hp10, hp20]
          rcases hp3_cases with rfl | rfl | rfl
          · exact h8
          · exact h9
          · exact h11
      -- Every terminal i : Fin d participates in a triangle, so uT i = vT i = 0 and cT i is pinned!
      have hterm_d1 : ∀ i : Fin d, uT i = 0 ∧ vT i = 0 ∧
          (vecToNat (cT i) = 15 ^^^ (1 <<< k.val) ∨ cT i k = 1) := by
        intro i
        have hex2 : ∃ j1 j2 : Fin d, i ≠ j1 ∧ i ≠ j2 ∧ j1 ≠ j2 := by
          by_cases h0 : i = i0
          · exact ⟨i1, i2, by rw [h0]; intro h; have := congr_arg Fin.val h; simp [i0, i1] at this,
              by rw [h0]; intro h; have := congr_arg Fin.val h; simp [i0, i2] at this,
              by intro h; have := congr_arg Fin.val h; simp [i1, i2] at this⟩
          · by_cases h1 : i = i1
            · exact ⟨i0, i2, by rw [h1]; intro h; have := congr_arg Fin.val h; simp [i0, i1] at this,
                by rw [h1]; intro h; have := congr_arg Fin.val h; simp [i1, i2] at this,
                by intro h; have := congr_arg Fin.val h; simp [i0, i2] at this⟩
            · exact ⟨i0, i1, h0, h1, by intro h; have := congr_arg Fin.val h; simp [i0, i1] at this⟩
        rcases hex2 with ⟨j1, j2, h1, h2, h12⟩
        rcases depth1_of_allTriCosetsDepth1 hall_d1
          ⟨vecToNat (cT i), vecToNat_lt _⟩ ⟨vecToNat (uT i), vecToNat_lt _⟩ ⟨vecToNat (vT i), vecToNat_lt _⟩
          ⟨vecToNat (cT j1), vecToNat_lt _⟩ ⟨vecToNat (uT j1), vecToNat_lt _⟩ ⟨vecToNat (vT j1), vecToNat_lt _⟩
          ⟨vecToNat (cT j2), vecToNat_lt _⟩ ⟨vecToNat (uT j2), vecToNat_lt _⟩ ⟨vecToNat (vT j2), vecToNat_lt _⟩
          (ht1 i) (ht1 j1) (ht1 j2) (ht2 i j1 h1) (ht2 i j2 h2) (ht2 j1 j2 h12) with ⟨hu0, hv0, hck⟩
        have hu : uT i = 0 := (vecToNat_eq_zero_iff _).mp (congr_arg Fin.val hu0)
        have hv : vT i = 0 := (vecToNat_eq_zero_iff _).mp (congr_arg Fin.val hv0)
        refine ⟨hu, hv, ?_⟩
        rcases hck with heq | hbit
        · exact Or.inl heq
        · right
          have hnv := congr_fun (natToVec_vecToNat (cT i)) k
          simp only [natToVec, hbit, ↓reduceIte] at hnv
          exact hnv.symm
      -- Extract q i = cT i k • H k + S_c i + α_i * β_i + γ_i for every i!
      have hq_simple : ∀ i : Fin d, ∃ α β γ : BFun 8,
          α ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
          β ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
          γ ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {f | ∃ j : Fin d, j < i ∧ f = q j} ∧
          q i = cT i k • H k + (∑ r ∈ Finset.univ.erase k, cT i r • H r) + α * β + γ := by
        intro i
        rcases q_decomp i with ⟨α, β, γ, hα, hβ, hγ, hqi⟩
        rcases hterm_d1 i with ⟨hui, hvi, _⟩
        rw [hui, hvi] at hqi
        simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hqi
        refine ⟨α, β, γ, hα, hβ, hγ, ?_⟩
        rw [hqi, ← Finset.add_sum_erase Finset.univ (fun r => cT i r • H r) (Finset.mem_univ k)]
      -- For i = 0: α0, β0, γ0 ∈ V, so cT i0 k = 0!
      rcases hq_simple i0 with ⟨α0, β0, γ0, hα0, hβ0, hγ0, hq0_eq⟩
      have hlt0_empty : {f : BFun 8 | ∃ j : Fin d, j < i0 ∧ f = q j} = ∅ := by ext f; simp [i0, Fin.lt_def]
      rw [hlt0_empty, Submodule.span_empty, sup_bot_eq] at hα0 hβ0 hγ0
      have hc0k : cT i0 k = 0 := by
        rcases zmod2_eq_zero_or_one (cT i0 k) with h0 | h1
        · exact h0
        · exfalso; apply hHk_nq
          have hHeq : H k = q i0 + (∑ r ∈ Finset.univ.erase k, cT i0 r • H r) + α0 * β0 + γ0 := by
            rw [hq0_eq, h1, one_smul]; ext x; simp only [Pi.add_apply]
            have h2 : (2 : ZMod 2) = 0 := rfl
            set S0 := (∑ r ∈ Finset.univ.erase k, cT i0 r • H r) x
            calc H k x = H k x + 2 * (S0 + α0 x * β0 x + γ0 x) := by rw [h2, zero_mul, add_zero]
              _ = H k x + S0 + α0 x * β0 x + γ0 x + S0 + α0 x * β0 x + γ0 x := by ring
          rw [hHeq]
          exact isQuad_add (isQuad_add (isQuad_add (hq_quad i0)
            (isQuad_sum _ _ fun r hr => isQuad_smul _ (hother r (Finset.ne_of_mem_erase hr)).1))
            (isAffine_mul_isQuad hα0 hβ0)) (isQuad_of_isAffine hγ0)
      have hc0_val : vecToNat (cT i0) = 15 ^^^ (1 <<< k.val) := by
        rcases (hterm_d1 i0).2.2 with h | h1
        · exact h
        · rw [hc0k] at h1; exact absurd h1 (by decide)
      -- For i = 1: cT i1 k MUST be 1 (otherwise cT i1 = cT i0 → q 0 + q 1 = T0 + T1 + aff, rank ≤ 4 < 8)!
      rcases hq_simple i1 with ⟨α1, β1, γ1, hα1, hβ1, hγ1, hq1_eq⟩
      have hlt1_eq : {f : BFun 8 | ∃ j : Fin d, j < i1 ∧ f = q j} = {q i0} := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, i0, i1, Fin.lt_def]
        constructor
        · rintro ⟨j, hj, rfl⟩; congr 1; exact Fin.ext (show j.val = 0 by omega)
        · rintro rfl; exact ⟨⟨0, by omega⟩, show 0 < 1 by omega, rfl⟩
      rw [hlt1_eq] at hα1 hβ1 hγ1
      have hmem1 : ∀ f ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) {q i0},
          ∃ (e : ZMod 2) (L : BFun 8), IsAffine L ∧ f = e • q i0 + L := by
        intro f hf
        rcases Submodule.mem_sup.mp hf with ⟨L, hL, z, hz, rfl⟩
        rw [Submodule.mem_span_singleton] at hz; rcases hz with ⟨e, rfl⟩
        exact ⟨e, L, hL, by abel⟩
      rcases hmem1 α1 hα1 with ⟨eα1, Lα1, hLα1, rfl⟩
      rcases hmem1 β1 hβ1 with ⟨eβ1, Lβ1, hLβ1, rfl⟩
      rcases hmem1 γ1 hγ1 with ⟨eγ1, Lγ1, hLγ1, rfl⟩
      have hc1k : cT i1 k = 1 := by
        rcases zmod2_eq_zero_or_one (cT i1 k) with hc10 | hc11
        · exfalso
          have hc1_val : vecToNat (cT i1) = 15 ^^^ (1 <<< k.val) := by
            rcases (hterm_d1 i1).2.2 with h | h1
            · exact h
            · rw [hc10] at h1; exact absurd h1 (by decide)
          have hceq : cT i0 = cT i1 := by
            rw [← natToVec_vecToNat (cT i0), ← natToVec_vecToNat (cT i1), hc0_val, hc1_val]
          have hT1_eq : (eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1) =
              (1 + eγ1) • q i0 + q i1 + α0 * β0 + (γ0 + Lγ1) := by
            ext x
            have h0x := congr_fun hq0_eq x
            have h1x := congr_fun hq1_eq x
            rw [hc0k, zero_smul, zero_add] at h0x
            rw [hc10, zero_smul, zero_add, ← hceq] at h1x
            simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h0x h1x ⊢
            have h2 : (2 : ZMod 2) = 0 := rfl
            set S0 := (∑ r ∈ Finset.univ.erase k, cT i0 r • H r) x
            calc (eα1 * q i0 x + Lα1 x) * (eβ1 * q i0 x + Lβ1 x)
                = (eα1 * q i0 x + Lα1 x) * (eβ1 * q i0 x + Lβ1 x) +
                  2 * (S0 + α0 x * β0 x + γ0 x + eγ1 * q i0 x + Lγ1 x) := by rw [h2, zero_mul, add_zero]
              _ = (S0 + α0 x * β0 x + γ0 x) + (S0 + (eα1 * q i0 x + Lα1 x) * (eβ1 * q i0 x + Lβ1 x) + (eγ1 * q i0 x + Lγ1 x)) +
                  eγ1 * q i0 x + α0 x * β0 x + (γ0 x + Lγ1 x) := by ring
              _ = q i0 x + q i1 x + eγ1 * q i0 x + α0 x * β0 x + (γ0 x + Lγ1 x) := by rw [← h0x, ← h1x]
              _ = (1 + eγ1) * q i0 x + q i1 x + α0 x * β0 x + (γ0 x + Lγ1 x) := by ring
          have hT1q : IsQuad ((eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1)) := by
            rw [hT1_eq]
            exact isQuad_add (isQuad_add (isQuad_add (isQuad_smul _ (hq_quad i0)) (hq_quad i1))
              (isAffine_mul_isQuad hα0 hβ0)) (isQuad_of_isAffine (isAffine_add hγ0 hLγ1))
          rcases deg2_product_polar_rank_le_2
            (isQuad_add (isQuad_smul eα1 (hq_quad i0)) (isQuad_of_isAffine hLα1))
            (isQuad_add (isQuad_smul eβ1 (hq_quad i0)) (isQuad_of_isAffine hLβ1)) hT1q with ⟨a, b, hrk⟩
          have hT0_rk : quadRank (α0 * β0) ≤ 2 := by
            rcases hα0 with ⟨c1, u1, h1⟩; rcases hβ0 with ⟨c2, u2, h2⟩
            unfold quadRank
            rw [show α0 * β0 = fun x => (c1 + dotProduct u1 x) * (c2 + dotProduct u2 x) from funext fun x => by simp [h1, h2],
              polarMat_aff_mul]
            exact wedgeMat_rank_le_two u1 u2
          let e : ZMod 2 := 1 + eγ1 + a * eα1 + b * eβ1
          let target : BFun 8 := e • q i0 + q i1
          have hL_aff : IsAffine (γ0 + Lγ1 + a • Lα1 + b • Lβ1) :=
            isAffine_add (isAffine_add (isAffine_add hγ0 hLγ1) (isAffine_smul a hLα1)) (isAffine_smul b hLβ1)
          have hsum : target + (α0 * β0 + ((eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1) +
              a • (eα1 • q i0 + Lα1) + b • (eβ1 • q i0 + Lβ1))) = γ0 + Lγ1 + a • Lα1 + b • Lβ1 := by
            rw [hT1_eq]; ext x; simp only [target, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h2 : (2 : ZMod 2) = 0 := rfl
            calc (1 + eγ1 + a * eα1 + b * eβ1) * q i0 x + q i1 x +
                  (α0 x * β0 x + ((1 + eγ1) * q i0 x + q i1 x + α0 x * β0 x + (γ0 x + Lγ1 x) +
                    a * (eα1 * q i0 x + Lα1 x) + b * (eβ1 * q i0 x + Lβ1 x)))
                = γ0 x + Lγ1 x + a * Lα1 x + b * Lβ1 x +
                  2 * ((1 + eγ1 + a * eα1 + b * eβ1) * q i0 x + q i1 x + α0 x * β0 x) := by ring
              _ = _ := by rw [h2, zero_mul, add_zero]
          have hpm0 : polarMat (target + (α0 * β0 + ((eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1) +
              a • (eα1 • q i0 + Lα1) + b • (eβ1 • q i0 + Lβ1)))) = 0 := by
            rw [hsum]; exact ((isAffine_iff_isQuad_polarMat_zero _).mp hL_aff).2
          rw [polarMat_add target, polarMat_add (α0 * β0)] at hpm0
          have htarget_pm : polarMat target =
              polarMat (α0 * β0) + polarMat ((eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1) +
                a • (eα1 • q i0 + Lα1) + b • (eβ1 • q i0 + Lβ1)) := by
            ext p r; have hpr := congr_fun (congr_fun hpm0 p) r
            simp only [Matrix.add_apply, Matrix.zero_apply] at hpr ⊢
            calc polarMat target p r
                = (polarMat target p r + (polarMat (α0 * β0) p r +
                    polarMat ((eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1) +
                      a • (eα1 • q i0 + Lα1) + b • (eβ1 • q i0 + Lβ1)) p r)) +
                  (polarMat (α0 * β0) p r +
                    polarMat ((eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1) +
                      a • (eα1 • q i0 + Lα1) + b • (eβ1 • q i0 + Lβ1)) p r) := by
                    rw [add_assoc, zmod2_add_self, add_zero]
              _ = _ := by rw [hpr, zero_add]
          have htarget_rk : quadRank target ≤ 4 := by
            unfold quadRank; rw [htarget_pm]
            have := matrix_rank_add_le (polarMat (α0 * β0))
              (polarMat ((eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1) + a • (eα1 • q i0 + Lα1) + b • (eβ1 • q i0 + Lβ1)))
            unfold quadRank at hT0_rk hrk; omega
          have htarget_S : target ∈ affineSubmodule 8 ⊔ Submodule.span (ZMod 2) (Set.range F) :=
            Submodule.add_mem _ (Submodule.smul_mem _ e (q_mem_S i0)) (q_mem_S i1)
          have htarget_notV : target ∉ affineSubmodule 8 := by
            intro hV; apply q_not_prev i1; rw [hlt1_eq]
            have heq : q i1 = target + e • q i0 := by
              ext x; simp only [target, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h2 : (2 : ZMod 2) = 0 := rfl
              calc q i1 x = q i1 x + 2 * (e * q i0 x) := by rw [h2, zero_mul, add_zero]
                _ = e * q i0 x + q i1 x + e * q i0 x := by ring
            rw [heq]; exact Submodule.add_mem_sup hV (Submodule.smul_mem _ e (Submodule.mem_span_singleton.mpr ⟨1, one_smul _ _⟩))
          have h8 := ((bent8_mem_S_props hF_quad hF_rk8 htarget_S).2 htarget_notV).1
          omega
        · exact hc11
      -- Now T_1 = (eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1) has an affine factor R_1!
      let T1 : BFun 8 := (eα1 • q i0 + Lα1) * (eβ1 • q i0 + Lβ1)
      have hT1_add_Hk_quad : IsQuad (T1 + H k) := by
        have heq : T1 + H k = q i1 + (∑ r ∈ Finset.univ.erase k, cT i1 r • H r) + (eγ1 • q i0 + Lγ1) := by
          rw [hq1_eq, hc1k, one_smul]; ext x; simp only [T1, Pi.add_apply]
          have h2 : (2 : ZMod 2) = 0 := rfl
          set S1 := (∑ r ∈ Finset.univ.erase k, cT i1 r • H r) x
          calc T1 x + H k x = T1 x + H k x + 2 * (S1 + (eγ1 • q i0 + Lγ1) x) := by rw [h2, zero_mul, add_zero]
            _ = H k x + S1 + T1 x + (eγ1 • q i0 + Lγ1) x + S1 + (eγ1 • q i0 + Lγ1) x := by ring
        rw [heq]
        exact isQuad_add (isQuad_add (hq_quad i1)
          (isQuad_sum _ _ fun r hr => isQuad_smul _ (hother r (Finset.ne_of_mem_erase hr)).1))
          (isQuad_add (isQuad_smul eγ1 (hq_quad i0)) (isQuad_of_isAffine hLγ1))
      have hT1_nq : ¬ IsQuad T1 := by
        intro hqT1; apply hHk_nq
        have heq : H k = (T1 + H k) + T1 := by ext x; simp [Pi.add_apply, add_comm (T1 x), add_assoc, zmod2_add_self]
        rw [heq]; exact isQuad_add hT1_add_Hk_quad hqT1
      rcases mul_factor_elim (q i0) Lα1 Lβ1 eα1 eβ1 with ⟨P1, R1, hP1c, hR1c, hT1_fac⟩
      have hP1q : IsQuad P1 := by
        rcases hP1c with rfl | rfl | rfl
        · exact isQuad_add (hq_quad i0) (isQuad_of_isAffine hLα1)
        · exact isQuad_add (hq_quad i0) (isQuad_of_isAffine hLβ1)
        · exact isQuad_of_isAffine hLα1
      have hR1a : IsAffine R1 := by
        rcases hR1c with rfl | rfl | rfl
        · exact hLα1
        · exact hLβ1
        · exact isAffine_add (isAffine_add hLα1 hLβ1) (isAffine_const 1)
      rcases strict_bias_of_quad_mul_affine_nonquad hP1q hR1a (hT1_fac ▸ hT1_nq) with
        ⟨qstar, hqs_q, hqs_rk, hqs_bias⟩
      have hqs_bias_T1 : (2 : ℤ) ^ 8 < 2 * |biasSum (T1 + qstar)| := by
        simpa only [T1, hT1_fac] using hqs_bias
      -- Base 5 wedges: H_{r ≠ k} (3) + T_0 (1) + qstar (1)!
      have hT0_wm : ∃ ua va : Vec 8, polarMat (α0 * β0) = wedgeMat ua va := by
        rcases hα0 with ⟨c1, u1, h1⟩; rcases hβ0 with ⟨c2, u2, h2⟩
        exact ⟨u1, u2, by
          rw [show α0 * β0 = fun x => (c1 + dotProduct u1 x) * (c2 + dotProduct u2 x) from funext fun x => by simp [h1, h2],
            polarMat_aff_mul]⟩
      rcases hT0_wm with ⟨ua, va, hua⟩
      rcases polarMat_eq_wedgeMat_of_quadRank_le_two hqs_q hqs_rk with ⟨uqs, vqs, hwqs⟩
      let u4 : Fin 4 → Vec 8 := Fin.snoc u3 ua
      let v4 : Fin 4 → Vec 8 := Fin.snoc v3 va
      let u5 : Fin 5 → Vec 8 := Fin.snoc u4 uqs
      let v5 : Fin 5 → Vec 8 := Fin.snoc v4 vqs
      let W5 := Submodule.span (ZMod 2) (Set.range fun t : Fin 5 => wedgeMat (u5 t) (v5 t))
      have hW5_H : ∀ r : Fin 4, r ≠ k → polarMat (H r) ∈ W5 :=
        fun r hr => span_wedge_snoc_le u4 v4 uqs vqs (span_wedge_snoc_le u3 v3 ua va (hu3 r hr))
      have hW5_q0 : polarMat (q i0) ∈ W5 := by
        rw [hq0_eq, hc0k, zero_smul, zero_add, polarMat_add, polarMat_add,
          ((isAffine_iff_isQuad_polarMat_zero γ0).mp hγ0).2, add_zero, hua]
        refine W5.add_mem ?_ (span_wedge_snoc_le u4 v4 uqs vqs (wedge_snoc_last_mem u3 v3 ua va))
        rw [polarMat_sum]
        exact Submodule.sum_mem _ fun r hr => by rw [polarMat_smul]; exact W5.smul_mem _ (hW5_H r (Finset.ne_of_mem_erase hr))
      have hW5_qs : polarMat qstar ∈ W5 := by rw [hwqs]; exact wedge_snoc_last_mem u4 v4 uqs vqs
      -- Add 1 wedge for q i1 via strict_bias_colliding_rank_le_2 on T1 + H k!
      rcases H_decomp k with ⟨αk, βk, hαk, hβk, hHk_dec⟩
      have hsub_k1 : {f : BFun 8 | ∃ i : Fin d, before i ≤ k.val ∧ f = q i} ≤
          {f : BFun 8 | ∃ j : Fin d, j < i1 ∧ f = q j} := by
        rintro _ ⟨i, hi, rfl⟩
        have hi0 : i.val = 0 := by by_contra hne; have := hb_ge1 i (by omega); have := k.isLt; omega
        exact ⟨i, show i.val < 1 by omega, rfl⟩
      have hW5_prev1 : ∀ j : Fin d, j < i1 → polarMat (q j) ∈ W5 := fun j hj => by
        have : j = i0 := Fin.ext (show j.val = 0 by have : j.val < 1 := hj; omega); subst this; exact hW5_q0
      have hαkp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W5 i1 hW5_prev1
        ((sup_le_sup_left (Submodule.span_mono hsub_k1) (affineSubmodule 8)) hαk)
      have hβkp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W5 i1 hW5_prev1
        ((sup_le_sup_left (Submodule.span_mono hsub_k1) (affineSubmodule 8)) hβk)
      have hsum_k : ∀ w : Vec k.val,
          IsQuad (∑ s : Fin k.val, w s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) ∧
          polarMat (∑ s : Fin k.val, w s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) ∈ W5 := by
        intro w
        refine ⟨isQuad_sum Finset.univ _ fun s _ => isQuad_smul (w s)
            (hother ⟨s.val, lt_trans s.isLt k.isLt⟩ (by intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega)).1, ?_⟩
        rw [polarMat_sum]
        exact Submodule.sum_mem _ fun s _ => by
          rw [polarMat_smul]
          exact W5.smul_mem _ (hW5_H ⟨s.val, lt_trans s.isLt k.isLt⟩ (by intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega))
      let PH := (∑ s : Fin k.val, (uvH k).1 s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) + αk
      let QH := (∑ s : Fin k.val, (uvH k).2 s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) + βk
      have hPH : IsQuad PH ∧ polarMat PH ∈ W5 := ⟨isQuad_add (hsum_k _).1 hαkp.1,
        by rw [polarMat_add]; exact W5.add_mem (hsum_k _).2 hαkp.2⟩
      have hQH : IsQuad QH ∧ polarMat QH ∈ W5 := ⟨isQuad_add (hsum_k _).1 hβkp.1,
        by rw [polarMat_add]; exact W5.add_mem (hsum_k _).2 hβkp.2⟩
      have hcol1 : IsQuad (T1 + PH * QH) := hHk_dec ▸ hT1_add_Hk_quad
      rcases strict_bias_colliding_rank_le_2 hqs_q hqs_bias_T1 hPH.1 hQH.1 hcol1 with ⟨a1, b1, hrk1⟩
      rcases polarMat_eq_wedgeMat_of_quadRank_le_two
        (isQuad_add (isQuad_add (isQuad_add hcol1 hqs_q) (isQuad_smul a1 hPH.1)) (isQuad_smul b1 hQH.1)) hrk1 with
        ⟨u1n, v1n, hwm1⟩
      let u6 : Fin 6 → Vec 8 := Fin.snoc u5 u1n
      let v6 : Fin 6 → Vec 8 := Fin.snoc v5 v1n
      let W6 := Submodule.span (ZMod 2) (Set.range fun t : Fin 6 => wedgeMat (u6 t) (v6 t))
      have hW6_q1 : polarMat (q i1) ∈ W6 := by
        let B1 : BFun 8 := (∑ r ∈ Finset.univ.erase k, cT i1 r • H r) + (eγ1 • q i0 + Lγ1) +
          qstar + a1 • PH + b1 • QH
        have hB1_W5 : polarMat B1 ∈ W5 := by
          simp only [B1, polarMat_add, polarMat_smul, polarMat_sum,
            ((isAffine_iff_isQuad_polarMat_zero Lγ1).mp hLγ1).2, add_zero]
          refine W5.add_mem (W5.add_mem (W5.add_mem (W5.add_mem ?_ (W5.smul_mem eγ1 hW5_q0)) hW5_qs)
            (W5.smul_mem a1 hPH.2)) (W5.smul_mem b1 hQH.2)
          exact Submodule.sum_mem _ fun r hr => W5.smul_mem _ (hW5_H r (Finset.ne_of_mem_erase hr))
        have hq1B : q i1 + B1 = (T1 + PH * QH) + qstar + a1 • PH + b1 • QH := by
          rw [hq1_eq, hc1k, one_smul, hHk_dec]; ext x
          simp only [B1, T1, PH, QH, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
          have h2 : (2 : ZMod 2) = 0 := rfl
          set S1 := (∑ r ∈ Finset.univ.erase k, cT i1 r • H r) x
          set P0 := (∑ s : Fin k.val, (uvH k).1 s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) x + αk x
          set Q0 := (∑ s : Fin k.val, (uvH k).2 s • H ⟨s.val, lt_trans s.isLt k.isLt⟩) x + βk x
          calc P0 * Q0 + S1 + (eα1 * q i0 x + Lα1 x) * (eβ1 * q i0 x + Lβ1 x) + (eγ1 * q i0 x + Lγ1 x) +
                (S1 + (eγ1 * q i0 x + Lγ1 x) + qstar x + a1 * P0 + b1 * Q0)
              = (eα1 * q i0 x + Lα1 x) * (eβ1 * q i0 x + Lβ1 x) + P0 * Q0 + qstar x + a1 * P0 + b1 * Q0 +
                2 * (S1 + eγ1 * q i0 x + Lγ1 x) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        exact polarMat_mem_snoc_of_add_wedge u5 v5 u1n v1n hB1_W5 (by rw [hq1B, hwm1])
      -- Inductively flatten q 2 .. q (d - 1) (`d - 2` steps, 1 wedge each → 6 + (d - 2) = d + 4 wedges)!
      suffices ∀ m : ℕ, m ≤ d - 2 →
          ∃ (u v : Fin (6 + m) → Vec 8),
            W6 ≤ Submodule.span (ZMod 2) (Set.range fun t : Fin (6 + m) => wedgeMat (u t) (v t)) ∧
            (∀ i : Fin d, i.val < 2 + m →
              polarMat (q i) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin (6 + m) => wedgeMat (u t) (v t))) by
        rcases this (d - 2) le_rfl with ⟨u, v, _, huv⟩
        exact hfinish (6 + (d - 2)) (by omega) ⟨u, v, fun i => huv i (by omega)⟩
      intro m; induction m with
      | zero =>
          intro _
          refine ⟨u6, v6, le_rfl, fun i hi => ?_⟩
          have hic : i = i0 ∨ i = i1 := by
            rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext h1)
          rcases hic with rfl | rfl
          · exact span_wedge_snoc_le u5 v5 u1n v1n hW5_q0
          · exact hW6_q1
      | succ m ihm =>
          intro hm
          rcases ihm (Nat.le_of_succ_le hm) with ⟨u, v, hW6_le, huv⟩
          let cur : Fin d := ⟨2 + m, by omega⟩
          let W := Submodule.span (ZMod 2) (Set.range fun t : Fin (6 + m) => wedgeMat (u t) (v t))
          have hW_prev : ∀ j : Fin d, j < cur → polarMat (q j) ∈ W := fun j hj => huv j hj
          have hW5_le_W : W5 ≤ W := (span_wedge_snoc_le u5 v5 u1n v1n).trans hW6_le
          rcases hq_simple cur with ⟨αc, βc, γc, hαc, hβc, hγc, hqcur⟩
          have hαcp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W cur hW_prev hαc
          have hβcp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W cur hW_prev hβc
          have hγcp := isQuad_and_polarMat_mem_of_mem_prev hq_quad W cur hW_prev hγc
          let Scc := ∑ r ∈ Finset.univ.erase k, cT cur r • H r
          have hScc : IsQuad Scc ∧ polarMat Scc ∈ W :=
            ⟨isQuad_sum _ _ fun r hr => isQuad_smul _ (hother r (Finset.ne_of_mem_erase hr)).1,
             by rw [polarMat_sum]; exact Submodule.sum_mem _ fun r hr => by
                  rw [polarMat_smul]; exact W.smul_mem _ (hW5_le_W (hW5_H r (Finset.ne_of_mem_erase hr)))⟩
          have hex_w : ∃ (un vn : Vec 8) (B : BFun 8), polarMat B ∈ W ∧ polarMat (q cur + B) = wedgeMat un vn := by
            rcases zmod2_eq_zero_or_one (cT cur k) with hck0 | hck1
            · have hT_eq : αc * βc = q cur + (Scc + γc) := by
                rw [hqcur, hck0, zero_smul, zero_add]; ext x; simp only [Scc, Pi.add_apply]
                have h2 : (2 : ZMod 2) = 0 := rfl
                calc αc x * βc x = αc x * βc x + 2 * (Scc x + γc x) := by rw [h2, zero_mul, add_zero]
                  _ = Scc x + αc x * βc x + γc x + (Scc x + γc x) := by ring
              have hTq : IsQuad (αc * βc) := by rw [hT_eq]; exact isQuad_add (hq_quad cur) (isQuad_add hScc.1 hγcp.1)
              rcases deg2_product_polar_rank_le_2 hαcp.1 hβcp.1 hTq with ⟨ac, bc, hrkc⟩
              rcases polarMat_eq_wedgeMat_of_quadRank_le_two
                (isQuad_add (isQuad_add hTq (isQuad_smul ac hαcp.1)) (isQuad_smul bc hβcp.1)) hrkc with ⟨un, vn, hwm⟩
              refine ⟨un, vn, Scc + γc + ac • αc + bc • βc, ?_, ?_⟩
              · simp only [polarMat_add, polarMat_smul]
                exact W.add_mem (W.add_mem (W.add_mem hScc.2 hγcp.2) (W.smul_mem ac hαcp.2)) (W.smul_mem bc hβcp.2)
              · have heq : q cur + (Scc + γc + ac • αc + bc • βc) = αc * βc + ac • αc + bc • βc := by
                  rw [hT_eq]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
                rw [heq, hwm]
            · -- cT cur k = 1: T1 + αc * βc is quadratic!
              let S1 := ∑ r ∈ Finset.univ.erase k, cT i1 r • H r
              have hS1 : IsQuad S1 ∧ polarMat S1 ∈ W :=
                ⟨isQuad_sum _ _ fun r hr => isQuad_smul _ (hother r (Finset.ne_of_mem_erase hr)).1,
                 by rw [polarMat_sum]; exact Submodule.sum_mem _ fun r hr => by
                      rw [polarMat_smul]; exact W.smul_mem _ (hW5_le_W (hW5_H r (Finset.ne_of_mem_erase hr)))⟩
              have hcolc_eq : T1 + αc * βc = q cur + (q i1 + S1 + Scc + (eγ1 • q i0 + Lγ1) + γc) := by
                rw [hqcur, hq1_eq, hck1, hc1k]
                simp only [one_smul]
                ext x; simp only [T1, S1, Scc, Pi.add_apply, Pi.mul_apply]
                have h2 : (2 : ZMod 2) = 0 := rfl
                set A1 := (∑ r ∈ Finset.univ.erase k, cT i1 r • H r) x
                set Ac := (∑ r ∈ Finset.univ.erase k, cT cur r • H r) x
                calc (eα1 • q i0 + Lα1) x * (eβ1 • q i0 + Lβ1) x + αc x * βc x
                    = (eα1 • q i0 + Lα1) x * (eβ1 • q i0 + Lβ1) x + αc x * βc x +
                      2 * (H k x + A1 + Ac + (eγ1 • q i0 + Lγ1) x + γc x) := by rw [h2, zero_mul, add_zero]
                  _ = H k x + Ac + αc x * βc x + γc x +
                      (H k x + A1 + (eα1 • q i0 + Lα1) x * (eβ1 • q i0 + Lβ1) x + (eγ1 • q i0 + Lγ1) x +
                        A1 + Ac + (eγ1 • q i0 + Lγ1) x + γc x) := by ring
              have hcolc : IsQuad (T1 + αc * βc) := by
                rw [hcolc_eq]
                exact isQuad_add (hq_quad cur) (isQuad_add (isQuad_add (isQuad_add (isQuad_add (hq_quad i1) hS1.1) hScc.1)
                  (isQuad_add (isQuad_smul eγ1 (hq_quad i0)) (isQuad_of_isAffine hLγ1))) hγcp.1)
              rcases strict_bias_colliding_rank_le_2 hqs_q hqs_bias_T1 hαcp.1 hβcp.1 hcolc with ⟨ac, bc, hrkc⟩
              rcases polarMat_eq_wedgeMat_of_quadRank_le_two
                (isQuad_add (isQuad_add (isQuad_add hcolc hqs_q) (isQuad_smul ac hαcp.1)) (isQuad_smul bc hβcp.1)) hrkc with
                ⟨un, vn, hwm⟩
              let Bc : BFun 8 := q i1 + S1 + Scc + (eγ1 • q i0 + Lγ1) + γc + qstar + ac • αc + bc • βc
              refine ⟨un, vn, Bc, ?_, ?_⟩
              · simp only [Bc, polarMat_add, polarMat_smul,
                  ((isAffine_iff_isQuad_polarMat_zero Lγ1).mp hLγ1).2, add_zero]
                exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
                  (hW6_le hW6_q1) hS1.2) hScc.2) (W.smul_mem eγ1 (hW5_le_W hW5_q0))) hγcp.2)
                  (hW5_le_W hW5_qs)) (W.smul_mem ac hαcp.2)) (W.smul_mem bc hβcp.2)
              · have heq : q cur + Bc = (T1 + αc * βc) + qstar + ac • αc + bc • βc := by
                  rw [hcolc_eq]; ext x; simp only [Bc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
                rw [heq, hwm]
          rcases hex_w with ⟨un, vn, B, hB_mem, hwm⟩
          refine ⟨Fin.snoc u un, Fin.snoc v vn, hW6_le.trans (span_wedge_snoc_le u v un vn), fun i hi => ?_⟩
          by_cases hlt : i.val < 2 + m
          · exact span_wedge_snoc_le u v un vn (huv i hlt)
          · have hieq : i = cur := Fin.ext (show i.val = 2 + m by omega)
            subst hieq
            exact polarMat_mem_snoc_of_add_wedge u v un vn hB_mem hwm

/-- **Headline Theorem 1 (Universal Bent Slack-4 Rigidity at `(n = 8, d ≥ 3, m = 4)`):**
For ANY `d ≥ 3` and ANY quadratic Boolean map `F : Fin d → BFun 8` such that every nonzero
linear combination `linComb c F` is bent (`quadRank = 8`), ANY unrestricted arbitrary-depth XOR–AND
circuit `C` computing `F` with `C.mcSize ≤ d + 4` flattens to a depth-1 quadratic circuit of size `d + 4`! -/
theorem bent8_slack4_rigidity {d : ℕ} (hd : 3 ≤ d) {F : Fin d → BFun 8}
    (hF_quad : ∀ j, IsQuad (F j))
    (hF_rk8 : ∀ c : Fin d → ZMod 2, c ≠ 0 → quadRank (linComb c F) = 8)
    (C : MCCircuit 8 d) (hC : C.computes F) (hsize : C.mcSize ≤ d + 4) :
    HasDepth1QMC F (d + 4) := by
  have hF_indep : ∀ c : Fin d → ZMod 2, c ≠ 0 → linComb c F ∉ affineSubmodule 8 := by
    intro c hc haff
    have h0 := ((isAffine_iff_isQuad_polarMat_zero _).mp haff).2
    have hr0 : quadRank (linComb c F) = 0 := by unfold quadRank; rw [h0, (matrix_rank_eq_zero_iff 0).mpr rfl]
    have hr8 := hF_rk8 c hc; omega
  rcases exists_helper_terminal_decomp hF_indep C hC with ⟨D⟩
  have hb0_ge := bent8_before0_ge_3 (by omega) hF_quad hF_rk8 D
  have hb1_ge := bent8_before1_ge_4 (by omega) hF_quad hF_rk8 D
  have hh4 : D.h = 4 := by
    have h1 := D.before_le ⟨1, by omega⟩
    have h2 := D.hg
    omega
  have hpin3_D : D.before ⟨0, by omega⟩ = 3 →
      D.uvH ⟨1, by omega⟩ = (0, 0) ∧ D.uvH ⟨2, by omega⟩ = (0, 0) ∧
      (∀ r : Fin D.h, D.uT ⟨0, by omega⟩ r = 0 ∧ D.vT ⟨0, by omega⟩ r = 0) ∧
      (∀ r : Fin 3, D.cT ⟨0, by omega⟩ ⟨r.val, by omega⟩ = 1) :=
    fun hb3 => bent8_before_eq_3_pin hF_quad hF_rk8 D ⟨0, by omega⟩ hb3
  rcases D with ⟨h, hg, H, q, before, before_le, before_mono, q_mem_S, q_not_prev, span_F_le,
    uvH, H_decomp, cT, uT, vT, cT_zero_ge, uT_zero_ge, vT_zero_ge, q_decomp⟩
  dsimp only at hb0_ge hb1_ge hh4 hpin3_D
  subst hh4
  have hb_ge1 : ∀ i : Fin d, 1 ≤ i.val → before i = 4 := by
    intro i hi
    have hle := before_le i
    have hge : before ⟨1, by omega⟩ ≤ before i := before_mono ⟨1, by omega⟩ i (show 1 ≤ i.val by omega)
    omega
  exact bent8_slack4_rigidity_h4 hd hF_quad hF_rk8 H q before hb0_ge (before_le ⟨0, by omega⟩) hb_ge1
    q_mem_S q_not_prev span_F_le uvH H_decomp cT uT vT cT_zero_ge uT_zero_ge vT_zero_ge q_decomp hpin3_D

/-- **Headline Theorem 1B (Full 16-Gate `B₂` Bent Slack-4 Rigidity at `(n = 8, d ≥ 3, m = 4)`):**
Identical rigidity for arbitrary-depth full 16-gate `B₂` circuits counting all 8 nonlinear gates! -/
theorem bent8_slack4_b2_rigidity {d : ℕ} (hd : 3 ≤ d) {F : Fin d → BFun 8}
    (hF_quad : ∀ j, IsQuad (F j))
    (hF_rk8 : ∀ c : Fin d → ZMod 2, c ≠ 0 → quadRank (linComb c F) = 8)
    (C : B2Circuit 8 d) (hC : C.computes F) (hsize : C.nlCount ≤ d + 4) :
    HasDepth1QMC F (d + 4) := by
  rcases b2Circuit_to_mcCircuit C hC with ⟨C', hsz, hcomp⟩
  exact bent8_slack4_rigidity hd hF_quad hF_rk8 C' hcomp (hsz ▸ hsize)

end RhoFloor.Frontier.Track40Core
