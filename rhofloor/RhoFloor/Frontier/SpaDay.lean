import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Spa Day: Fourier Bias Collapse, Slack-1 Rigidity (`d ≤ 4`), and Exact Unrestricted Boolean Multiplicative Complexity

Independent, pure-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4 formalization using an
elementary Fourier/Weyl-squaring approach (avoiding external exhaustive search, with small
kernel-checked finite `decide` lemmas where noted):

1. **Four Elementary Fourier-Collapse Laws over `𝔽₂`** (using `2 * χ(a*b) = 1 + χ(a) + χ(b) - χ(a+b)`
   and 5-line Weyl-squaring Dickson bias `S(f)^2 * 2^(quadRank f) ≤ 2^(2n)`):
   - `deg2_product_polar_rank_le_2` (`1 < 2`): `IsQuad A → IsQuad B → IsQuad (A*B) → ∃ a b, quadRank (A*B + a•A + b•B) ≤ 2`
     (cf. Yuki Obuchi's explicit product lemma)
   - `mc_deg2_eq_qmc`: every arbitrary-depth all-wire `deg ≤ 2` XOR–AND circuit flattens to a depth-1 quadratic circuit of the same size
     (cf. Yuki Obuchi's Lemma F in `ObuchiYuki/small-open-problems` and `quadratic-mc-gap/PROOF.md §6`)
   - `nested_depth2_polar_rank_le_2` & `nested_depth2_all_variants` (`3/4 < 1`): nested reuse `(α•h + P₂)*(β•h + Q₂) + γ•h`
     landing in `deg ≤ 2` has polar rank `≤ 2` mod `span(P₁,Q₁,P₂,Q₂)`
     (overlapping Yuki Obuchi's rank-one budget results in `ObuchiYuki/math/research/mul5/{small-budget/STRUCTURE.md,rank-one-budget/CLAIMS.md,TRANSFER.md}`)
   - `two_product_sum_polar_rank_le_4` (`1/4` law): `IsQuad (P₁*Q₁ + P₂*Q₂) → ∃ c, quadRank (... + c) ≤ 4`
     (likewise overlapping Yuki Obuchi's rank-one budget / colliding-product results)
   - `aff_mul_quad_strict_bias` & `rank_le_2_product_strict_bias`: every product of an affine and a quadratic,
     or of two rank-`≤ 2` quadratics, admits a quadratic shift `q_*` with strict `> 1/2` bias (`2 * |S(P*Q + q_*)| > 2^n`)
     (paralleling Obuchi's light-representative mechanism)
2. **Quadratic Circuit Rigidity Theorems**:
   - `zero_slack_rigidity`: unrestricted `MC(F) ≤ outDim F` implies `HasDepth1QMC F (outDim F)`
   - `no_rank2_slack1_rigidity`: if `D ⊔ span(F)` has no non-affine element of polar rank `≤ 2`, then
     `MC(F) ≤ outDim F + 1` implies `HasDepth1QMC F (outDim F + 1)` (independent Lean formalization of Obuchi's Lemma R)
   - `slack1_rigidity_d_le_4`: for every `n` and every quadratic Boolean map `F : 𝔽₂^n → 𝔽₂^m` with `outDim F ≤ 4`,
     unrestricted `MC(F) ≤ outDim F + 1` implies `HasDepth1QMC F (outDim F + 1)`
     (implied by Obuchi's 5-AND transfer theorem; sharp in `d` via Obuchi's `d = 5` slack-1 separation `F₅`
      and sharp in slack via Obuchi's `d = 4` slack-2 separation `four-output-gap`)
3. **Exact Unrestricted Boolean Multiplicative Complexity Theorems & Explicit Depth-1 Upper Bounds**:
   - `mc_f2mm2_le_7` & `mc_f2mm2_ge_7`: unrestricted `MC(F2MM₂) = 7`
     (originally settled by Vaibhav Tulsyan, with an existing computer-free hand proof by Yuki Obuchi;
      formalized here via Hyperplane Restriction + `slack1_rigidity_d_le_4` + 5-case parity check + colspace rigidity,
      using small kernel-checked finite `decide` lemmas over `𝔽₂⁴`/`𝔽₂⁵`)
   - `mc_cross3_le_5` & `mc_cross3_ge_5`: unrestricted `MC(Cross₃) = 5` (3D binary cross product `u × v`)
   - `mc_truncMul3_le_5` & `mc_truncMul3_ge_5`: unrestricted `MC(TruncMul₃) = 5` (`𝔽₂[t]/(t³)`)
   - `mc_truncMul4_le_8` & `mc_cycMul4_le_8`: `HasDepth1QMC ... 8` upper bounds for `TruncMul₄` (`𝔽₂[t]/(t⁴)`)
     and `CycMul₄` (`𝔽₂[x]/(x⁴ + 1)`), realized by explicit 8-gate witnesses with separated bilinear operands
     (note that `HasDepth1QMC` itself only enforces depth-1 quadratic structure, not separated bilinear operands)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.SpaDay

open scoped BigOperators Matrix

/-! ## Section 1: Boolean Functions, Derivatives, Quadratic Forms, Polar Matrix & Weyl-Squaring Bias -/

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

/-- The fundamental 2-input Fourier identity in `ℤ`: `2 χ(a b) = 1 + χ(a) + χ(b) - χ(a + b)`. -/
lemma two_mul_chi_mul (a b : ZMod 2) :
    2 * chi (a * b) = 1 + chi a + chi b - chi (a + b) := by
  fin_cases a <;> fin_cases b <;> decide

lemma polarForm_zero_left {n : ℕ} (f : BFun n) (y : Vec n) : polarForm f 0 y = 0 := by
  unfold polarForm
  rw [zero_add]
  calc f y + f 0 + f y + f 0 = (f y + f y) + (f 0 + f 0) := by ring
    _ = 0 + 0 := by rw [zmod2_add_self, zmod2_add_self]
    _ = 0 := zero_add 0

lemma polarForm_zero_right {n : ℕ} (f : BFun n) (x : Vec n) : polarForm f x 0 = 0 := by
  unfold polarForm
  rw [add_zero]
  calc f x + f x + f 0 + f 0 = (f x + f x) + (f 0 + f 0) := by ring
    _ = 0 + 0 := by rw [zmod2_add_self, zmod2_add_self]
    _ = 0 := zero_add 0

lemma polarForm_self {n : ℕ} (f : BFun n) (x : Vec n) : polarForm f x x = 0 := by
  simp only [polarForm, vec_add_self]
  calc f 0 + f x + f x + f 0 = (f 0 + f 0) + (f x + f x) := by ring
    _ = 0 + 0 := by rw [zmod2_add_self, zmod2_add_self]
    _ = 0 := zero_add 0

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
  unfold quadRank
  rw [polarMat_add]
  exact matrix_rank_add_le (polarMat f) (polarMat g)

lemma quadRank_smul_le {n : ℕ} (c : ZMod 2) (f : BFun n) : quadRank (c • f) ≤ quadRank f := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [quadRank, polarMat_zero]
  · simp [quadRank]

lemma isQuad_add {n : ℕ} {f g : BFun n} (hf : IsQuad f) (hg : IsQuad g) : IsQuad (f + g) := by
  intro a b c
  ext x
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
    _ = 0 + 0 := by rw [h1, h2]
    _ = 0 := zero_add 0

lemma isQuad_smul {n : ℕ} (c : ZMod 2) {f : BFun n} (hf : IsQuad f) : IsQuad (c • f) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · rw [zero_smul]; intro a b c'; ext x; simp [f2Deriv]
  · rw [one_smul]; exact hf

lemma isQuad_zero {n : ℕ} : IsQuad (0 : BFun n) := by
  intro a b c; ext x; simp [f2Deriv]

lemma isQuad_const {n : ℕ} (c : ZMod 2) : IsQuad (fun _ : Vec n => c) := by
  intro a b d; ext x; simp [f2Deriv, zmod2_add_self]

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
  rw [this]
  simp only [hz]

lemma isAffine_add {n : ℕ} {f g : BFun n} (hf : IsAffine f) (hg : IsAffine g) : IsAffine (f + g) := by
  rcases hf with ⟨c₁, u₁, h₁⟩; rcases hg with ⟨c₂, u₂, h₂⟩
  refine ⟨c₁ + c₂, u₁ + u₂, fun x => ?_⟩
  simp only [Pi.add_apply, h₁, h₂, add_dotProduct]; ring

lemma isAffine_smul {n : ℕ} (c : ZMod 2) {f : BFun n} (hf : IsAffine f) : IsAffine (c • f) := by
  rcases hf with ⟨c₀, u, h⟩
  refine ⟨c * c₀, c • u, fun x => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, h, smul_dotProduct]; ring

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
  have h := key c₁ c₂ (u₁ i) (u₁ j) (u₂ i) (u₂ j)
  simpa [mul_comm] using h

/-- For `IsQuad f`, `polarForm f` is bi-additive! -/
lemma polarForm_add_left {n : ℕ} {f : BFun n} (hf : IsQuad f) (x y z : Vec n) :
    polarForm f (x + y) z = polarForm f x z + polarForm f y z := by
  have h := congr_fun (hf x y z) 0
  simp only [f2Deriv, Pi.zero_apply, zero_add] at h
  have h2 : (2 : ZMod 2) = 0 := rfl
  have heq : polarForm f (x + y) z + (polarForm f x z + polarForm f y z) =
      (f (x + y + z) + f (x + y) + (f (x + z) + f x) + (f (y + z) + f y + (f z + f 0))) +
      2 * (f z + f 0) := by
    unfold polarForm; ring
  rw [h, h2, zero_mul, add_zero] at heq
  calc polarForm f (x + y) z
      = polarForm f (x + y) z + (polarForm f x z + polarForm f y z) +
          (polarForm f x z + polarForm f y z) := by
          rw [add_assoc, zmod2_add_self, add_zero]
    _ = 0 + (polarForm f x z + polarForm f y z) := by rw [heq]
    _ = polarForm f x z + polarForm f y z := zero_add _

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
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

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

/-- Exact representation of `polarForm f` by `polarMat f` for every `IsQuad f`. -/
lemma polarForm_eq_dotProduct_polarMat {n : ℕ} {f : BFun n} (hf : IsQuad f) (x y : Vec n) :
    polarForm f x y = dotProduct x ((polarMat f).mulVec y) := by
  conv_lhs => rw [vec_eq_sum_single x, vec_eq_sum_single y]
  rw [polarForm_sum_left hf]
  simp_rw [polarForm_sum_right hf, polarForm_smul_left, polarForm_smul_right]
  simp only [dotProduct, Matrix.mulVec, polarMat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `f` is affine iff `IsQuad f` and `polarMat f = 0`. -/
lemma isAffine_iff_isQuad_polarMat_zero {n : ℕ} (f : BFun n) :
    IsAffine f ↔ IsQuad f ∧ polarMat f = 0 := by
  constructor
  · rintro hf
    refine ⟨isQuad_of_isAffine hf, ?_⟩
    rcases hf with ⟨c, u, h⟩
    ext i j
    simp only [polarMat, polarForm, h, dotProduct_add, dotProduct_zero, Matrix.zero_apply]
    calc c + (u ⬝ᵥ Pi.single i 1 + u ⬝ᵥ Pi.single j 1) + (c + u ⬝ᵥ Pi.single i 1) +
        (c + u ⬝ᵥ Pi.single j 1) + (c + 0)
        = (c + c) + (c + c) + (u ⬝ᵥ Pi.single i 1 + u ⬝ᵥ Pi.single i 1) +
          (u ⬝ᵥ Pi.single j 1 + u ⬝ᵥ Pi.single j 1) := by ring
      _ = 0 := by simp [zmod2_add_self]
  · rintro ⟨hf, hM⟩
    refine ⟨f 0, fun i => f (Pi.single i 1) + f 0, fun x => ?_⟩
    have hadd : ∀ y z : Vec n, f (y + z) + f 0 = (f y + f 0) + (f z + f 0) := by
      intro y z
      have h0 : polarForm f y z = 0 := by
        rw [polarForm_eq_dotProduct_polarMat hf, hM, Matrix.zero_mulVec, dotProduct_zero]
      have : f (y + z) + f 0 + ((f y + f 0) + (f z + f 0)) = polarForm f y z + (f 0 + f 0) := by
        unfold polarForm; ring
      rw [h0, zmod2_add_self, zero_add] at this
      calc f (y + z) + f 0 = (f (y + z) + f 0 + ((f y + f 0) + (f z + f 0))) +
            ((f y + f 0) + (f z + f 0)) := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (f y + f 0) + (f z + f 0) := by rw [this, zero_add]
    have hsum : ∀ (s : Finset (Fin n)) (v : Fin n → Vec n),
        f (∑ i ∈ s, v i) + f 0 = ∑ i ∈ s, (f (v i) + f 0) := by
      intro s v
      classical
      induction s using Finset.induction_on with
      | empty => simp [zmod2_add_self]
      | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
    have hx := hsum Finset.univ (fun i => x i • Pi.single i (1 : ZMod 2))
    rw [← vec_eq_sum_single x] at hx
    have hterm : ∀ i : Fin n, f (x i • Pi.single i 1) + f 0 = (f (Pi.single i 1) + f 0) * x i := by
      intro i
      rcases zmod2_eq_zero_or_one (x i) with h0 | h1
      · simp [h0, zmod2_add_self]
      · simp [h1]
    simp_rw [hterm] at hx
    calc f x = (f x + f 0) + f 0 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = (∑ i : Fin n, (f (Pi.single i 1) + f 0) * x i) + f 0 := by rw [hx]
      _ = f 0 + dotProduct (fun i => f (Pi.single i 1) + f 0) x := by rw [add_comm]; rfl

lemma matrix_rank_eq_zero_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    M.rank = 0 ↔ M = 0 := by
  constructor
  · intro hr
    have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
    ext i j
    have hmem : M.mulVec (Pi.single j 1) ∈ LinearMap.range M.mulVecLin :=
      LinearMap.mem_range_self _ (Pi.single j 1)
    rw [hbot, Submodule.mem_bot] at hmem
    have := congr_fun hmem i
    simpa [Matrix.mulVec_single] using this
  · rintro rfl; simp [Matrix.rank]

lemma quadRank_eq_zero_iff {n : ℕ} {f : BFun n} (hf : IsQuad f) :
    quadRank f = 0 ↔ IsAffine f := by
  rw [isAffine_iff_isQuad_polarMat_zero, quadRank, matrix_rank_eq_zero_iff]
  exact ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩

/-- **Alternating Schur-Complement Peeling Lemma**:
Every nonzero alternating matrix `M` over `𝔽₂` splits off a rank-2 wedge `wedgeMat u v`
leaving an alternating matrix `M' = M + wedgeMat u v` with `M.rank = M'.rank + 2`! -/
lemma alternating_peel {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdiag : ∀ i, M i i = 0) (hsym : Mᵀ = M) (hne : M ≠ 0) :
    ∃ (u v : Vec n),
      let M' := M + wedgeMat u v
      (∀ i, M' i i = 0) ∧ M'ᵀ = M' ∧ M.rank = M'.rank + 2 := by
  have hex : ∃ i j : Fin n, M i j = 1 := by
    by_contra h
    push Not at h
    apply hne
    ext i j
    rcases zmod2_eq_zero_or_one (M i j) with h0 | h1
    · exact h0
    · exact (h i j h1).elim
  rcases hex with ⟨i₀, j₀, hij⟩
  have hji : M j₀ i₀ = 1 := by
    have := congr_fun (congr_fun hsym i₀) j₀
    simpa [Matrix.transpose_apply, hij] using this
  let u : Vec n := M.mulVec (Pi.single i₀ 1)
  let v : Vec n := M.mulVec (Pi.single j₀ 1)
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro a
    simp only [Matrix.add_apply, wedgeMat, hdiag a, zero_add]
    rw [mul_comm (v a) (u a)]
    exact zmod2_add_self _
  · ext a b
    simp only [Matrix.transpose_apply, Matrix.add_apply, wedgeMat]
    have hs : M b a = M a b := congr_fun (congr_fun hsym a) b
    rw [hs]; ring
  · -- Show range M = range M' ⊔ span{u, v} with trivial intersection and finrank span{u,v} = 2!
    set M' := M + wedgeMat u v
    have hu_def : ∀ a, u a = M a i₀ := fun a => by simp [u, Matrix.mulVec_single]
    have hv_def : ∀ a, v a = M a j₀ := fun a => by simp [v, Matrix.mulVec_single]
    have hu_i : u i₀ = 0 := by rw [hu_def, hdiag]
    have hu_j : u j₀ = 1 := by rw [hu_def, hji]
    have hv_i : v i₀ = 1 := by rw [hv_def, hij]
    have hv_j : v j₀ = 0 := by rw [hv_def, hdiag]
    have hM'_mul : ∀ x : Vec n, M'.mulVec x = M.mulVec x + (dotProduct v x) • u + (dotProduct u x) • v := by
      intro x; ext a
      simp only [M', Matrix.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, wedgeMat]
      calc (∑ b : Fin n, (M a b + (u a * v b + v a * u b)) * x b)
          = (∑ b : Fin n, M a b * x b) + (∑ b : Fin n, (u a * v b + v a * u b) * x b) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = (∑ b : Fin n, M a b * x b) + (∑ b : Fin n, v b * x b) * u a + (∑ b : Fin n, u b * x b) * v a := by
              rw [add_assoc]
              congr 1
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => by ring
    have hM'_i : ∀ x : Vec n, (M'.mulVec x) i₀ = 0 := by
      intro x
      rw [hM'_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_i, hv_i, mul_zero, add_zero, mul_one]
      have hdot : dotProduct u x = (M.mulVec x) i₀ := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hu_def, show M b i₀ = M i₀ b from congr_fun (congr_fun hsym i₀) b]
      rw [hdot, zmod2_add_self]
    have hM'_j : ∀ x : Vec n, (M'.mulVec x) j₀ = 0 := by
      intro x
      rw [hM'_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu_j, hv_j, mul_zero, add_zero, mul_one]
      have hdot : dotProduct v x = (M.mulVec x) j₀ := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hv_def, show M b j₀ = M j₀ b from congr_fun (congr_fun hsym j₀) b]
      rw [hdot, zmod2_add_self]
    -- Set S = span {u, v}
    let S : Submodule (ZMod 2) (Vec n) := Submodule.span (ZMod 2) {u, v}
    have hrange_eq : LinearMap.range M.mulVecLin = LinearMap.range M'.mulVecLin ⊔ S := by
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        have hy : M.mulVec x = M'.mulVec x + ((dotProduct v x) • u + (dotProduct u x) • v) := by
          rw [hM'_mul]
          have h1 : ∀ a b : Vec n, a + b + b = a := fun a b => by
            rw [add_assoc, vec_add_self, add_zero]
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
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
          exact (hM'_mul x).symm
        · rw [Submodule.span_le]
          rintro y (rfl | rfl)
          · exact ⟨Pi.single i₀ 1, rfl⟩
          · exact ⟨Pi.single j₀ 1, rfl⟩
    have hdisj : LinearMap.range M'.mulVecLin ⊓ S = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨x, rfl⟩, hyS⟩
      change M'.mulVec x ∈ Submodule.span (ZMod 2) {u, v} at hyS
      rw [Submodule.mem_span_pair] at hyS
      rcases hyS with ⟨a, b, hab⟩
      have hi : a * u i₀ + b * v i₀ = 0 := by
        have := congr_fun hab i₀
        simpa [hM'_i x] using this
      have hj : a * u j₀ + b * v j₀ = 0 := by
        have := congr_fun hab j₀
        simpa [hM'_j x] using this
      rw [hu_i, hv_i, mul_zero, zero_add, mul_one] at hi
      rw [hu_j, hv_j, mul_one, mul_zero, add_zero] at hj
      rw [Submodule.mem_bot]
      change M'.mulVec x = 0
      rw [← hab, hj, hi, zero_smul, zero_smul, add_zero]
    have hfinS : Module.finrank (ZMod 2) S = 2 := by
      have hli : LinearIndependent (ZMod 2) ![u, v] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hi := congr_fun hc i₀
        have hj := congr_fun hc j₀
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

/-- Every alternating matrix over `𝔽₂` has even rank! -/
lemma alternating_rank_even {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdiag : ∀ i, M i i = 0) (hsym : Mᵀ = M) : Even M.rank := by
  -- Strong induction on k = M.rank
  suffices ∀ k : ℕ, ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
      M.rank = k → (∀ i, M i i = 0) → Mᵀ = M → Even k from
    this M.rank M rfl hdiag hsym
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M hMk hd hs
    by_cases h0 : M = 0
    · rw [← hMk, h0, (matrix_rank_eq_zero_iff 0).mpr rfl]; exact ⟨0, rfl⟩
    · rcases alternating_peel M hd hs h0 with ⟨u, v, hd', hs', hrk⟩
      have hlt : (M + wedgeMat u v).rank < k := by omega
      have hev := ih _ hlt (M + wedgeMat u v) rfl hd' hs'
      rcases hev with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

lemma quadRank_even {n : ℕ} (f : BFun n) : Even (quadRank f) :=
  alternating_rank_even (polarMat f) (polarMat_diag f) (polarMat_transpose f)

lemma quadRank_le_two_of_lt_four {n : ℕ} {f : BFun n} (h : quadRank f < 4) : quadRank f ≤ 2 := by
  rcases quadRank_even f with ⟨m, hm⟩; omega

lemma quadRank_le_four_of_lt_six {n : ℕ} {f : BFun n} (h : quadRank f < 6) : quadRank f ≤ 4 := by
  rcases quadRank_even f with ⟨m, hm⟩; omega

/-- Every quadratic `f` with `quadRank f ≤ 2` is a single product of two affine forms plus an affine form! -/
lemma exists_aff_mul_of_quadRank_le_two {n : ℕ} {f : BFun n} (hf : IsQuad f) (hr : quadRank f ≤ 2) :
    ∃ (u v : Vec n) (g : BFun n), IsAffine g ∧ ∀ x, f x = (dotProduct u x) * (dotProduct v x) + g x := by
  by_cases h0 : polarMat f = 0
  · refine ⟨0, 0, f, (isAffine_iff_isQuad_polarMat_zero f).mpr ⟨hf, h0⟩, fun x => by simp⟩
  · rcases alternating_peel (polarMat f) (polarMat_diag f) (polarMat_transpose f) h0 with ⟨u, v, _, _, hrk⟩
    have hrk0 : (polarMat f + wedgeMat u v).rank = 0 := by unfold quadRank at hr; omega
    have hM : polarMat f + wedgeMat u v = 0 := (matrix_rank_eq_zero_iff _).mp hrk0
    let p : BFun n := fun x => dotProduct u x * dotProduct v x
    have hp : IsQuad p := isAffine_mul_isQuad ⟨0, u, fun x => by simp⟩ ⟨0, v, fun x => by simp⟩
    have hMp : polarMat p = wedgeMat u v := by
      have := polarMat_aff_mul (0 : ZMod 2) 0 u v
      simpa [p] using this
    have hg_mat : polarMat (f + p) = 0 := by rw [polarMat_add, hMp, hM]
    have hg_aff : IsAffine (f + p) :=
      (isAffine_iff_isQuad_polarMat_zero (f + p)).mpr ⟨isQuad_add hf hp, hg_mat⟩
    refine ⟨u, v, f + p, hg_aff, fun x => ?_⟩
    simp only [Pi.add_apply, p]
    calc f x = f x + (u ⬝ᵥ x * v ⬝ᵥ x + u ⬝ᵥ x * v ⬝ᵥ x) := by rw [zmod2_add_self, add_zero]
      _ = u ⬝ᵥ x * v ⬝ᵥ x + (f x + u ⬝ᵥ x * v ⬝ᵥ x) := by ring

/-- Every quadratic `f` with `quadRank f ≤ 4` is a sum of at most two rank-2 products plus affine! -/
lemma exists_two_aff_mul_of_quadRank_le_four {n : ℕ} {f : BFun n} (hf : IsQuad f) (hr : quadRank f ≤ 4) :
    ∃ (u₁ v₁ u₂ v₂ : Vec n) (g : BFun n), IsAffine g ∧
      ∀ x, f x = dotProduct u₁ x * dotProduct v₁ x + dotProduct u₂ x * dotProduct v₂ x + g x := by
  by_cases h0 : polarMat f = 0
  · refine ⟨0, 0, 0, 0, f, (isAffine_iff_isQuad_polarMat_zero f).mpr ⟨hf, h0⟩, fun x => by simp⟩
  · rcases alternating_peel (polarMat f) (polarMat_diag f) (polarMat_transpose f) h0 with ⟨u₁, v₁, _, _, hrk⟩
    let p₁ : BFun n := fun x => dotProduct u₁ x * dotProduct v₁ x
    have hp₁ : IsQuad p₁ := isAffine_mul_isQuad ⟨0, u₁, fun x => by simp⟩ ⟨0, v₁, fun x => by simp⟩
    have hMp₁ : polarMat p₁ = wedgeMat u₁ v₁ := by
      simpa [p₁] using polarMat_aff_mul (0 : ZMod 2) 0 u₁ v₁
    have hrem_rk : quadRank (f + p₁) ≤ 2 := by
      unfold quadRank at hr ⊢
      rw [polarMat_add, hMp₁]; omega
    rcases exists_aff_mul_of_quadRank_le_two (isQuad_add hf hp₁) hrem_rk with ⟨u₂, v₂, g, hg, hfg⟩
    refine ⟨u₁, v₁, u₂, v₂, g, hg, fun x => ?_⟩
    have hx := hfg x
    simp only [Pi.add_apply, p₁] at hx
    calc f x = (f x + u₁ ⬝ᵥ x * v₁ ⬝ᵥ x) + u₁ ⬝ᵥ x * v₁ ⬝ᵥ x := by
            rw [add_assoc, zmod2_add_self, add_zero]
      _ = (u₂ ⬝ᵥ x * v₂ ⬝ᵥ x + g x) + u₁ ⬝ᵥ x * v₁ ⬝ᵥ x := by rw [hx]
      _ = u₁ ⬝ᵥ x * v₁ ⬝ᵥ x + u₂ ⬝ᵥ x * v₂ ⬝ᵥ x + g x := by ring

/-- Character orthogonality over `𝔽₂^n`: `∑_x χ(u ⬝ᵥ x) = 2^n` if `u = 0` else `0`. -/
lemma sum_chi_dotProduct' {n : ℕ} (u : Vec n) :
    (∑ x : Vec n, chi (dotProduct u x)) = if u = 0 then (2 : ℤ) ^ n else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [chi_zero, Fintype.card_pi, ZMod.card]
  · simp only [hu, ↓reduceIte]
    have hne : ∃ i : Fin n, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    rcases hne with ⟨i, hi⟩
    have hui : u i = 1 := by
      rcases zmod2_eq_zero_or_one (u i) with h0 | h1
      · exact (hi h0).elim
      · exact h1
    let e : Vec n ≃ Vec n := Equiv.addRight (Pi.single i (1 : ZMod 2))
    have hshift : (∑ x : Vec n, chi (dotProduct u x)) =
        ∑ x : Vec n, chi (dotProduct u (x + Pi.single i 1)) :=
      (Equiv.sum_comp e (fun x => chi (dotProduct u x))).symm
    have hneg : ∑ x : Vec n, chi (dotProduct u (x + Pi.single i 1)) =
        -(∑ x : Vec n, chi (dotProduct u x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dotProduct_add, dotProduct_single, mul_one, hui, chi_add, chi_one]
      ring
    linarith

/-- **5-Line Weyl-Squaring Dickson Bias Bound**:
For every quadratic `f : 𝔽₂^n → 𝔽₂`, `biasSum f ^ 2 * 2^(quadRank f) ≤ 2^(2*n)`. -/
theorem biasSum_sq_mul_two_pow_quadRank_le {n : ℕ} {f : BFun n} (hf : IsQuad f) :
    biasSum f ^ 2 * (2 : ℤ) ^ (quadRank f) ≤ (2 : ℤ) ^ (2 * n) := by
  classical
  set M := polarMat f
  have hsq : biasSum f ^ 2 =
      ∑ a : Vec n, ∑ x : Vec n, chi (f (x + a) + f x) := by
    rw [sq, biasSum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← chi_add]
    rw [Finset.sum_comm]
    -- LHS is ∑ y, ∑ x, chi (f x + f y); RHS is ∑ a, ∑ x, chi (f (x + a) + f x).
    -- Swap LHS back first so outer is x, inner is y!
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a x => chi (f (x + a) + f x))]
    refine Finset.sum_congr rfl fun x _ => ?_
    let e : Vec n ≃ Vec n := Equiv.addLeft x
    rw [← Equiv.sum_comp e (fun y => chi (f x + f y))]
    refine Finset.sum_congr rfl fun a _ => by
      simp [e, add_comm]
  have hinner : ∀ a : Vec n,
      (∑ x : Vec n, chi (f (x + a) + f x)) =
        if M.mulVec a = 0 then chi (f a + f 0) * (2 : ℤ) ^ n else 0 := by
    intro a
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
  rw [hsq]
  simp_rw [hinner]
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
      rw [Fintype.card_subtype]
      congr 1; ext a; simp [LinearMap.mem_ker]
    rw [h2, hcard] at h1
    exact h1
  have hker_card : Fintype.card (LinearMap.ker M.mulVecLin) =
      2 ^ (Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin)) := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M.mulVecLin)
    simpa [ZMod.card] using this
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

lemma four_mul_abs_biasSum_le_of_quadRank_ge_four {n : ℕ} {f : BFun n}
    (hf : IsQuad f) (hr : 4 ≤ quadRank f) :
    4 * |biasSum f| ≤ (2 : ℤ) ^ n := by
  have hsq := biasSum_sq_mul_two_pow_quadRank_le hf
  have h16 : (16 : ℤ) ≤ (2 : ℤ) ^ (quadRank f) := by
    calc (16 : ℤ) = (2 : ℤ) ^ 4 := by norm_num
      _ ≤ (2 : ℤ) ^ (quadRank f) := by exact_mod_cast Nat.pow_le_pow_right (by omega) hr
  have hsq_nonneg : (0 : ℤ) ≤ biasSum f ^ 2 := sq_nonneg _
  have hbound : (4 * |biasSum f|) ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 := by
    calc (4 * |biasSum f|) ^ 2 = biasSum f ^ 2 * 16 := by rw [mul_pow, sq_abs]; ring
      _ ≤ biasSum f ^ 2 * (2 : ℤ) ^ (quadRank f) := mul_le_mul_of_nonneg_left h16 hsq_nonneg
      _ ≤ (2 : ℤ) ^ (2 * n) := hsq
      _ = ((2 : ℤ) ^ n) ^ 2 := by rw [sq, ← pow_add, two_mul]
  have hpos1 : (0 : ℤ) ≤ 4 * |biasSum f| := by positivity
  have hpos2 : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
  nlinarith

lemma eight_mul_abs_biasSum_le_of_quadRank_ge_six {n : ℕ} {f : BFun n}
    (hf : IsQuad f) (hr : 6 ≤ quadRank f) :
    8 * |biasSum f| ≤ (2 : ℤ) ^ n := by
  have hsq := biasSum_sq_mul_two_pow_quadRank_le hf
  have h64 : (64 : ℤ) ≤ (2 : ℤ) ^ (quadRank f) := by
    calc (64 : ℤ) = (2 : ℤ) ^ 6 := by norm_num
      _ ≤ (2 : ℤ) ^ (quadRank f) := by exact_mod_cast Nat.pow_le_pow_right (by omega) hr
  have hsq_nonneg : (0 : ℤ) ≤ biasSum f ^ 2 := sq_nonneg _
  have hbound : (8 * |biasSum f|) ^ 2 ≤ ((2 : ℤ) ^ n) ^ 2 := by
    calc (8 * |biasSum f|) ^ 2 = biasSum f ^ 2 * 64 := by rw [mul_pow, sq_abs]; ring
      _ ≤ biasSum f ^ 2 * (2 : ℤ) ^ (quadRank f) := mul_le_mul_of_nonneg_left h64 hsq_nonneg
      _ ≤ (2 : ℤ) ^ (2 * n) := hsq
      _ = ((2 : ℤ) ^ n) ^ 2 := by rw [sq, ← pow_add, two_mul]
  have hpos1 : (0 : ℤ) ≤ 8 * |biasSum f| := by positivity
  have hpos2 : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
  nlinarith

/-- **3-Line Parseval Unbalanced Shift Lemma**:
Every Boolean function `f : 𝔽₂^n → 𝔽₂` has an affine shift `c + u ⬝ᵥ x` with strictly positive bias! -/
lemma exists_affine_biasSum_pos {n : ℕ} (f : BFun n) :
    ∃ (c : ZMod 2) (u : Vec n), 0 < biasSum (fun x => f x + c + dotProduct u x) := by
  have hparseval : (∑ u : Vec n, biasSum (fun x => f x + dotProduct u x) ^ 2) = (2 : ℤ) ^ (2 * n) := by
    have hterm : ∀ u : Vec n, biasSum (fun x => f x + dotProduct u x) ^ 2 =
        ∑ x : Vec n, ∑ y : Vec n, chi (f x + f y) * chi (dotProduct u (x + y)) := by
      intro u
      rw [sq, biasSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [dotProduct_add, chi_add, chi_add, chi_add, chi_add]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans (∑ x : Vec n, ∑ y : Vec n, chi (f x + f y) * ∑ u : Vec n, chi (dotProduct (x + y) u))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [dotProduct_comm]
    · simp_rw [sum_chi_dotProduct']
      trans (∑ x : Vec n, (2 : ℤ) ^ n)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp [vec_add_self, zmod2_add_self, chi_zero]
        · intro y _ hy
          have hne : x + y ≠ 0 := by
            intro h
            apply hy
            calc y = (x + y) + x := by rw [add_comm x y, add_assoc, vec_add_self, add_zero]
              _ = x := by rw [h, zero_add]
          simp [hne]
        · intro h; exact (h (Finset.mem_univ x)).elim
      · simp [Fintype.card_pi, ZMod.card, ← pow_add, two_mul]
  have hpos : (0 : ℤ) < ∑ u : Vec n, biasSum (fun x => f x + dotProduct u x) ^ 2 := by
    rw [hparseval]; positivity
  obtain ⟨u, _, hu⟩ : ∃ u ∈ (Finset.univ : Finset (Vec n)),
      0 < biasSum (fun x => f x + dotProduct u x) ^ 2 := by
    by_contra h
    push Not at h
    have hle : (∑ u : Vec n, biasSum (fun x => f x + dotProduct u x) ^ 2) ≤ 0 :=
      Finset.sum_nonpos (fun u hu => h u hu)
    linarith
  have hne : biasSum (fun x => f x + dotProduct u x) ≠ 0 := by
    intro h0; rw [h0] at hu; norm_num at hu
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨1, u, ?_⟩
    have hflip : biasSum (fun x => f x + 1 + dotProduct u x) = -biasSum (fun x => f x + dotProduct u x) := by
      unfold biasSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      change chi (f x + 1 + dotProduct u x) = -chi (f x + dotProduct u x)
      have : f x + 1 + dotProduct u x = (f x + dotProduct u x) + 1 := by ring
      rw [this, chi_add, chi_one]; ring
    linarith
  · refine ⟨0, u, ?_⟩
    simpa [add_zero] using hgt

/-! ## Section 2: The Four Universal Fourier-Collapse Theorems -/

/-- **Theorem 1 (Degree-`≤ 2` Product Closure — the `1 < 2` Fourier Law):**
If `A`, `B`, and `A * B` are all quadratic, then one of `A*B + a•A + b•B` has `quadRank ≤ 2`. -/
theorem deg2_product_polar_rank_le_2 {n : ℕ} {A B : BFun n}
    (hA : IsQuad A) (hB : IsQuad B) (hAB : IsQuad (A * B)) :
    ∃ a b : ZMod 2, quadRank (A * B + a • A + b • B) ≤ 2 := by
  suffices ∃ a b : ZMod 2, quadRank (A * B + a • A + b • B) < 4 by
    rcases this with ⟨a, b, h⟩; exact ⟨a, b, quadRank_le_two_of_lt_four h⟩
  by_contra hall
  push Not at hall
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
    calc 2 * (2 : ℤ) ^ n = ∑ _x : Vec n, (2 : ℤ) := by
            simp [Fintype.card_pi, ZMod.card, mul_comm]
      _ = ∑ x : Vec n, (chi ((A * B) x) + chi ((A * B + A) x) + chi ((A * B + B) x) -
            chi ((A * B + A + B) x)) := Finset.sum_congr rfl fun x _ => by
            simpa [Pi.mul_apply, Pi.add_apply] using hpt (A x) (B x)
      _ = biasSum (A * B) + biasSum (A * B + A) + biasSum (A * B + B) - biasSum (A * B + A + B) := by
            simp only [biasSum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  linarith [le_abs_self (biasSum (A * B)), le_abs_self (biasSum (A * B + A)),
            le_abs_self (biasSum (A * B + B)), neg_le_abs (biasSum (A * B + A + B))]

/-- **Theorem 2 (Nested Depth-2 Collapse — the `3/4 < 1` Fourier Law):**
If `P₁, Q₁, P₂, Q₂` are quadratic, `h = P₁ * Q₁`, and `g = (h + P₂) * Q₂` is quadratic, then
some `g + c₁•P₁ + c₂•Q₁ + c₃•P₂ + c₄•Q₂` has `quadRank ≤ 2`. -/
theorem nested_depth2_polar_rank_le_2 {n : ℕ} {P₁ Q₁ P₂ Q₂ : BFun n}
    (hP₁ : IsQuad P₁) (hQ₁ : IsQuad Q₁) (hP₂ : IsQuad P₂) (hQ₂ : IsQuad Q₂)
    (hg : IsQuad ((P₁ * Q₁ + P₂) * Q₂)) :
    ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      quadRank ((P₁ * Q₁ + P₂) * Q₂ + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) ≤ 2 := by
  suffices ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      quadRank ((P₁ * Q₁ + P₂) * Q₂ + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) < 4 by
    rcases this with ⟨c₁, c₂, c₃, c₄, h⟩; exact ⟨c₁, c₂, c₃, c₄, quadRank_le_two_of_lt_four h⟩
  set g := (P₁ * Q₁ + P₂) * Q₂
  by_contra hall
  push Not at hall
  have hterm : ∀ c₁ c₂ c₃ c₄ : ZMod 2,
      4 * |biasSum (g + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂)| ≤ (2 : ℤ) ^ n := by
    intro c₁ c₂ c₃ c₄
    have hq : IsQuad (g + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) :=
      isQuad_add (isQuad_add (isQuad_add (isQuad_add hg (isQuad_smul c₁ hP₁))
        (isQuad_smul c₂ hQ₁)) (isQuad_smul c₃ hP₂)) (isQuad_smul c₄ hQ₂)
    exact four_mul_abs_biasSum_le_of_quadRank_ge_four hq (hall c₁ c₂ c₃ c₄)
  have hpt : ∀ (p1 q1 p2 q2 : ZMod 2),
      let gv := (p1 * q1 + p2) * q2
      (4 : ℤ) = 2 * chi gv + 2 * chi (gv + q2)
        + chi (gv + p2) + chi (gv + p1 + p2) + chi (gv + q1 + p2) - chi (gv + p1 + q1 + p2)
        - chi (gv + p2 + q2) - chi (gv + p1 + p2 + q2) - chi (gv + q1 + p2 + q2)
        + chi (gv + p1 + q1 + p2 + q2) := by
    intro p1 q1 p2 q2
    set gv := (p1 * q1 + p2) * q2
    have h1 := two_mul_chi_mul (p1 * q1 + p2) q2
    have h2 := two_mul_chi_mul p1 q1
    have hsq : chi gv * chi gv = 1 := chi_sq gv
    have hstep : 4 * chi gv = 2 + 2 * chi q2 +
        (chi p2 - chi (p2 + q2)) * (1 + chi p1 + chi q1 - chi (p1 + q1)) := by
      have h1' : 4 * chi gv = 2 + 2 * chi q2 + 2 * chi (p1 * q1 + p2) - 2 * chi (p1 * q1 + p2 + q2) := by
        change 4 * chi ((p1 * q1 + p2) * q2) = _
        linarith
      rw [h1', chi_add (p1 * q1) p2, chi_add (p1 * q1 + p2) q2, chi_add (p1 * q1) p2, chi_add p2 q2]
      calc 2 + 2 * chi q2 + 2 * (chi (p1 * q1) * chi p2) - 2 * (chi (p1 * q1) * chi p2 * chi q2)
          = 2 + 2 * chi q2 + (chi p2 - chi p2 * chi q2) * (2 * chi (p1 * q1)) := by ring
        _ = 2 + 2 * chi q2 + (chi p2 - chi p2 * chi q2) * (1 + chi p1 + chi q1 - chi (p1 + q1)) := by rw [h2]
    have hmul := congr_arg (fun t => chi gv * t) hstep
    have hL : chi gv * (4 * chi gv) = 4 := by
      calc chi gv * (4 * chi gv) = 4 * (chi gv * chi gv) := by ring
        _ = 4 := by rw [hsq, mul_one]
    rw [hL] at hmul
    rw [hmul]
    simp only [chi_add]
    ring
  have hsum : 4 * (2 : ℤ) ^ n =
      2 * biasSum g + 2 * biasSum (g + Q₂) +
      biasSum (g + P₂) + biasSum (g + P₁ + P₂) + biasSum (g + Q₁ + P₂) -
      biasSum (g + P₁ + Q₁ + P₂) - biasSum (g + P₂ + Q₂) -
      biasSum (g + P₁ + P₂ + Q₂) - biasSum (g + Q₁ + P₂ + Q₂) +
      biasSum (g + P₁ + Q₁ + P₂ + Q₂) := by
    calc 4 * (2 : ℤ) ^ n = ∑ _x : Vec n, (4 : ℤ) := by
            simp [Fintype.card_pi, ZMod.card, mul_comm]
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

/-- **Theorem 2B (All 4 nested depth-2 reuse variants in one clean lemma):**
For any `α, β ∈ 𝔽₂` with `(α, β) ≠ (0, 0)` and `γ ∈ 𝔽₂`, if `g := (α•h + P₂) * (β•h + Q₂) + γ•h`
is quadratic (where `h = P₁ * Q₁`), then `g` has `quadRank ≤ 2` modulo `span(P₁, Q₁, P₂, Q₂)`! -/
theorem nested_depth2_all_variants {n : ℕ} {P₁ Q₁ P₂ Q₂ : BFun n}
    (hP₁ : IsQuad P₁) (hQ₁ : IsQuad Q₁) (hP₂ : IsQuad P₂) (hQ₂ : IsQuad Q₂)
    (α β γ : ZMod 2) (hne : α ≠ 0 ∨ β ≠ 0)
    (hg : IsQuad ((α • (P₁ * Q₁) + P₂) * (β • (P₁ * Q₁) + Q₂) + γ • (P₁ * Q₁))) :
    ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      quadRank (((α • (P₁ * Q₁) + P₂) * (β • (P₁ * Q₁) + Q₂) + γ • (P₁ * Q₁)) +
        c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) ≤ 2 := by
  set h := P₁ * Q₁
  -- Reduce every (α, β) ≠ (0, 0) and γ to (h + P) * Q + (something in span(P₂, Q₂))!
  -- Specifically:
  -- (1, 0, 0): (h + P₂) * Q₂
  -- (1, 0, 1): (h + P₂) * Q₂ + h = (h + P₂) * (Q₂ + 1) + P₂
  -- (0, 1, γ): swap P₂, Q₂!
  -- (1, 1, 0): (h + P₂) * (h + Q₂) = (h + P₂) * (1 + P₂ + Q₂)
  -- (1, 1, 1): (h + P₂) * (h + Q₂) + h = (h + P₂) * (P₂ + Q₂) + P₂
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
      have hQ1 : IsQuad (Q + (fun _ => 1)) := isQuad_add hQ (isQuad_const 1)
      have hq' : IsQuad ((h + P) * (Q + (fun _ => 1))) := by
        have := isQuad_add hq hP
        rw [hid, add_assoc, bfun_add_self, add_zero] at this
        exact this
      rcases nested_depth2_polar_rank_le_2 hP₁ hQ₁ hP hQ1 hq' with ⟨c₁, c₂, c₃, c₄, hr⟩
      refine ⟨c₁, c₂, c₃ + 1, c₄, ?_⟩
      -- Adding constant c₄ • 1 does not change polarMat!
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
          have hP' : P x + (c₃ + 1) * P x = c₃ * P x := by
            have h2 : (2 : ZMod 2) = 0 := rfl
            calc P x + (c₃ + 1) * P x = c₃ * P x + 2 * P x := by ring
              _ = c₃ * P x := by rw [h2, zero_mul, add_zero]
          calc g' x + P x + c₁ * P₁ x + c₂ * Q₁ x + (c₃ + 1) * P x + c₄ * Q x + c₄ * 1
              = g' x + c₁ * P₁ x + c₂ * Q₁ x + (P x + (c₃ + 1) * P x) + c₄ * (Q x + 1) := by ring
            _ = _ := by rw [hP']
        rw [← heq, polarMat_add _ (c₄ • fun _ : Vec n => (1 : ZMod 2)), hconst, add_zero]
      unfold quadRank at hr ⊢
      rw [hpm]; exact hr
  rcases zmod2_eq_zero_or_one α with rfl | rfl
  · rcases zmod2_eq_zero_or_one β with rfl | rfl
    · simp at hne
    · have hcomm : ((0 : ZMod 2) • h + P₂) * ((1 : ZMod 2) • h + Q₂) + γ • h = (h + Q₂) * P₂ + γ • h := by
        ext x; simp [mul_comm]
      rw [hcomm] at hg ⊢
      rcases reduce_10 Q₂ P₂ hQ₂ hP₂ γ hg with ⟨c₁, c₂, c₃, c₄, hr⟩
      refine ⟨c₁, c₂, c₄, c₃, ?_⟩
      have heq : (h + Q₂) * P₂ + γ • h + c₁ • P₁ + c₂ • Q₁ + c₄ • P₂ + c₃ • Q₂ =
          (h + Q₂) * P₂ + γ • h + c₁ • P₁ + c₂ • Q₁ + c₃ • Q₂ + c₄ • P₂ := by abel
      rw [heq]; exact hr
  · rcases zmod2_eq_zero_or_one β with rfl | rfl
    · simpa using reduce_10 P₂ Q₂ hP₂ hQ₂ γ (by simpa using hg)
    · -- (1, 1): (h + P₂) * (h + Q₂) = (h + P₂) * (1 + P₂ + Q₂)
      have hid : ((1 : ZMod 2) • h + P₂) * ((1 : ZMod 2) • h + Q₂) =
          (h + P₂) * ((fun _ => 1) + P₂ + Q₂) := by
        ext x; simp only [Pi.add_apply, Pi.mul_apply, one_smul]
        have : ∀ a b c : ZMod 2, (a + b) * (a + c) = (a + b) * (1 + b + c) := by
          intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
        exact this (h x) (P₂ x) (Q₂ x)
      rw [hid] at hg ⊢
      have hQ' : IsQuad ((fun _ => 1) + P₂ + Q₂) := isQuad_add (isQuad_add (isQuad_const 1) hP₂) hQ₂
      rcases reduce_10 P₂ ((fun _ => 1) + P₂ + Q₂) hP₂ hQ' γ hg with ⟨c₁, c₂, c₃, c₄, hr⟩
      refine ⟨c₁, c₂, c₃ + c₄, c₄, ?_⟩
      set g' := (h + P₂) * ((fun _ => 1) + P₂ + Q₂) + γ • h
      have hpm : polarMat (g' + c₁ • P₁ + c₂ • Q₁ + (c₃ + c₄) • P₂ + c₄ • Q₂) =
          polarMat (g' + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • ((fun _ => 1) + P₂ + Q₂)) := by
        have hconst : polarMat (c₄ • (fun _ : Vec n => (1 : ZMod 2))) = 0 :=
          ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_smul c₄ (isAffine_const 1))).2
        have heq : (g' + c₁ • P₁ + c₂ • Q₁ + (c₃ + c₄) • P₂ + c₄ • Q₂) + c₄ • (fun _ : Vec n => (1 : ZMod 2)) =
            g' + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • ((fun _ => 1) + P₂ + Q₂) := by
          ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [← heq, polarMat_add _ (c₄ • fun _ : Vec n => (1 : ZMod 2)), hconst, add_zero]
      unfold quadRank at hr ⊢
      rw [hpm]; exact hr

/-- **Theorem 3 (Two-Product Sum Polar-Rank Law — the `1/4` Fourier Law):**
If `P₁, Q₁, P₂, Q₂` and `R = P₁*Q₁ + P₂*Q₂` are quadratic, then some
`R + c₁•P₁ + c₂•Q₁ + c₃•P₂ + c₄•Q₂` has `quadRank ≤ 4`. -/
theorem two_product_sum_polar_rank_le_4 {n : ℕ} {P₁ Q₁ P₂ Q₂ : BFun n}
    (hP₁ : IsQuad P₁) (hQ₁ : IsQuad Q₁) (hP₂ : IsQuad P₂) (hQ₂ : IsQuad Q₂)
    (hR : IsQuad (P₁ * Q₁ + P₂ * Q₂)) :
    ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      quadRank (P₁ * Q₁ + P₂ * Q₂ + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) ≤ 4 := by
  suffices ∃ c₁ c₂ c₃ c₄ : ZMod 2,
      quadRank (P₁ * Q₁ + P₂ * Q₂ + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) < 6 by
    rcases this with ⟨c₁, c₂, c₃, c₄, h⟩; exact ⟨c₁, c₂, c₃, c₄, quadRank_le_four_of_lt_six h⟩
  set R := P₁ * Q₁ + P₂ * Q₂
  by_contra hall
  push Not at hall
  have hterm : ∀ c₁ c₂ c₃ c₄ : ZMod 2,
      8 * |biasSum (R + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂)| ≤ (2 : ℤ) ^ n := by
    intro c₁ c₂ c₃ c₄
    have hq : IsQuad (R + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) :=
      isQuad_add (isQuad_add (isQuad_add (isQuad_add hR (isQuad_smul c₁ hP₁))
        (isQuad_smul c₂ hQ₁)) (isQuad_smul c₃ hP₂)) (isQuad_smul c₄ hQ₂)
    exact eight_mul_abs_biasSum_le_of_quadRank_ge_six hq (hall c₁ c₂ c₃ c₄)
  let sgn : ZMod 2 → ZMod 2 → ℤ := fun a b => if a = 1 ∧ b = 1 then -1 else 1
  have h1pair : ∀ p q : ZMod 2,
      2 * chi (p * q) = ∑ a : ZMod 2, ∑ b : ZMod 2, sgn a b * chi (a * p + b * q) := by
    intro p q; fin_cases p <;> fin_cases q <;> decide
  have hpt : ∀ (p1 q1 p2 q2 : ZMod 2),
      (4 : ℤ) = ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
        sgn c₁ c₂ * sgn c₃ c₄ * chi (p1 * q1 + p2 * q2 + c₁ * p1 + c₂ * q1 + c₃ * p2 + c₄ * q2) := by
    intro p1 q1 p2 q2
    have hmul : (2 * chi (p1 * q1)) * (2 * chi (p2 * q2)) =
        (∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, sgn c₁ c₂ * chi (c₁ * p1 + c₂ * q1)) *
        (∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2, sgn c₃ c₄ * chi (c₃ * p2 + c₄ * q2)) := by
      rw [h1pair p1 q1, h1pair p2 q2]
    have hL : chi (p1 * q1 + p2 * q2) * ((2 * chi (p1 * q1)) * (2 * chi (p2 * q2))) = 4 := by
      rw [chi_add]
      calc chi (p1 * q1) * chi (p2 * q2) * (2 * chi (p1 * q1) * (2 * chi (p2 * q2)))
          = 4 * (chi (p1 * q1) * chi (p1 * q1)) * (chi (p2 * q2) * chi (p2 * q2)) := by ring
        _ = 4 := by rw [chi_sq, chi_sq]; ring
    rw [← hL, hmul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₃ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₄ _ => ?_
    simp only [chi_add]; ring
  have hsum : 4 * (2 : ℤ) ^ n =
      ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
        sgn c₁ c₂ * sgn c₃ c₄ * biasSum (R + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) := by
    calc 4 * (2 : ℤ) ^ n = ∑ _x : Vec n, (4 : ℤ) := by
            simp [Fintype.card_pi, ZMod.card, mul_comm]
      _ = ∑ x : Vec n, ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
            sgn c₁ c₂ * sgn c₃ c₄ *
              chi ((R + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂) x) :=
          Finset.sum_congr rfl fun x _ => by
            simpa [R, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] using
              hpt (P₁ x) (Q₁ x) (P₂ x) (Q₂ x)
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₃ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₄ _ => ?_
          rw [← Finset.mul_sum]; rfl
  have hle : 8 * (4 * (2 : ℤ) ^ n) ≤ 16 * (2 : ℤ) ^ n := by
    rw [hsum, Finset.mul_sum]
    calc (∑ c₁ : ZMod 2, 8 * ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
            sgn c₁ c₂ * sgn c₃ c₄ * biasSum (R + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂))
        = ∑ c₁ : ZMod 2, ∑ c₂ : ZMod 2, ∑ c₃ : ZMod 2, ∑ c₄ : ZMod 2,
            8 * (sgn c₁ c₂ * sgn c₃ c₄ * biasSum (R + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂)) := by
            simp_rw [Finset.mul_sum]
      _ ≤ ∑ _c₁ : ZMod 2, ∑ _c₂ : ZMod 2, ∑ _c₃ : ZMod 2, ∑ _c₄ : ZMod 2, (2 : ℤ) ^ n := by
            refine Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ =>
              Finset.sum_le_sum fun c₃ _ => Finset.sum_le_sum fun c₄ _ => ?_
            have hs : sgn c₁ c₂ * sgn c₃ c₄ = 1 ∨ sgn c₁ c₂ * sgn c₃ c₄ = -1 := by
              fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃ <;> fin_cases c₄ <;> decide
            have hb := hterm c₁ c₂ c₃ c₄
            rcases hs with h1 | hm1
            · rw [h1, one_mul]; linarith [le_abs_self (biasSum (R + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂))]
            · rw [hm1, neg_one_mul]; linarith [neg_le_abs (biasSum (R + c₁ • P₁ + c₂ • Q₁ + c₃ • P₂ + c₄ • Q₂))]
      _ = 16 * (2 : ℤ) ^ n := by simp [ZMod.card]; ring
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  linarith

/-- **Lemma 2 (Strict `> 1/2` Quadratic Bias Forces Rank-`≤ 2` on ALL Colliding Factorizations):** -/
theorem strict_bias_colliding_rank_le_2 {n : ℕ} {h qstar P Q : BFun n}
    (hqstar : IsQuad qstar) (hbias : (2 : ℤ) ^ n < 2 * |biasSum (h + qstar)|)
    (hP : IsQuad P) (hQ : IsQuad Q) (hcoll : IsQuad (P * Q + h)) :
    ∃ a b : ZMod 2, quadRank (P * Q + h + qstar + a • P + b • Q) ≤ 2 := by
  suffices ∃ a b : ZMod 2, quadRank (P * Q + h + qstar + a • P + b • Q) < 4 by
    rcases this with ⟨a, b, hk⟩; exact ⟨a, b, quadRank_le_two_of_lt_four hk⟩
  set q := P * Q + h
  by_contra hall
  push Not at hall
  have h00 := four_mul_abs_biasSum_le_of_quadRank_ge_four
    (isQuad_add hcoll hqstar) (by simpa [q] using hall 0 0)
  have h10 := four_mul_abs_biasSum_le_of_quadRank_ge_four
    (isQuad_add (isQuad_add hcoll hqstar) hP) (by simpa [q] using hall 1 0)
  have h01 := four_mul_abs_biasSum_le_of_quadRank_ge_four
    (isQuad_add (isQuad_add hcoll hqstar) hQ) (by simpa [q] using hall 0 1)
  have h11 := four_mul_abs_biasSum_le_of_quadRank_ge_four
    (isQuad_add (isQuad_add (isQuad_add hcoll hqstar) hP) hQ) (by simpa [q] using hall 1 1)
  have hid : 2 * biasSum (h + qstar) =
      biasSum (q + qstar) + biasSum (q + qstar + P) + biasSum (q + qstar + Q) -
      biasSum (q + qstar + P + Q) := by
    have hpt : ∀ x : Vec n, 2 * chi ((h + qstar) x) =
        chi ((q + qstar) x) + chi ((q + qstar + P) x) + chi ((q + qstar + Q) x) -
        chi ((q + qstar + P + Q) x) := by
      intro x
      have hhq : (h + qstar) x = (q + qstar) x + P x * Q x := by
        simp only [q, Pi.add_apply, Pi.mul_apply]
        calc h x + qstar x = (P x * Q x + P x * Q x) + (h x + qstar x) := by
                rw [zmod2_add_self, zero_add]
          _ = P x * Q x + h x + qstar x + P x * Q x := by ring
      rw [hhq, chi_add]
      have h2 := two_mul_chi_mul (P x) (Q x)
      have hmul := congr_arg (fun t => chi ((q + qstar) x) * t) h2
      have hL : chi ((q + qstar) x) * (2 * chi (P x * Q x)) =
          2 * (chi ((q + qstar) x) * chi (P x * Q x)) := by ring
      rw [hL] at hmul
      rw [hmul]
      simp only [Pi.add_apply, chi_add]; ring
    calc 2 * biasSum (h + qstar) = ∑ x : Vec n, 2 * chi ((h + qstar) x) := by
            rw [biasSum, Finset.mul_sum]
      _ = ∑ x : Vec n, (chi ((q + qstar) x) + chi ((q + qstar + P) x) + chi ((q + qstar + Q) x) -
            chi ((q + qstar + P + Q) x)) := Finset.sum_congr rfl fun x _ => hpt x
      _ = _ := by simp only [biasSum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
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
      _ ≤ |biasSum (q + qstar)| + |biasSum (q + qstar + P)| + |biasSum (q + qstar + Q)| +
            |biasSum (q + qstar + P + Q)| := by
            linarith [abs_add_le (biasSum (q + qstar)) (biasSum (q + qstar + P))]
  linarith

/-! ## Section 3: Strict `> 1/2` Quadratic Bias for Every Product of Two Rank-`≤ 2` Quadratics -/

/-- Cardinality of an affine halfspace `{x : c + u ⬝ᵥ x = 1}` when `u ≠ 0` is `2^(n-1)`,
stated division-free as `2 * card = 2^n`. -/
lemma two_mul_card_affine_halfspace {n : ℕ} (c : ZMod 2) {u : Vec n} (hu : u ≠ 0) :
    2 * ((Finset.univ.filter fun x : Vec n => c + dotProduct u x = 1).card : ℤ) = (2 : ℤ) ^ n := by
  have hsum : biasSum (fun x => c + dotProduct u x) = 0 := by
    unfold biasSum
    simp_rw [chi_add]
    rw [← Finset.mul_sum, sum_chi_dotProduct']; simp [hu]
  have hsplit : biasSum (fun x => c + dotProduct u x) =
      (2 : ℤ) ^ n - 2 * ((Finset.univ.filter fun x : Vec n => c + dotProduct u x = 1).card : ℤ) := by
    have hpt : ∀ x : Vec n, chi (c + dotProduct u x) =
        1 - if c + dotProduct u x = 1 then (2 : ℤ) else 0 := by
      intro x
      rcases zmod2_eq_zero_or_one (c + dotProduct u x) with h0 | h1
      · simp [h0, chi_zero]
      · simp [h1, chi_one]
    unfold biasSum
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp [Fintype.card_pi, ZMod.card]
    ring
  linarith

/-- **Halfspace Parseval Helper**: For any nonconstant affine `L(x) = c + u ⬝ᵥ x` (`u ≠ 0`) and
any Boolean function `f`, there exists an affine `m` such that `2 * biasSum (L * (f + m)) > 2^n`! -/
lemma exists_affine_strict_bias_on_halfspace {n : ℕ} (c : ZMod 2) {u : Vec n} (hu : u ≠ 0)
    (f : BFun n) :
    ∃ m : BFun n, IsAffine m ∧
      (2 : ℤ) ^ n < 2 * biasSum ((fun x => c + dotProduct u x) * (f + m)) := by
  classical
  let L : BFun n := fun x => c + dotProduct u x
  let H : Finset (Vec n) := Finset.univ.filter fun x => L x = 1
  have hH_card : 2 * (H.card : ℤ) = (2 : ℤ) ^ n := two_mul_card_affine_halfspace c hu
  have hH_pos : (0 : ℤ) < (H.card : ℤ) := by
    have : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    linarith
  -- Parseval on H: ∑_{v : Vec n} (∑_{x ∈ H} χ(f x + v ⬝ᵥ x))^2 = |H| * 2^n > 0!
  have hparseval : (∑ v : Vec n, (∑ x ∈ H, chi (f x + dotProduct v x)) ^ 2) =
      (H.card : ℤ) * (2 : ℤ) ^ n := by
    have hterm : ∀ v : Vec n, (∑ x ∈ H, chi (f x + dotProduct v x)) ^ 2 =
        ∑ x ∈ H, ∑ y ∈ H, chi (f x + f y) * chi (dotProduct (x + y) v) := by
      intro v
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [dotProduct_comm (x + y) v, dotProduct_add, chi_add, chi_add, chi_add, chi_add]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans (∑ x ∈ H, ∑ y ∈ H, chi (f x + f y) * ∑ v : Vec n, chi (dotProduct (x + y) v))
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    · simp_rw [sum_chi_dotProduct']
      trans (∑ _x ∈ H, (2 : ℤ) ^ n)
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.sum_eq_single x]
        · simp [vec_add_self, zmod2_add_self, chi_zero]
        · intro y _ hy
          have hne : x + y ≠ 0 := by
            intro h
            apply hy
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
  have hv_ne : (∑ x ∈ H, chi (f x + dotProduct v x)) ≠ 0 := by
    intro h0; rw [h0] at hv; norm_num at hv
  -- Choose constant d ∈ {0, 1} making the sum on H strictly positive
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
    · refine ⟨0, ?_⟩
      simpa using hgt
  rcases hpos_m with ⟨d, hd⟩
  let m : BFun n := fun x => d + dotProduct v x
  refine ⟨m, ⟨d, v, fun _ => rfl⟩, ?_⟩
  -- Split biasSum (L * (f + m)) into L = 1 (H) and L = 0 (Hᶜ)
  have hsplit : biasSum (L * (f + m)) =
      (∑ x ∈ H, chi (f x + m x)) + (∑ x ∈ Finset.univ.filter (fun x => ¬ L x = 1), (1 : ℤ)) := by
    unfold biasSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Vec n => L x = 1)]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hLx : L x = 1 := (Finset.mem_filter.mp hx).2
      simp [Pi.mul_apply, Pi.add_apply, hLx]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hLx : L x ≠ 1 := (Finset.mem_filter.mp hx).2
      have hL0 : L x = 0 := by rcases zmod2_eq_zero_or_one (L x) with h0 | h1; exact h0; exact (hLx h1).elim
      simp [Pi.mul_apply, hL0, chi_zero]
  have hcomp_card : ((Finset.univ.filter fun x : Vec n => ¬ L x = 1).card : ℤ) + (H.card : ℤ) =
      (2 : ℤ) ^ n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Vec n)))
      (p := fun x => L x = 1)
    have htot : (Finset.univ : Finset (Vec n)).card = 2 ^ n := by simp [Fintype.card_pi, ZMod.card]
    have hnat : (Finset.univ.filter fun x : Vec n => ¬ L x = 1).card + H.card = 2 ^ n := by
      dsimp [H]; omega
    exact_mod_cast hnat
  have hcomp_sum : (∑ _x ∈ Finset.univ.filter (fun x : Vec n => ¬ L x = 1), (1 : ℤ)) =
      ((Finset.univ.filter fun x : Vec n => ¬ L x = 1).card : ℤ) := by
    simp
  rw [hsplit, hcomp_sum]
  linarith

/-- Count of points where `(u ⬝ᵥ x) * (v ⬝ᵥ x) = 1` when `u ≠ 0, v ≠ 0, u ≠ v` is `2^(n-2)`,
stated division-free as `4 * card = 2^n`. -/
lemma four_mul_card_wedge_one {n : ℕ} {u v : Vec n} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    4 * ((Finset.univ.filter fun x : Vec n => dotProduct u x * dotProduct v x = 1).card : ℤ) =
      (2 : ℤ) ^ n := by
  have huv' : u + v ≠ 0 := by
    intro h; apply huv; ext i
    have hi := congr_fun h i; simp only [Pi.add_apply, Pi.zero_apply] at hi
    calc u i = (u i + v i) + v i := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = v i := by rw [hi, zero_add]
  -- Wait: use exact character sum 2 * biasSum(u·x * v·x) = 2^n + 0 + 0 - 0 = 2^n!
  have hbias : 2 * biasSum (fun x => dotProduct u x * dotProduct v x) = (2 : ℤ) ^ n := by
    have hpt : ∀ x : Vec n, 2 * chi (dotProduct u x * dotProduct v x) =
        1 + chi (dotProduct u x) + chi (dotProduct v x) - chi (dotProduct (u + v) x) := by
      intro x; rw [add_dotProduct]; exact two_mul_chi_mul _ _
    calc 2 * biasSum (fun x => dotProduct u x * dotProduct v x)
        = ∑ x : Vec n, 2 * chi (dotProduct u x * dotProduct v x) := by rw [biasSum, Finset.mul_sum]
      _ = ∑ x : Vec n, (1 + chi (dotProduct u x) + chi (dotProduct v x) - chi (dotProduct (u + v) x)) :=
          Finset.sum_congr rfl fun x _ => hpt x
      _ = (2 : ℤ) ^ n + (∑ x : Vec n, chi (dotProduct u x)) + (∑ x : Vec n, chi (dotProduct v x)) -
          (∑ x : Vec n, chi (dotProduct (u + v) x)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin]
          push_cast; rfl
      _ = (2 : ℤ) ^ n := by
          rw [sum_chi_dotProduct', sum_chi_dotProduct', sum_chi_dotProduct']
          simp [hu, hv, huv']
  have hwt : biasSum (fun x => dotProduct u x * dotProduct v x) =
      (2 : ℤ) ^ n - 2 * ((Finset.univ.filter fun x : Vec n => dotProduct u x * dotProduct v x = 1).card : ℤ) := by
    have hpt : ∀ x : Vec n, chi (dotProduct u x * dotProduct v x) =
        1 - if dotProduct u x * dotProduct v x = 1 then (2 : ℤ) else 0 := by
      intro x
      rcases zmod2_eq_zero_or_one (dotProduct u x * dotProduct v x) with h0 | h1
      · simp [h0, chi_zero]
      · simp [h1, chi_one]
    unfold biasSum
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp [Fintype.card_pi, ZMod.card]; ring
  linarith

/-- **Elementary Linear Algebra Lemma over `𝔽₂` (Disjointness of Two Codim-2 Flats):**
If `{u₁⬝ᵥx = 1, v₁⬝ᵥx = 1}` and `{u₂⬝ᵥx = 1, v₂⬝ᵥx = 1}` are disjoint (where `u₁,v₁,u₂,v₂` are
nonzero and `u₁ ≠ v₁`, `u₂ ≠ v₂`), then one of the four vectors equals the sum of the opposite pair! -/
lemma disjoint_two_flats_linear_dep {n : ℕ} {u₁ v₁ u₂ v₂ : Vec n}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (_huv₁ : u₁ ≠ v₁)
    (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0) (_huv₂ : u₂ ≠ v₂)
    (hdisj : ∀ x : Vec n, ¬ (dotProduct u₁ x * dotProduct v₁ x = 1 ∧ dotProduct u₂ x * dotProduct v₂ x = 1)) :
    u₂ = u₁ + v₁ ∨ v₂ = u₁ + v₁ ∨ u₁ = u₂ + v₂ ∨ v₁ = u₂ + v₂ := by
  -- Consider the linear map Φ : Vec n → (Fin 4 → ZMod 2), x ↦ (u₁⬝ᵥx, v₁⬝ᵥx, u₂⬝ᵥx, v₂⬝ᵥx).
  -- By hdisj, the target vector t = (1, 1, 1, 1) is NOT in LinearMap.range Φ!
  let Φ : Vec n →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun x => ![dotProduct u₁ x, dotProduct v₁ x, dotProduct u₂ x, dotProduct v₂ x]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
  let t : Fin 4 → ZMod 2 := ![1, 1, 1, 1]
  have ht : t ∉ LinearMap.range Φ := by
    rintro ⟨x, hx⟩
    apply hdisj x
    have h0 : dotProduct u₁ x = 1 := by simpa [Φ, t] using congr_fun hx 0
    have h1 : dotProduct v₁ x = 1 := by simpa [Φ, t] using congr_fun hx 1
    have h2 : dotProduct u₂ x = 1 := by simpa [Φ, t] using congr_fun hx 2
    have h3 : dotProduct v₂ x = 1 := by simpa [Φ, t] using congr_fun hx 3
    simp [h0, h1, h2, h3]
  -- Since t ∉ range Φ, there is a dual linear functional w : Fin 4 → ZMod 2 vanishing on range Φ with w ⬝ᵥ t = 1!
  -- Even simpler: over finite F_2^4, prove directly via character orthogonality on `range Φ`:
  -- ∑_{w : Fin 4 → ZMod 2, ∀ x, w ⬝ᵥ Φ x = 0} χ(w ⬝ᵥ t) = 0? No:
  -- Compute ∑_{w : Fin 4 → ZMod 2} χ(w ⬝ᵥ t) * (∑_{x : Vec n} χ(w ⬝ᵥ Φ x)) = ∑_x (∑_w χ(w ⬝ᵥ (t + Φ x))) = 0 (since t ≠ Φ x)!
  -- While the w = 0 term is +2^n! So there MUST exist some w with ∑_x χ(w ⬝ᵥ Φ x) ≠ 0 AND χ(w ⬝ᵥ t) = -1!
  have hzero : (∑ w : Fin 4 → ZMod 2, chi (dotProduct w t) * ∑ x : Vec n, chi (dotProduct w (Φ x))) = 0 := by
    trans (∑ x : Vec n, ∑ w : Fin 4 → ZMod 2, chi (dotProduct (t + Φ x) w))
    · trans (∑ w : Fin 4 → ZMod 2, ∑ x : Vec n, chi (dotProduct w t) * chi (dotProduct w (Φ x)))
      · refine Finset.sum_congr rfl fun w _ => Finset.mul_sum _ _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
        rw [dotProduct_comm (t + Φ x) w, dotProduct_add, chi_add]
    · refine Finset.sum_eq_zero fun x _ => ?_
      rw [sum_chi_dotProduct']
      have hne : t + Φ x ≠ 0 := by
        intro h
        apply ht
        refine ⟨x, ?_⟩
        ext i
        have hi := congr_fun h i; simp only [Pi.add_apply, Pi.zero_apply] at hi
        calc Φ x i = (t i + Φ x i) + t i := by rw [add_comm (t i), add_assoc, zmod2_add_self, add_zero]
          _ = t i := by rw [hi, zero_add]
      simp [hne]
  -- Wait: for every w, w ⬝ᵥ Φ x = (w 0 • u₁ + w 1 • v₁ + w 2 • u₂ + w 3 • v₂) ⬝ᵥ x!
  have hlin : ∀ (w : Fin 4 → ZMod 2) (x : Vec n),
      dotProduct w (Φ x) = dotProduct (w 0 • u₁ + w 1 • v₁ + w 2 • u₂ + w 3 • v₂) x := by
    intro w x
    have h0 : Φ x 0 = dotProduct u₁ x := rfl
    have h1 : Φ x 1 = dotProduct v₁ x := rfl
    have h2 : Φ x 2 = dotProduct u₂ x := rfl
    have h3 : Φ x 3 = dotProduct v₂ x := rfl
    rw [dotProduct, Fin.sum_univ_four, h0, h1, h2, h3]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hex_w : ∃ w : Fin 4 → ZMod 2,
      w 0 • u₁ + w 1 • v₁ + w 2 • u₂ + w 3 • v₂ = 0 ∧ dotProduct w t = 1 := by
    by_contra hall
    push Not at hall
    -- Then every term in hzero is ≥ 0, and the w = 0 term is 2^n > 0!
    have hnonneg : ∀ w : Fin 4 → ZMod 2,
        0 ≤ chi (dotProduct w t) * ∑ x : Vec n, chi (dotProduct w (Φ x)) := by
      intro w
      simp_rw [hlin w, sum_chi_dotProduct']
      split_ifs with h0
      · have hwt0 : dotProduct w t = 0 := by
          rcases zmod2_eq_zero_or_one (dotProduct w t) with h | h1
          · exact h
          · exact (hall w h0 h1).elim
        rw [hwt0, chi_zero, one_mul]; positivity
      · simp
    have hw0_pos : (0 : ℤ) < chi (dotProduct (0 : Fin 4 → ZMod 2) t) *
        ∑ x : Vec n, chi (dotProduct (0 : Fin 4 → ZMod 2) (Φ x)) := by
      simp [chi_zero, Fintype.card_pi, ZMod.card]
    have hpos : (0 : ℤ) < ∑ w : Fin 4 → ZMod 2,
        chi (dotProduct w t) * ∑ x : Vec n, chi (dotProduct w (Φ x)) :=
      Finset.sum_pos' (fun w _ => hnonneg w) ⟨0, Finset.mem_univ 0, hw0_pos⟩
    linarith
  rcases hex_w with ⟨w, hdep, hodd⟩
  -- Enumerate all 16 vectors w : Fin 4 → ZMod 2! Those with w ⬝ᵥ t = 1 have weight 1 or 3!
  have hw0 := zmod2_eq_zero_or_one (w 0)
  have hw1 := zmod2_eq_zero_or_one (w 1)
  have hw2 := zmod2_eq_zero_or_one (w 2)
  have hw3 := zmod2_eq_zero_or_one (w 3)
  have hodd' : w 0 + w 1 + w 2 + w 3 = 1 := by
    simpa [dotProduct, t, Fin.sum_univ_four] using hodd
  have add_cancel : ∀ a b : Vec n, a + b = 0 → a = b := fun a b hab => by
    calc a = (a + b) + b := by rw [add_assoc, vec_add_self, add_zero]
      _ = b := by rw [hab, zero_add]
  rcases hw0 with h0 | h0 <;> rcases hw1 with h1 | h1 <;>
    rcases hw2 with h2 | h2 <;> rcases hw3 with h3 | h3
  -- 16 cases; 8 violate hodd', 4 violate nonzero u_i/v_i, 4 give the 4 disjuncts!
  all_goals simp only [h0, h1, h2, h3, zero_smul, one_smul, zero_add, add_zero] at hdep hodd'
  · exact absurd hodd' (by decide)
  · exact absurd hdep hv₂
  · exact absurd hdep hu₂
  · exact absurd hodd' (by decide)
  · exact absurd hdep hv₁
  · exact absurd hodd' (by decide)
  · exact absurd hodd' (by decide)
  · right; right; right; exact add_cancel _ _ (by simpa [add_assoc] using hdep)
  · exact absurd hdep hu₁
  · exact absurd hodd' (by decide)
  · exact absurd hodd' (by decide)
  · right; right; left; exact add_cancel _ _ (by simpa [add_assoc] using hdep)
  · exact absurd hodd' (by decide)
  · right; left; exact (add_cancel _ _ hdep).symm
  · left; exact (add_cancel _ _ hdep).symm
  · exact absurd hodd' (by decide)

/-- Helper for affine × arbitrary quadratic: strict `> 1/2` quadratic bias with no rank assumption on `R`. -/
lemma aff_mul_quad_strict_bias {n : ℕ} {L R : BFun n} (hL : IsAffine L) (hR : IsQuad R) :
    ∃ qstar : BFun n, IsQuad qstar ∧ (2 : ℤ) ^ n < 2 * |biasSum (L * R + qstar)| := by
  rcases hL with ⟨c, u, hLu⟩
  by_cases hu : u = 0
  · have hLR : IsQuad (L * R) := by
      have hEq : L * R = c • R := by ext x; simp [Pi.mul_apply, hLu x, hu]
      rw [hEq]; exact isQuad_smul c hR
    refine ⟨L * R, hLR, ?_⟩
    rw [bfun_add_self]
    have hb : biasSum (0 : BFun n) = (2 : ℤ) ^ n := by
      simp [biasSum, chi_zero, Fintype.card_pi, ZMod.card]
    rw [hb, abs_of_nonneg (by positivity)]
    have : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
    linarith
  · rcases exists_affine_strict_bias_on_halfspace c hu R with ⟨m, hm, hbias⟩
    have hLeq : L = fun x => c + dotProduct u x := funext hLu
    have hqm : IsQuad (L * m) := isAffine_mul_isQuad ⟨c, u, hLu⟩ hm
    refine ⟨L * m, hqm, ?_⟩
    have hrew : L * R + L * m = (fun x => c + dotProduct u x) * (R + m) := by
      ext x; simp only [Pi.add_apply, Pi.mul_apply, hLeq]; ring
    rw [hrew]
    linarith [le_abs_self (biasSum ((fun x => c + dotProduct u x) * (R + m)))]

/-- **Theorem 4 (Universal Strict `> 1/2` Quadratic Bias for Products of Rank-`≤ 2` Quadratics):**
For EVERY `P, Q : BFun n` with `IsQuad P, IsQuad Q, quadRank P ≤ 2, quadRank Q ≤ 2`, there exists
a quadratic `q_*` such that `2 * |biasSum (P * Q + q_*)| > 2^n`! -/
theorem rank_le_2_product_strict_bias {n : ℕ} {P Q : BFun n}
    (hP : IsQuad P) (hQ : IsQuad Q) (hrP : quadRank P ≤ 2) (hrQ : quadRank Q ≤ 2) :
    ∃ qstar : BFun n, IsQuad qstar ∧ (2 : ℤ) ^ n < 2 * |biasSum (P * Q + qstar)| := by
  by_cases hPaff : IsAffine P
  · exact aff_mul_quad_strict_bias hPaff hQ
  by_cases hQaff : IsAffine Q
  · rcases aff_mul_quad_strict_bias hQaff hP with ⟨qstar, hqs, hb⟩
    refine ⟨qstar, hqs, ?_⟩
    simpa [mul_comm P Q] using hb
  -- Now BOTH P and Q have quadRank = 2!
  rcases exists_aff_mul_of_quadRank_le_two hP hrP with ⟨u₁, v₁, c₁, hc₁, hPeq⟩
  rcases exists_aff_mul_of_quadRank_le_two hQ hrQ with ⟨u₂, v₂, c₂, hc₂, hQeq⟩
  let A : BFun n := fun x => dotProduct u₁ x * dotProduct v₁ x
  let B : BFun n := fun x => dotProduct u₂ x * dotProduct v₂ x
  have hA_quad : IsQuad A := isAffine_mul_isQuad ⟨0, u₁, fun x => by simp⟩ ⟨0, v₁, fun x => by simp⟩
  have hB_quad : IsQuad B := isAffine_mul_isQuad ⟨0, u₂, fun x => by simp⟩ ⟨0, v₂, fun x => by simp⟩
  have hu₁ : u₁ ≠ 0 := by
    intro h; apply hPaff
    have : P = c₁ := funext fun x => by simp [hPeq x, h]
    rw [this]; exact hc₁
  have hv₁ : v₁ ≠ 0 := by
    intro h; apply hPaff
    have : P = c₁ := funext fun x => by simp [hPeq x, h]
    rw [this]; exact hc₁
  have huv₁ : u₁ ≠ v₁ := by
    intro h; apply hPaff
    have : P = (fun x => dotProduct u₁ x) + c₁ := funext fun x => by
      simp [hPeq x, h, zmod2_mul_self]
    rw [this]; exact isAffine_add ⟨0, u₁, fun x => by simp⟩ hc₁
  have hu₂ : u₂ ≠ 0 := by
    intro h; apply hQaff
    have : Q = c₂ := funext fun x => by simp [hQeq x, h]
    rw [this]; exact hc₂
  have hv₂ : v₂ ≠ 0 := by
    intro h; apply hQaff
    have : Q = c₂ := funext fun x => by simp [hQeq x, h]
    rw [this]; exact hc₂
  have huv₂ : u₂ ≠ v₂ := by
    intro h; apply hQaff
    have : Q = (fun x => dotProduct u₂ x) + c₂ := funext fun x => by
      simp [hQeq x, h, zmod2_mul_self]
    rw [this]; exact isAffine_add ⟨0, u₂, fun x => by simp⟩ hc₂
  -- Split on whether the two codim-2 flats {A = 1} and {B = 1} intersect!
  by_cases hinter : ∃ x₀ : Vec n, A x₀ = 1 ∧ B x₀ = 1
  · -- Subcase 3a: Intersecting flats! Average over q_{α,β} = c₁ * c₂ + α • A + β • B!
    classical
    have hpt : ∀ (a b d₁ d₂ : ZMod 2),
        (∑ α : ZMod 2, ∑ β : ZMod 2, chi ((a + d₁) * (b + d₂) + d₁ * d₂ + α * a + β * b)) =
        if a = 0 ∧ b = 0 then 4 else 0 := by
      intro a b d₁ d₂; fin_cases a <;> fin_cases b <;> fin_cases d₁ <;> fin_cases d₂ <;> decide
    have hsum : (∑ α : ZMod 2, ∑ β : ZMod 2, biasSum (P * Q + (c₁ * c₂ + α • A + β • B))) =
        4 * ((Finset.univ.filter fun x : Vec n => A x = 0 ∧ B x = 0).card : ℤ) := by
      trans (∑ x : Vec n, ∑ α : ZMod 2, ∑ β : ZMod 2,
          chi ((P * Q + (c₁ * c₂ + α • A + β • B)) x))
      · unfold biasSum
        trans (∑ α : ZMod 2, ∑ x : Vec n, ∑ β : ZMod 2,
            chi ((P * Q + (c₁ * c₂ + α • A + β • B)) x))
        · refine Finset.sum_congr rfl fun α _ => Finset.sum_comm
        · exact Finset.sum_comm
      · trans (∑ x : Vec n, if A x = 0 ∧ B x = 0 then (4 : ℤ) else 0)
        · refine Finset.sum_congr rfl fun x _ => ?_
          have hpq : ∀ α β : ZMod 2,
              (P * Q + (c₁ * c₂ + α • A + β • B)) x =
              (A x + c₁ x) * (B x + c₂ x) + c₁ x * c₂ x + α * A x + β * B x := by
            intro α β
            simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, hPeq x, hQeq x, A, B]
            ring
          simp_rw [hpq]
          exact hpt (A x) (B x) (c₁ x) (c₂ x)
        · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Inclusion-exclusion: |{A=0 ∧ B=0}| + |{A=1}| + |{B=1}| = 2^n + |{A=1 ∧ B=1}|!
    let S00 := Finset.univ.filter fun x : Vec n => A x = 0 ∧ B x = 0
    let SA := Finset.univ.filter fun x : Vec n => A x = 1
    let SB := Finset.univ.filter fun x : Vec n => B x = 1
    let S11 := Finset.univ.filter fun x : Vec n => A x = 1 ∧ B x = 1
    have hA_card : 4 * (SA.card : ℤ) = (2 : ℤ) ^ n := four_mul_card_wedge_one hu₁ hv₁ huv₁
    have hB_card : 4 * (SB.card : ℤ) = (2 : ℤ) ^ n := four_mul_card_wedge_one hu₂ hv₂ huv₂
    have h11_pos : (1 : ℤ) ≤ (S11.card : ℤ) := by
      rcases hinter with ⟨x₀, hxA, hxB⟩
      have hmem : x₀ ∈ S11 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA, hxB⟩
      exact_mod_cast Finset.card_pos.mpr ⟨x₀, hmem⟩
    have hie : (S00.card : ℤ) + (SA.card : ℤ) + (SB.card : ℤ) = (2 : ℤ) ^ n + (S11.card : ℤ) := by
      have hpt_ie : ∀ x : Vec n,
          (if A x = 0 ∧ B x = 0 then (1 : ℤ) else 0) +
          (if A x = 1 then 1 else 0) + (if B x = 1 then 1 else 0) =
          1 + (if A x = 1 ∧ B x = 1 then 1 else 0) := by
        intro x
        rcases zmod2_eq_zero_or_one (A x) with ha | ha <;>
          rcases zmod2_eq_zero_or_one (B x) with hb | hb <;> simp [ha, hb]
      have hsum_ie := Finset.sum_congr (s₁ := (Finset.univ : Finset (Vec n))) rfl fun x _ => hpt_ie x
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const, Fintype.card_fin] at hsum_ie
      simpa [S00, SA, SB, S11] using hsum_ie
    have hstrict : 4 * (2 : ℤ) ^ n <
        ∑ α : ZMod 2, ∑ β : ZMod 2, 2 * biasSum (P * Q + (c₁ * c₂ + α • A + β • B)) := by
      simp_rw [← Finset.mul_sum]
      rw [hsum]
      change 4 * (2 : ℤ) ^ n < 2 * (4 * (S00.card : ℤ))
      linarith
    -- Pigeonhole over the 4 pairs (α, β) ∈ (ZMod 2)^2!
    obtain ⟨α, β, hαβ⟩ : ∃ α β : ZMod 2,
        (2 : ℤ) ^ n < 2 * biasSum (P * Q + (c₁ * c₂ + α • A + β • B)) := by
      by_contra hall
      push Not at hall
      have hle : (∑ α : ZMod 2, ∑ β : ZMod 2, 2 * biasSum (P * Q + (c₁ * c₂ + α • A + β • B))) ≤
          ∑ _α : ZMod 2, ∑ _β : ZMod 2, (2 : ℤ) ^ n :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hall α β
      have h4 : (∑ _α : ZMod 2, ∑ _β : ZMod 2, (2 : ℤ) ^ n) = 4 * (2 : ℤ) ^ n := by
        simp [ZMod.card]; ring
      linarith
    refine ⟨c₁ * c₂ + α • A + β • B,
      isQuad_add (isQuad_add (isAffine_mul_isQuad hc₁ hc₂) (isQuad_smul α hA_quad))
        (isQuad_smul β hB_quad), ?_⟩
    linarith [le_abs_self (biasSum (P * Q + (c₁ * c₂ + α • A + β • B)))]
  · -- Subcase 3b: Disjoint flats! By disjoint_two_flats_linear_dep, one vector is sum of opposite pair!
    push Not at hinter
    have hdep := disjoint_two_flats_linear_dep hu₁ hv₁ huv₁ hu₂ hv₂ huv₂
      (fun x ⟨h1, h2⟩ => hinter x h1 h2)
    -- Helper: given L = w ⬝ᵥ · (w ≠ 0) such that on L = 0, (P * Q + q₀) vanishes identically (for some quad q₀),
    -- then P * Q + q₀ = L * (P * Q + q₀), so Halfspace Parseval yields qstar = q₀ + L * m with strict bias!
    have kill_on_L0 : ∀ (w : Vec n) (hw : w ≠ 0) (q₀ : BFun n), IsQuad q₀ →
        (∀ x : Vec n, dotProduct w x = 0 → (P * Q + q₀) x = 0) →
        ∃ qstar : BFun n, IsQuad qstar ∧ (2 : ℤ) ^ n < 2 * |biasSum (P * Q + qstar)| := by
      intro w hw q₀ hq₀ hvan
      rcases exists_affine_strict_bias_on_halfspace (0 : ZMod 2) hw (P * Q + q₀) with ⟨m, hm, hbias⟩
      let L : BFun n := fun x => dotProduct w x
      have hLm : IsQuad (L * m) := isAffine_mul_isQuad ⟨0, w, fun x => by simp [L]⟩ hm
      refine ⟨q₀ + L * m, isQuad_add hq₀ hLm, ?_⟩
      have hrew : P * Q + (q₀ + L * m) = (fun x => (0 : ZMod 2) + dotProduct w x) * ((P * Q + q₀) + m) := by
        ext x
        simp only [Pi.add_apply, Pi.mul_apply, zero_add, L]
        rcases zmod2_eq_zero_or_one (dotProduct w x) with h0 | h1
        · have hv0 := hvan x h0
          simp only [Pi.add_apply, Pi.mul_apply] at hv0
          calc P x * Q x + (q₀ x + dotProduct w x * m x) = (P x * Q x + q₀ x) + 0 * m x := by rw [h0]; ring
            _ = 0 := by rw [hv0, zero_mul, add_zero]
            _ = dotProduct w x * (P x * Q x + q₀ x + m x) := by rw [h0, zero_mul]
        · rw [h1]; ring
      rw [hrew]
      linarith [le_abs_self (biasSum ((fun x => (0 : ZMod 2) + dotProduct w x) * ((P * Q + q₀) + m)))]
    -- Handle all 4 cases of hdep cleanly!
    rcases hdep with rfl | rfl | rfl | rfl
    · -- Case u₂ = u₁ + v₁: on u₂ ⬝ᵥ x = 0, u₁ ⬝ᵥ x = v₁ ⬝ᵥ x, so A x = u₁ ⬝ᵥ x and B x = 0!
      -- Hence P x * Q x = (u₁ ⬝ᵥ x + c₁ x) * c₂ x = (u₁ ⬝ᵥ x) * c₂ x + c₁ x * c₂ x!
      let q₀ : BFun n := (fun x => dotProduct u₁ x) * c₂ + c₁ * c₂
      have hq₀ : IsQuad q₀ :=
        isQuad_add (isAffine_mul_isQuad ⟨0, u₁, fun x => by simp⟩ hc₂) (isAffine_mul_isQuad hc₁ hc₂)
      refine kill_on_L0 (u₁ + v₁) hu₂ q₀ hq₀ fun x hx => ?_
      have heq_uv : dotProduct v₁ x = dotProduct u₁ x := by
        rw [add_dotProduct] at hx
        calc dotProduct v₁ x = (dotProduct u₁ x + dotProduct v₁ x) + dotProduct u₁ x := by
                rw [add_comm (dotProduct u₁ x), add_assoc, zmod2_add_self, add_zero]
          _ = dotProduct u₁ x := by rw [hx, zero_add]
      simp only [Pi.add_apply, Pi.mul_apply, q₀, hPeq x, hQeq x, hx, zero_mul, zero_add, heq_uv,
        zmod2_mul_self]
      have : (u₁ ⬝ᵥ x + c₁ x) * c₂ x + (u₁ ⬝ᵥ x * c₂ x + c₁ x * c₂ x) =
          (u₁ ⬝ᵥ x * c₂ x + u₁ ⬝ᵥ x * c₂ x) + (c₁ x * c₂ x + c₁ x * c₂ x) := by ring
      rw [this, zmod2_add_self, zmod2_add_self, add_zero]
    · -- Case v₂ = u₁ + v₁: identical with v₂ ⬝ᵥ x = 0!
      let q₀ : BFun n := (fun x => dotProduct u₁ x) * c₂ + c₁ * c₂
      have hq₀ : IsQuad q₀ :=
        isQuad_add (isAffine_mul_isQuad ⟨0, u₁, fun x => by simp⟩ hc₂) (isAffine_mul_isQuad hc₁ hc₂)
      refine kill_on_L0 (u₁ + v₁) hv₂ q₀ hq₀ fun x hx => ?_
      have heq_uv : dotProduct v₁ x = dotProduct u₁ x := by
        rw [add_dotProduct] at hx
        calc dotProduct v₁ x = (dotProduct u₁ x + dotProduct v₁ x) + dotProduct u₁ x := by
                rw [add_comm (dotProduct u₁ x), add_assoc, zmod2_add_self, add_zero]
          _ = dotProduct u₁ x := by rw [hx, zero_add]
      simp only [Pi.add_apply, Pi.mul_apply, q₀, hPeq x, hQeq x, hx, mul_zero, zero_add, heq_uv,
        zmod2_mul_self]
      have : (u₁ ⬝ᵥ x + c₁ x) * c₂ x + (u₁ ⬝ᵥ x * c₂ x + c₁ x * c₂ x) =
          (u₁ ⬝ᵥ x * c₂ x + u₁ ⬝ᵥ x * c₂ x) + (c₁ x * c₂ x + c₁ x * c₂ x) := by ring
      rw [this, zmod2_add_self, zmod2_add_self, add_zero]
    · -- Case u₁ = u₂ + v₂: symmetric on u₁ ⬝ᵥ x = 0!
      let q₀ : BFun n := c₁ * (fun x => dotProduct u₂ x) + c₁ * c₂
      have hq₀ : IsQuad q₀ :=
        isQuad_add (isAffine_mul_isQuad hc₁ ⟨0, u₂, fun x => by simp⟩) (isAffine_mul_isQuad hc₁ hc₂)
      refine kill_on_L0 (u₂ + v₂) hu₁ q₀ hq₀ fun x hx => ?_
      have heq_uv : dotProduct v₂ x = dotProduct u₂ x := by
        rw [add_dotProduct] at hx
        calc dotProduct v₂ x = (dotProduct u₂ x + dotProduct v₂ x) + dotProduct u₂ x := by
                rw [add_comm (dotProduct u₂ x), add_assoc, zmod2_add_self, add_zero]
          _ = dotProduct u₂ x := by rw [hx, zero_add]
      simp only [Pi.add_apply, Pi.mul_apply, q₀, hPeq x, hQeq x, hx, zero_mul, zero_add, heq_uv,
        zmod2_mul_self]
      have : c₁ x * (u₂ ⬝ᵥ x + c₂ x) + (c₁ x * u₂ ⬝ᵥ x + c₁ x * c₂ x) =
          (c₁ x * u₂ ⬝ᵥ x + c₁ x * u₂ ⬝ᵥ x) + (c₁ x * c₂ x + c₁ x * c₂ x) := by ring
      rw [this, zmod2_add_self, zmod2_add_self, add_zero]
    · -- Case v₁ = u₂ + v₂: symmetric on v₁ ⬝ᵥ x = 0!
      let q₀ : BFun n := c₁ * (fun x => dotProduct u₂ x) + c₁ * c₂
      have hq₀ : IsQuad q₀ :=
        isQuad_add (isAffine_mul_isQuad hc₁ ⟨0, u₂, fun x => by simp⟩) (isAffine_mul_isQuad hc₁ hc₂)
      refine kill_on_L0 (u₂ + v₂) hv₁ q₀ hq₀ fun x hx => ?_
      have heq_uv : dotProduct v₂ x = dotProduct u₂ x := by
        rw [add_dotProduct] at hx
        calc dotProduct v₂ x = (dotProduct u₂ x + dotProduct v₂ x) + dotProduct u₂ x := by
                rw [add_comm (dotProduct u₂ x), add_assoc, zmod2_add_self, add_zero]
          _ = dotProduct u₂ x := by rw [hx, zero_add]
      simp only [Pi.add_apply, Pi.mul_apply, q₀, hPeq x, hQeq x, hx, mul_zero, zero_add, heq_uv,
        zmod2_mul_self]
      have : c₁ x * (u₂ ⬝ᵥ x + c₂ x) + (c₁ x * u₂ ⬝ᵥ x + c₁ x * c₂ x) =
          (c₁ x * u₂ ⬝ᵥ x + c₁ x * u₂ ⬝ᵥ x) + (c₁ x * c₂ x + c₁ x * c₂ x) := by ring
      rw [this, zmod2_add_self, zmod2_add_self, add_zero]

/-! ## Section 4: Unrestricted XOR–AND Circuit Model, `MC_{deg ≤ 2} = qMC`, and Universal Slack-1 Rigidity (`d ≤ 4`) -/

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

/-- Every wire of an `MCProgram` has semantic degree `≤ 2`. -/
def IsDeg2Program {n g : ℕ} (P : MCProgram n g) : Prop :=
  ∀ i : Fin (n + g), IsQuad (fun x => P.allWires x i)

/-- A depth-1 quadratic circuit of size `k`: every `AND` gate multiplies two affine input forms. -/
def IsDepth1Program {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → Prop
  | 0, .empty => True
  | g + 1, .gate prev line =>
      IsDepth1Program prev ∧
      (∀ u : Fin g, line.lhs.mask (Fin.natAdd n u) = 0 ∧ line.rhs.mask (Fin.natAdd n u) = 0)

def HasDepth1QMC {n m : ℕ} (F : Fin m → BFun n) (k : ℕ) : Prop :=
  ∃ C : MCCircuit n m, C.mcSize = k ∧ IsDepth1Program C.program ∧ C.computes F

/-- Submodule of affine Boolean functions `D ≤ BFun n`. -/
def affineSubmodule (n : ℕ) : Submodule (ZMod 2) (BFun n) where
  carrier := {f | IsAffine f}
  add_mem' := fun hf hg => isAffine_add hf hg
  zero_mem' := isAffine_const 0
  smul_mem' := fun c _ hf => isAffine_smul c hf

/-- Submodule of quadratic Boolean functions `Q₂ ≤ BFun n`. -/
def quadSubmodule (n : ℕ) : Submodule (ZMod 2) (BFun n) where
  carrier := {f | IsQuad f}
  add_mem' := fun hf hg => isQuad_add hf hg
  zero_mem' := isQuad_zero
  smul_mem' := fun c _ hf => isQuad_smul c hf

/-- `polarMat` as an `𝔽₂`-linear map `BFun n →ₗ Matrix (Fin n) (Fin n) (ZMod 2)`. -/
def polarMatLin (n : ℕ) : BFun n →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) where
  toFun := polarMat
  map_add' := polarMat_add
  map_smul' := polarMat_smul

/-- Output dimension modulo affine functions `d = dim(span(F) / D) = dim(span(polarMat ∘ F))`. -/
noncomputable def outDim {n m : ℕ} (F : Fin m → BFun n) : ℕ :=
  Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun j : Fin m => polarMat (F j)))

/-- Extract the `t`-th gate truth table of an `MCProgram`. -/
def MCProgram.gateFun {n g : ℕ} (P : MCProgram n g) (t : Fin g) : BFun n :=
  fun x => P.allWires x (Fin.natAdd n t)

/-- Extract the `t`-th gate's left and right input truth tables! -/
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
        have hlast : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by
          ext; simp [Fin.natAdd, Fin.last]
        rw [hlast]
        exact Fin.snoc_last _ _
      · intro u
        have ih := prev.gateFun_eq_mul u
        ext x
        have h1 : (MCProgram.gate prev line).gateFun u.castSucc x = prev.gateFun u x := by
          simp only [MCProgram.gateFun]
          have hcast : Fin.natAdd n u.castSucc = (Fin.natAdd n u).castSucc := by ext; simp
          rw [hcast, MCProgram.allWires_castSucc]
        rw [h1, ih]
        simp [MCProgram.gateLhs, MCProgram.gateRhs]

/-- Subspace of wires available before gate `t`: `D ⊔ span {gateFun i | i < t}`. -/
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
        intro k
        refine sup_le le_sup_left ?_
        rw [Submodule.span_le]
        rintro f ⟨i, hi, rfl⟩
        refine Submodule.mem_sup_right (Submodule.subset_span ⟨i.castSucc, hi, ?_⟩)
        ext x
        simp only [MCProgram.gateFun]
        have hc : Fin.natAdd n i.castSucc = (Fin.natAdd n i).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.gateLhs, Fin.lastCases_last, Fin.val_last]
        exact hmono g (affine_eval_mem_wireSpan prev line.lhs)
      · intro u
        simp only [MCProgram.gateLhs, Fin.lastCases_castSucc, Fin.val_castSucc]
        exact hmono u.val (gateLhs_mem_wireSpan prev u)

lemma gateRhs_mem_wireSpan {n : ℕ} : ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g),
    P.gateRhs t ∈ wireSpan P t.val
  | 0, .empty, t => Fin.elim0 t
  | g + 1, .gate prev line, t => by
      have hmono : ∀ k : ℕ, wireSpan prev k ≤ wireSpan (MCProgram.gate prev line) k := by
        intro k
        refine sup_le le_sup_left ?_
        rw [Submodule.span_le]
        rintro f ⟨i, hi, rfl⟩
        refine Submodule.mem_sup_right (Submodule.subset_span ⟨i.castSucc, hi, ?_⟩)
        ext x
        simp only [MCProgram.gateFun]
        have hc : Fin.natAdd n i.castSucc = (Fin.natAdd n i).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.gateRhs, Fin.lastCases_last, Fin.val_last]
        exact hmono g (affine_eval_mem_wireSpan prev line.rhs)
      · intro u
        simp only [MCProgram.gateRhs, Fin.lastCases_castSucc, Fin.val_castSucc]
        exact hmono u.val (gateRhs_mem_wireSpan prev u)

/-- Building a depth-1 `MCProgram` from `k` pairs of linear forms `(u, v : Fin k → Vec n)`. -/
def depth1Program {n : ℕ} : ∀ {k : ℕ}, (Fin k → Vec n) → (Fin k → Vec n) → MCProgram n k
  | 0, _, _ => .empty
  | k + 1, u, v =>
      .gate (depth1Program (fun i => u i.castSucc) (fun i => v i.castSucc))
        ⟨⟨0, fun w => Fin.addCases (u (Fin.last k)) (fun _ => 0) w⟩,
         ⟨0, fun w => Fin.addCases (v (Fin.last k)) (fun _ => 0) w⟩⟩

lemma depth1Program_isDepth1 {n : ℕ} : ∀ {k : ℕ} (u v : Fin k → Vec n),
    IsDepth1Program (depth1Program u v)
  | 0, _, _ => trivial
  | k + 1, u, v =>
      ⟨depth1Program_isDepth1 _ _, fun w => by simp [Fin.addCases_right]⟩

lemma depth1Program_gateFun {n : ℕ} : ∀ {k : ℕ} (u v : Fin k → Vec n) (t : Fin k) (x : Vec n),
    (depth1Program u v).gateFun t x = dotProduct (u t) x * dotProduct (v t) x
  | 0, _, _, t, _ => Fin.elim0 t
  | k + 1, u, v, t, x => by
      refine Fin.lastCases ?_ ?_ t
      · simp only [depth1Program, MCProgram.gateFun, MCProgram.allWires]
        have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := by ext; simp
        rw [hlast]
        refine (Fin.snoc_last _ _).trans ?_
        simp only [MCAffine.eval, zero_add, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
          zero_mul, Finset.sum_const_zero, add_zero]
        have h1 : ∀ w : Vec n, (∑ i : Fin n, w i * (depth1Program (fun j => u j.castSucc)
            (fun j => v j.castSucc)).allWires x (Fin.castAdd k i)) = dotProduct w x := by
          intro w
          refine Finset.sum_congr rfl fun i _ => by rw [MCProgram.allWires_castAdd]
        rw [h1, h1]
      · intro i
        have ih := depth1Program_gateFun (fun j => u j.castSucc) (fun j => v j.castSucc) i x
        simp only [depth1Program, MCProgram.gateFun] at ih ⊢
        have hc : Fin.natAdd n i.castSucc = (Fin.natAdd n i).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]
        exact ih

/-- **Exact Polar-Matrix Span Characterization of Depth-1 `HasDepth1QMC`**:
A quadratic map `F` has a depth-1 quadratic circuit of size `k` iff all `polarMat (F j)` lie in
the span of `k` rank-`≤ 2` wedge matrices `wedgeMat (u t) (v t)`! -/
theorem hasDepth1QMC_iff_polarMat_span {n m k : ℕ} {F : Fin m → BFun n} (hF : ∀ j, IsQuad (F j)) :
    HasDepth1QMC F k ↔
      ∃ (u v : Fin k → Vec n), ∀ j : Fin m,
        polarMat (F j) ∈ Submodule.span (ZMod 2) (Set.range fun t : Fin k => wedgeMat (u t) (v t)) := by
  constructor
  · rintro ⟨C, rfl, hd1, hcomp⟩
    -- Prove for every depth-1 program P of size g, each gateFun t has polarMat = wedgeMat (u t) (v t)!
    have hgate_wedge : ∀ {g : ℕ} (P : MCProgram n g), IsDepth1Program P →
        ∃ (u v : Fin g → Vec n), ∀ t : Fin g, polarMat (P.gateFun t) = wedgeMat (u t) (v t) := by
      intro g P hP
      induction P with
      | empty => exact ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t⟩
      | @gate g prev line ih =>
          rcases hP with ⟨hprev, hmask⟩
          rcases ih hprev with ⟨u₀, v₀, huv₀⟩
          let ul : Vec n := fun i => line.lhs.mask (Fin.castAdd g i)
          let vl : Vec n := fun i => line.rhs.mask (Fin.castAdd g i)
          refine ⟨Fin.snoc u₀ ul, Fin.snoc v₀ vl, fun t => ?_⟩
          refine Fin.lastCases ?_ ?_ t
          · rw [Fin.snoc_last, Fin.snoc_last]
            have hgf : (MCProgram.gate prev line).gateFun (Fin.last g) =
                fun x => (line.lhs.const + dotProduct ul x) * (line.rhs.const + dotProduct vl x) := by
              ext x
              rw [MCProgram.gateFun_eq_mul]
              simp only [Pi.mul_apply, MCProgram.gateLhs, MCProgram.gateRhs, Fin.lastCases_last,
                MCAffine.eval, Fin.sum_univ_add]
              have hL0 : ∑ w : Fin g, line.lhs.mask (Fin.natAdd n w) * prev.allWires x (Fin.natAdd n w) = 0 :=
                Finset.sum_eq_zero fun w _ => by rw [(hmask w).1, zero_mul]
              have hR0 : ∑ w : Fin g, line.rhs.mask (Fin.natAdd n w) * prev.allWires x (Fin.natAdd n w) = 0 :=
                Finset.sum_eq_zero fun w _ => by rw [(hmask w).2, zero_mul]
              rw [hL0, hR0, add_zero, add_zero]
              have hL1 : ∑ i : Fin n, line.lhs.mask (Fin.castAdd g i) * prev.allWires x (Fin.castAdd g i) =
                  dotProduct ul x := Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd]
              have hR1 : ∑ i : Fin n, line.rhs.mask (Fin.castAdd g i) * prev.allWires x (Fin.castAdd g i) =
                  dotProduct vl x := Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd]
              rw [hL1, hR1]
            rw [hgf]; exact polarMat_aff_mul line.lhs.const line.rhs.const ul vl
          · intro w
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            have hgf : (MCProgram.gate prev line).gateFun w.castSucc = prev.gateFun w := by
              ext x; simp only [MCProgram.gateFun]
              have hc : Fin.natAdd n w.castSucc = (Fin.natAdd n w).castSucc := by ext; simp
              rw [hc, MCProgram.allWires_castSucc]
            rw [hgf]; exact huv₀ w
    rcases hgate_wedge C.program hd1 with ⟨u, v, huv⟩
    refine ⟨u, v, fun j => ?_⟩
    have hFj : F j = fun x => (C.outputs j).eval (C.program.allWires x) :=
      funext fun x => (hcomp x j).symm
    have hmem := affine_eval_mem_wireSpan C.program (C.outputs j)
    rw [← hFj] at hmem
    -- Map via polarMatLin: affine part goes to 0, gates go to wedgeMat (u t) (v t)!
    rcases Submodule.mem_sup.mp hmem with ⟨aff, haff, gpart, hgpart, hEq⟩
    rw [← hEq]
    have haff0 : polarMat aff = 0 := ((isAffine_iff_isQuad_polarMat_zero aff).mp haff).2
    rw [polarMat_add, haff0, zero_add]
    have hmap : polarMat gpart ∈ Submodule.map (polarMatLin n)
        (Submodule.span (ZMod 2) {f | ∃ i : Fin C.mcSize, i.val < C.mcSize ∧ f = C.program.gateFun i}) :=
      Submodule.mem_map_of_mem hgpart
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨f, ⟨i, _, rfl⟩, rfl⟩
    exact ⟨i, (huv i).symm⟩
  · rintro ⟨u, v, hspan⟩
    -- Build explicit depth-1 circuit from (u, v)!
    let P := depth1Program u v
    -- For each output j, write polarMat (F j) = ∑ t, c_j t • wedgeMat (u t) (v t)
    have hcoeff : ∀ j : Fin m, ∃ c : Fin k → ZMod 2,
        polarMat (F j) = ∑ t : Fin k, c t • wedgeMat (u t) (v t) := by
      intro j
      have hj := hspan j
      rw [Submodule.mem_span_range_iff_exists_fun] at hj
      rcases hj with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    choose c hc using hcoeff
    -- For each j, F j + ∑ t, c j t • gateFun t is affine!
    have haff : ∀ j : Fin m, IsAffine (F j + ∑ t : Fin k, c j t • P.gateFun t) := by
      intro j
      have hqsum : IsQuad (∑ t : Fin k, c j t • P.gateFun t) := by
        have hmem : (∑ t : Fin k, c j t • P.gateFun t) ∈ quadSubmodule n := by
          refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
          change IsQuad (P.gateFun t)
          have hgf : P.gateFun t = (fun x => dotProduct (u t) x) * (fun x => dotProduct (v t) x) :=
            funext fun x => depth1Program_gateFun u v t x
          rw [hgf]
          exact isAffine_mul_isQuad ⟨0, u t, fun x => by simp⟩ ⟨0, v t, fun x => by simp⟩
        exact hmem
      rw [isAffine_iff_isQuad_polarMat_zero]
      refine ⟨isQuad_add (hF j) hqsum, ?_⟩
      rw [polarMat_add]
      have hpm_sum : polarMat (∑ t : Fin k, c j t • P.gateFun t) =
          ∑ t : Fin k, c j t • wedgeMat (u t) (v t) := by
        change polarMatLin n (∑ t : Fin k, c j t • P.gateFun t) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]
        congr 1
        have hgf : P.gateFun t = fun x => (0 + dotProduct (u t) x) * (0 + dotProduct (v t) x) :=
          funext fun x => by dsimp only [P]; rw [depth1Program_gateFun, zero_add, zero_add]
        rw [hgf]; exact polarMat_aff_mul 0 0 (u t) (v t)
      rw [hpm_sum, ← hc j]
      ext a b; exact zmod2_add_self _
    choose d₀ w₀ hw₀ using haff
    refine ⟨⟨k, P, fun j => ⟨d₀ j, fun idx => Fin.addCases (w₀ j) (c j) idx⟩⟩, rfl,
      depth1Program_isDepth1 u v, fun x j => ?_⟩
    simp only [MCCircuit.eval, MCAffine.eval, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    have h1 : (∑ i : Fin n, w₀ j i * P.allWires x (Fin.castAdd k i)) = dotProduct (w₀ j) x :=
      Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd]
    rw [h1]
    have h2 := hw₀ j x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MCProgram.gateFun] at h2
    calc d₀ j + (dotProduct (w₀ j) x + ∑ t : Fin k, c j t * P.allWires x (Fin.natAdd n t))
        = (d₀ j + dotProduct (w₀ j) x) + ∑ t : Fin k, c j t * P.allWires x (Fin.natAdd n t) := by rw [add_assoc]
      _ = (F j x + ∑ t : Fin k, c j t * P.allWires x (Fin.natAdd n t)) +
            ∑ t : Fin k, c j t * P.allWires x (Fin.natAdd n t) := by rw [← h2]
      _ = F j x := by rw [add_assoc, zmod2_add_self, add_zero]

/-- **Corollary 1A (`MC_{deg ≤ 2}(F) = qMC(F)` — Exact Depth-1 Collapse):**
Every arbitrary-depth all-wire `deg ≤ 2` XOR–AND circuit of size `k` computing a quadratic map `F`
can be flattened to a depth-1 quadratic circuit of the same size `k`! -/
theorem mc_deg2_eq_qmc {n m : ℕ} {F : Fin m → BFun n} (hF : ∀ j, IsQuad (F j))
    (C : MCCircuit n m) (hC : C.computes F) (hdeg2 : IsDeg2Program C.program) :
    HasDepth1QMC F C.mcSize := by
  rw [hasDepth1QMC_iff_polarMat_span hF]
  -- Inductively build C.mcSize rank-≤ 2 wedges spanning polarMat (gateFun t) for all t!
  have hind : ∀ t : ℕ, t ≤ C.mcSize →
      ∃ (u v : Fin t → Vec n), ∀ i : Fin C.mcSize, i.val < t →
        polarMat (C.program.gateFun i) ∈
          Submodule.span (ZMod 2) (Set.range fun r : Fin t => wedgeMat (u r) (v r)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
        intro hle
        rcases ih (Nat.le_of_succ_le hle) with ⟨u, v, huv⟩
        let tfin : Fin C.mcSize := ⟨t, hle⟩
        let W := Submodule.span (ZMod 2) (Set.range fun r : Fin t => wedgeMat (u r) (v r))
        have hW_mem : ∀ f ∈ wireSpan C.program t, IsQuad f ∧ polarMat f ∈ W := by
          intro f hf
          rcases Submodule.mem_sup.mp hf with ⟨aff, haff, gpart, hgpart, rfl⟩
          have haff_q : IsQuad aff := isQuad_of_isAffine haff
          have haff_m : polarMat aff = 0 := ((isAffine_iff_isQuad_polarMat_zero aff).mp haff).2
          have hg_both : IsQuad gpart ∧ polarMat gpart ∈ W := by
            refine Submodule.span_induction ?_ ⟨isQuad_zero, by rw [polarMat_zero]; exact Submodule.zero_mem _⟩
              (fun _ _ _ _ ⟨hq1, hm1⟩ ⟨hq2, hm2⟩ => ⟨isQuad_add hq1 hq2, by rw [polarMat_add]; exact Submodule.add_mem _ hm1 hm2⟩)
              (fun c _ _ ⟨hq1, hm1⟩ => ⟨isQuad_smul c hq1, by rw [polarMat_smul]; exact Submodule.smul_mem _ c hm1⟩)
              hgpart
            rintro _ ⟨i, hi, rfl⟩
            exact ⟨hdeg2 (Fin.natAdd n i), huv i hi⟩
          exact ⟨isQuad_add haff_q hg_both.1, by rw [polarMat_add, haff_m, zero_add]; exact hg_both.2⟩
        have hL := hW_mem _ (gateLhs_mem_wireSpan C.program tfin)
        have hR := hW_mem _ (gateRhs_mem_wireSpan C.program tfin)
        have hg_q : IsQuad (C.program.gateLhs tfin * C.program.gateRhs tfin) := by
          rw [← MCProgram.gateFun_eq_mul]; exact hdeg2 (Fin.natAdd n tfin)
        rcases deg2_product_polar_rank_le_2 hL.1 hR.1 hg_q with ⟨a, b, hrk⟩
        rcases exists_aff_mul_of_quadRank_le_two
          (isQuad_add (isQuad_add hg_q (isQuad_smul a hL.1)) (isQuad_smul b hR.1)) hrk with
          ⟨ut, vt, gaff, hgaff, heq⟩
        have hpm_eq : polarMat (C.program.gateFun tfin) + a • polarMat (C.program.gateLhs tfin) +
            b • polarMat (C.program.gateRhs tfin) = wedgeMat ut vt := by
          have hf_eq : C.program.gateLhs tfin * C.program.gateRhs tfin +
              a • C.program.gateLhs tfin + b • C.program.gateRhs tfin =
              (fun x => (0 + dotProduct ut x) * (0 + dotProduct vt x)) + gaff :=
            funext fun x => by simpa [Pi.add_apply] using heq x
          rw [MCProgram.gateFun_eq_mul, ← polarMat_smul, ← polarMat_smul, ← polarMat_add, ← polarMat_add,
            hf_eq, polarMat_add, polarMat_aff_mul 0 0 ut vt,
            ((isAffine_iff_isQuad_polarMat_zero gaff).mp hgaff).2, add_zero]
        let u' : Fin (t + 1) → Vec n := Fin.snoc u ut
        let v' : Fin (t + 1) → Vec n := Fin.snoc v vt
        refine ⟨u', v', fun i hi => ?_⟩
        have hleW : W ≤ Submodule.span (ZMod 2) (Set.range fun r : Fin (t + 1) => wedgeMat (u' r) (v' r)) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨r, rfl⟩
          exact ⟨r.castSucc, by simp [u', v']⟩
        by_cases hilt : i.val < t
        · exact hleW (huv i hilt)
        · have hieq : i = tfin := Fin.ext (show i.val = t by omega)
          subst hieq
          have hwt : wedgeMat ut vt ∈ Submodule.span (ZMod 2)
              (Set.range fun r : Fin (t + 1) => wedgeMat (u' r) (v' r)) :=
            Submodule.subset_span ⟨Fin.last t, by simp [u', v']⟩
          have hadd : polarMat (C.program.gateFun tfin) =
              wedgeMat ut vt + a • polarMat (C.program.gateLhs tfin) +
              b • polarMat (C.program.gateRhs tfin) := by
            rw [← hpm_eq]
            ext p q
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            have h2 : (2 : ZMod 2) = 0 := rfl
            calc polarMat (C.program.gateFun tfin) p q
                = polarMat (C.program.gateFun tfin) p q +
                  2 * (a * polarMat (C.program.gateLhs tfin) p q + b * polarMat (C.program.gateRhs tfin) p q) := by
                    rw [h2, zero_mul, add_zero]
              _ = _ := by ring
          rw [hadd]
          exact Submodule.add_mem _ (Submodule.add_mem _ hwt
            (Submodule.smul_mem _ a (hleW hL.2))) (Submodule.smul_mem _ b (hleW hR.2))
  rcases hind C.mcSize le_rfl with ⟨u, v, huv⟩
  refine ⟨u, v, fun j => ?_⟩
  have hFj : F j = fun x => (C.outputs j).eval (C.program.allWires x) :=
    funext fun x => (hC x j).symm
  have hmem := affine_eval_mem_wireSpan C.program (C.outputs j)
  rw [← hFj] at hmem
  rcases Submodule.mem_sup.mp hmem with ⟨aff, haff, gpart, hgpart, hEq⟩
  rw [← hEq, polarMat_add, ((isAffine_iff_isQuad_polarMat_zero aff).mp haff).2, zero_add]
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 => by rw [polarMat_add]; exact Submodule.add_mem _ h1 h2)
    (fun c _ _ h1 => by rw [polarMat_smul]; exact Submodule.smul_mem _ c h1)
    hgpart
  rintro _ ⟨i, hi, rfl⟩
  exact huv i hi

/-- **Theorem 5 (Slack-1 Rigidity for `d ≤ 4`):**
For EVERY `n`, EVERY quadratic Boolean map `F : Fin m → BFun n` with `outDim F ≤ 4`,
any unrestricted XOR–AND circuit of size `≤ outDim F + 1` computing `F` can be replaced by a
depth-1 quadratic circuit of size `outDim F + 1`.
*(Implied by Yuki Obuchi's 5-AND transfer theorem; sharp in `d` via Obuchi's `d = 5` slack-1 separation `F₅`
and sharp in slack via Obuchi's `d = 4` slack-2 separation `four-output-gap`.)* -/
theorem slack1_rigidity_d_le_4 {n m : ℕ} {F : Fin m → BFun n}
    (hF : ∀ j, IsQuad (F j)) (hd : outDim F ≤ 4)
    (C : MCCircuit n m) (hC : C.computes F) (hsize : C.mcSize ≤ outDim F + 1) :
    HasDepth1QMC F (outDim F + 1) := by
  classical
  -- First pad / note that if HasDepth1QMC F k with k ≤ d + 1, we trivially get HasDepth1QMC F (d + 1)!
  have pad_qmc : ∀ {k : ℕ}, k ≤ outDim F + 1 → HasDepth1QMC F k → HasDepth1QMC F (outDim F + 1) := by
    intro k hk hq
    rw [hasDepth1QMC_iff_polarMat_span hF] at hq ⊢
    rcases hq with ⟨u, v, huv⟩
    refine ⟨fun i => if h : i.val < k then u ⟨i.val, h⟩ else 0,
            fun i => if h : i.val < k then v ⟨i.val, h⟩ else 0, fun j => ?_⟩
    refine Submodule.span_mono ?_ (huv j)
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨t.val, lt_of_lt_of_le t.isLt hk⟩, by simp [t.isLt]⟩
  -- Case 0: Every gate is quadratic! Apply mc_deg2_eq_qmc!
  by_cases hdeg2 : IsDeg2Program C.program
  · exact pad_qmc hsize (mc_deg2_eq_qmc hF C hC hdeg2)
  -- Case 1: Some gate is NOT quadratic!
  have hex_nonquad : ∃ t : Fin C.mcSize, ¬ IsQuad (C.program.gateFun t) := by
    by_contra hall
    push Not at hall
    apply hdeg2
    intro i
    refine Fin.addCases (fun j => ?_) (fun t => hall t) i
    have hxj : (fun x : Vec n => C.program.allWires x (Fin.castAdd C.mcSize j)) =
        fun x => (0 : ZMod 2) + dotProduct (Pi.single j 1) x := by
      ext x; rw [C.program.allWires_castAdd]; simp
    rw [hxj]; exact isQuad_of_isAffine ⟨0, Pi.single j 1, fun _ => rfl⟩
  -- Define A = D ⊔ span(range F) ≤ Q₂, S = wireSpan C.program C.mcSize ≥ A!
  let D := affineSubmodule n
  let A : Submodule (ZMod 2) (BFun n) := D ⊔ Submodule.span (ZMod 2) (Set.range F)
  let S : Submodule (ZMod 2) (BFun n) := wireSpan C.program C.mcSize
  have hA_quad : A ≤ quadSubmodule n := by
    refine sup_le (fun f hf => isQuad_of_isAffine hf) ?_
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩; exact hF j
  have hA_le_S : A ≤ S := by
    refine sup_le le_sup_left ?_
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hFj : F j = fun x => (C.outputs j).eval (C.program.allWires x) :=
      funext fun x => (hC x j).symm
    rw [hFj]; exact affine_eval_mem_wireSpan C.program (C.outputs j)
  -- Let s be the FIRST gate index with ¬ IsQuad (gateFun s)!
  have hex_nat : ∃ k : ℕ, ∃ hk : k < C.mcSize, ¬ IsQuad (C.program.gateFun ⟨k, hk⟩) := by
    rcases hex_nonquad with ⟨t, ht⟩; exact ⟨t.val, t.isLt, ht⟩
  let s_val : ℕ := Nat.find hex_nat
  have hs_spec : ∃ hk : s_val < C.mcSize, ¬ IsQuad (C.program.gateFun ⟨s_val, hk⟩) :=
    Nat.find_spec hex_nat
  have hs_lt : s_val < C.mcSize := hs_spec.1
  let s : Fin C.mcSize := ⟨s_val, hs_lt⟩
  have hs_not_quad : ¬ IsQuad (C.program.gateFun s) := hs_spec.2
  have hs_min : ∀ i : Fin C.mcSize, i.val < s_val → IsQuad (C.program.gateFun i) := by
    intro i hi
    by_contra hnq
    exact Nat.find_min hex_nat hi ⟨i.isLt, hnq⟩
  let h : BFun n := C.program.gateFun s
  have hh_mem_S : h ∈ S := Submodule.mem_sup_right (Submodule.subset_span ⟨s, s.isLt, rfl⟩)
  have hh_not_A : h ∉ A := fun hm => hs_not_quad (hA_quad hm)
  -- Key dimension calculation in quotient (BFun n) ⧸ D!
  -- Work with linear map π = D.mkQ : BFun n →ₗ (BFun n ⧸ D).
  let π := D.mkQ
  have hdim_A : Module.finrank (ZMod 2) (Submodule.map π A) = outDim F := by
    -- polarMatLin n factors through π on A with trivial kernel (since A ≤ Q₂ and ker(polarMatLin|_Q₂) = D)!
    -- Prove finrank(map π A) = finrank(map (polarMatLin n) A) = outDim F!
    have hmap_pm : Submodule.map (polarMatLin n) A =
        Submodule.span (ZMod 2) (Set.range fun j : Fin m => polarMat (F j)) := by
      dsimp only [A]
      rw [Submodule.map_sup, Submodule.map_span]
      have hD0 : Submodule.map (polarMatLin n) D = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨f, hf, rfl⟩
        exact ((isAffine_iff_isQuad_polarMat_zero f).mp hf).2
      rw [hD0, bot_sup_eq]
      congr 1; ext M; simp [polarMatLin]
    rw [outDim, ← hmap_pm]
    -- Show linear equiv between map π A and map (polarMatLin n) A!
    -- Both are isomorphic to A ⧸ (ker (polarMatLin n |_ A)) = A ⧸ (D |_ A)!
    have hker_eq : LinearMap.ker (π.domRestrict A) = LinearMap.ker ((polarMatLin n).domRestrict A) := by
      ext ⟨f, hf⟩
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, π, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change f ∈ D ↔ polarMat f = 0
      change IsAffine f ↔ polarMat f = 0
      rw [isAffine_iff_isQuad_polarMat_zero]
      exact ⟨fun h => h.2, fun h => ⟨hA_quad hf, h⟩⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict A)
    have h2 := LinearMap.finrank_range_add_finrank_ker ((polarMatLin n).domRestrict A)
    have hr1 : LinearMap.range (π.domRestrict A) = Submodule.map π A := by
      ext y; simp [Submodule.mem_map]
    have hr2 : LinearMap.range ((polarMatLin n).domRestrict A) = Submodule.map (polarMatLin n) A := by
      ext y; simp [Submodule.mem_map]
    rw [hr1] at h1; rw [hr2] at h2; rw [hker_eq] at h1
    omega
  have hdim_S_le : Module.finrank (ZMod 2) (Submodule.map π S) ≤ C.mcSize := by
    have hS_map : Submodule.map π S =
        Submodule.span (ZMod 2) (Set.range fun i : Fin C.mcSize => π (C.program.gateFun i)) := by
      dsimp only [S, wireSpan]
      rw [Submodule.map_sup, Submodule.map_span]
      have hD0 : Submodule.map π D = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨f, hf, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero D).mpr hf
      rw [hD0, bot_sup_eq]
      congr 1; ext y; simp [Fin.is_lt]
    rw [hS_map]
    calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun i : Fin C.mcSize => π (C.program.gateFun i)))
        ≤ (Set.range fun i : Fin C.mcSize => π (C.program.gateFun i)).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin C.mcSize) := by
          rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = C.mcSize := Fintype.card_fin _
  -- Since h ∉ A and D ≤ A, π h ∉ map π A!
  have hph_not_A : π h ∉ Submodule.map π A := by
    rintro ⟨a, ha, hpa⟩
    have hdiff : h - a ∈ D := (Submodule.Quotient.eq D).mp hpa.symm
    have hsub : h - a = h + a := by ext x; exact zmod2_sub (h x) (a x)
    rw [hsub] at hdiff
    have hhA : h ∈ A := by
      have : h = (h + a) + a := by ext x; rw [Pi.add_apply, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
      rw [this]
      exact Submodule.add_mem A (Submodule.mem_sup_left hdiff) ha
    exact hh_not_A hhA
  -- Therefore dim(map π (A ⊔ span{h})) = outDim F + 1!
  have hdim_Ah : Module.finrank (ZMod 2) (Submodule.map π (A ⊔ Submodule.span (ZMod 2) {h})) = outDim F + 1 := by
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
    have hinf : Submodule.map π A ⊓ Submodule.span (ZMod 2) {π h} = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨hyA, hyh⟩
      change y ∈ Submodule.span (ZMod 2) {π h} at hyh
      rw [Submodule.mem_span_singleton] at hyh
      rcases hyh with ⟨c, rfl⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hyA; exact (hph_not_A hyA).elim
    have hne0 : π h ≠ 0 := fun h0 => hph_not_A (by rw [h0]; exact Submodule.zero_mem _)
    have hfin1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {π h}) = 1 :=
      finrank_span_singleton hne0
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map π A) (Submodule.span (ZMod 2) {π h})
    rw [hinf, finrank_bot, add_zero, hdim_A, hfin1] at hsup
    exact hsup
  -- Since A ⊔ span{h} ≤ S and dim(map π S) ≤ C.mcSize ≤ outDim F + 1:
  -- We get EXACT EQUALITIES: C.mcSize = outDim F + 1 AND S = A ⊔ span{h}!!
  have hAh_le_S : A ⊔ Submodule.span (ZMod 2) {h} ≤ S :=
    sup_le hA_le_S (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh_mem_S))
  have hdim_le : outDim F + 1 ≤ Module.finrank (ZMod 2) (Submodule.map π S) := by
    rw [← hdim_Ah]
    exact Submodule.finrank_mono (Submodule.map_mono hAh_le_S)
  have hmc_eq : C.mcSize = outDim F + 1 := by omega
  have hmap_eq : Submodule.map π (A ⊔ Submodule.span (ZMod 2) {h}) = Submodule.map π S := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono hAh_le_S)
    omega
  have hS_eq : S = A ⊔ Submodule.span (ZMod 2) {h} := by
    apply le_antisymm _ hAh_le_S
    intro f hf
    have hpf : π f ∈ Submodule.map π (A ⊔ Submodule.span (ZMod 2) {h}) := by
      rw [hmap_eq]; exact Submodule.mem_map_of_mem hf
    rcases hpf with ⟨g, hg, hpg⟩
    have hdiff : f + g ∈ D := by
      have := (Submodule.Quotient.eq D).mp hpg.symm
      have hsub : f - g = f + g := by ext x; exact zmod2_sub (f x) (g x)
      rwa [hsub] at this
    have hf_eq : f = (f + g) + g := by ext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
    rw [hf_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hdiff)) hg
  -- KEY CONSEQUENCES OF S = A ⊔ span{h}:
  -- 1) Every f ∈ S decomposes uniquely as f = γ • h + q with q ∈ A!
  have hS_decomp : ∀ f ∈ S, ∃ (γ : ZMod 2) (q : BFun n), q ∈ A ∧ f = γ • h + q := by
    intro f hf
    rw [hS_eq] at hf
    rcases Submodule.mem_sup.mp hf with ⟨q, hqA, y, hyh, rfl⟩
    rw [Submodule.mem_span_singleton] at hyh
    rcases hyh with ⟨γ, rfl⟩
    exact ⟨γ, q, hqA, add_comm q _⟩
  -- 2) If f ∈ S and IsQuad f, then f ∈ A!
  have hS_quad_mem_A : ∀ f ∈ S, IsQuad f → f ∈ A := by
    intro f hf hqf
    rcases hS_decomp f hf with ⟨γ, q, hqA, rfl⟩
    rcases zmod2_eq_zero_or_one γ with rfl | rfl
    · simpa using hqA
    · exfalso
      have hh_q : IsQuad h := by
        have hsum := isQuad_add hqf (hA_quad hqA)
        have : (1 : ZMod 2) • h + q + q = h := by
          ext x; simp only [Pi.add_apply, one_smul]; rw [add_assoc, zmod2_add_self, add_zero]
        rwa [this] at hsum
      exact hs_not_quad hh_q
  -- 3) s_val ≥ 1 (gate 0 is a product of two affines, hence quadratic!)
  have hs_pos : 1 ≤ s_val := by
    by_contra h0
    have hs0 : s_val = 0 := by omega
    have hL0 := gateLhs_mem_wireSpan C.program s
    have hR0 := gateRhs_mem_wireSpan C.program s
    have hws0 : wireSpan C.program 0 = D := by
      dsimp only [wireSpan]
      have hemp : {f : BFun n | ∃ i : Fin C.mcSize, i.val < 0 ∧ f = C.program.gateFun i} = ∅ := by
        ext f; simp
      rw [hemp, Submodule.span_empty, sup_bot_eq]
    change C.program.gateLhs s ∈ wireSpan C.program s_val at hL0
    change C.program.gateRhs s ∈ wireSpan C.program s_val at hR0
    rw [hs0, hws0] at hL0 hR0
    have hg0 : IsQuad (C.program.gateFun s) := by
      rw [MCProgram.gateFun_eq_mul]; exact isAffine_mul_isQuad hL0 hR0
    exact hs_not_quad hg0
  -- 4) For every t : Fin C.mcSize, define A_t = wireSpan C.program t.val ⊓ A!
  -- Every f ∈ wireSpan C.program t.val (which is ≤ S!) decomposes as α•h + P with P ∈ A_t (when t > s)
  -- or P ∈ A_t with α = 0 (when t ≤ s)!
  have hws_le_S : ∀ t : ℕ, wireSpan C.program t ≤ S := by
    intro t
    refine sup_le le_sup_left ?_
    rw [Submodule.span_le]
    rintro f ⟨i, _, rfl⟩
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, i.isLt, rfl⟩)
  have hws_before_s : ∀ t : ℕ, t ≤ s_val → wireSpan C.program t ≤ A := by
    intro t ht
    refine sup_le le_sup_left ?_
    rw [Submodule.span_le]
    rintro f ⟨i, hi, rfl⟩
    exact hS_quad_mem_A _ (Submodule.mem_sup_right (Submodule.subset_span ⟨i, i.isLt, rfl⟩))
      (hs_min i (lt_of_lt_of_le hi ht))
  have hws_after_s : ∀ t : ℕ, s_val < t →
      wireSpan C.program t = (wireSpan C.program t ⊓ A) ⊔ Submodule.span (ZMod 2) {h} := by
    intro t ht
    apply le_antisymm
    · intro f hf
      rcases hS_decomp f (hws_le_S t hf) with ⟨γ, q, hqA, rfl⟩
      have hh_in : h ∈ wireSpan C.program t :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨s, ht, rfl⟩)
      have hq_in : q ∈ wireSpan C.program t := by
        have := Submodule.add_mem _ hf (Submodule.smul_mem _ γ hh_in)
        have heq : (γ • h + q) + γ • h = q := by
          ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc γ * h x + q x + γ * h x = (γ * h x + γ * h x) + q x := by ring
            _ = q x := by rw [zmod2_add_self, zero_add]
        rwa [heq] at this
      exact Submodule.add_mem _
        (Submodule.mem_sup_right (Submodule.smul_mem _ γ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_left ⟨hq_in, hqA⟩)
    · refine sup_le inf_le_left ?_
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨s, ht, rfl⟩)
  -- For EVERY gate t : Fin C.mcSize, extract its canonical decomposition:
  -- gateLhs t = α_t • h + P_t, gateRhs t = β_t • h + Q_t, gateFun t = γ_t • h + q_t
  -- where P_t, Q_t ∈ wireSpan t ⊓ A, q_t ∈ A, and α_t = β_t = 0 whenever t ≤ s!
  have hgate_data : ∀ t : Fin C.mcSize,
      ∃ (α β γ : ZMod 2) (Pt Qt qt : BFun n),
        Pt ∈ wireSpan C.program t.val ⊓ A ∧
        Qt ∈ wireSpan C.program t.val ⊓ A ∧
        qt ∈ A ∧
        (t.val ≤ s_val → α = 0 ∧ β = 0) ∧
        C.program.gateLhs t = α • h + Pt ∧
        C.program.gateRhs t = β • h + Qt ∧
        C.program.gateFun t = γ • h + qt := by
    intro t
    have hgt_S : C.program.gateFun t ∈ S :=
      Submodule.mem_sup_right (Submodule.subset_span ⟨t, t.isLt, rfl⟩)
    rcases hS_decomp _ hgt_S with ⟨γ, qt, hqtA, hgt_eq⟩
    by_cases hle : t.val ≤ s_val
    · refine ⟨0, 0, γ, C.program.gateLhs t, C.program.gateRhs t, qt,
        ⟨gateLhs_mem_wireSpan C.program t, hws_before_s t.val hle (gateLhs_mem_wireSpan C.program t)⟩,
        ⟨gateRhs_mem_wireSpan C.program t, hws_before_s t.val hle (gateRhs_mem_wireSpan C.program t)⟩,
        hqtA, fun _ => ⟨rfl, rfl⟩, by simp, by simp, hgt_eq⟩
    · have hgt : s_val < t.val := by omega
      have hL := gateLhs_mem_wireSpan C.program t
      have hR := gateRhs_mem_wireSpan C.program t
      rw [hws_after_s t.val hgt] at hL hR
      rcases Submodule.mem_sup.mp hL with ⟨Pt, hPt, yL, hyL, hLeq⟩
      rw [Submodule.mem_span_singleton] at hyL; rcases hyL with ⟨α, rfl⟩
      rcases Submodule.mem_sup.mp hR with ⟨Qt, hQt, yR, hyR, hReq⟩
      rw [Submodule.mem_span_singleton] at hyR; rcases hyR with ⟨β, rfl⟩
      exact ⟨α, β, γ, Pt, Qt, qt, hPt, hQt, hqtA, fun h' => (hle h').elim,
        by rw [← hLeq, add_comm], by rw [← hReq, add_comm], hgt_eq⟩
  choose α β γ Pt Qt qt hPt hQt hqt hle0 hLeq hReq hgeq using hgate_data
  -- Note h = Pt s * Qt s!
  have hh_fac : h = Pt s * Qt s := by
    have h0 := hle0 s le_rfl
    have hmul := MCProgram.gateFun_eq_mul C.program s
    simp only [hLeq s, hReq s, h0.1, h0.2, zero_smul, zero_add] at hmul
    exact hmul
  -- Also qt s = 0 and γ s = 1!
  have hγs : γ s = 1 := by
    rcases zmod2_eq_zero_or_one (γ s) with h0 | h1
    · exfalso
      have heq := hgeq s; rw [h0, zero_smul, zero_add] at heq
      exact hh_not_A (by rw [show h = C.program.gateFun s from rfl, heq]; exact hqt s)
    · exact h1
  -- Key step: for ANY non-colliding index t (i.e. NOT (s_val ≤ t.val ∧ α t = 0 ∧ β t = 0 ∧ γ t = 1)),
  -- polarMat (qt t) lies in polarMat(wireSpan t ⊓ A) plus ONE rank-≤ 2 wedge!
  have hstep_noncoll : ∀ t : Fin C.mcSize,
      ¬ (s_val ≤ t.val ∧ α t = 0 ∧ β t = 0 ∧ γ t = 1) →
      ∃ u v : Vec n,
        polarMat (qt t) ∈ Submodule.map (polarMatLin n) (wireSpan C.program t.val ⊓ A) ⊔
          Submodule.span (ZMod 2) {wedgeMat u v} := by
    intro t hnc
    have hPt_q : IsQuad (Pt t) := hA_quad (hPt t).2
    have hQt_q : IsQuad (Qt t) := hA_quad (hQt t).2
    have hPs_q : IsQuad (Pt s) := hA_quad (hPt s).2
    have hQs_q : IsQuad (Qt s) := hA_quad (hQt s).2
    have hqt_q : IsQuad (qt t) := hA_quad (hqt t)
    -- Helper: from quadRank (qt t + c) ≤ 2 with c ∈ wireSpan t ⊓ A, get wedge u v!
    have from_rk2 : ∀ (rem : BFun n), rem ∈ wireSpan C.program t.val ⊓ A →
        quadRank (qt t + rem) ≤ 2 →
        ∃ u v : Vec n, polarMat (qt t) ∈ Submodule.map (polarMatLin n) (wireSpan C.program t.val ⊓ A) ⊔
          Submodule.span (ZMod 2) {wedgeMat u v} := by
      intro rem hrem hrk
      rcases exists_aff_mul_of_quadRank_le_two (isQuad_add hqt_q (hA_quad hrem.2)) hrk with
        ⟨u, v, gaff, hgaff, heq⟩
      refine ⟨u, v, ?_⟩
      have hpm : polarMat (qt t) + polarMat rem = wedgeMat u v := by
        have hf : qt t + rem = (fun x => (0 + dotProduct u x) * (0 + dotProduct v x)) + gaff :=
          funext fun x => by simpa [Pi.add_apply] using heq x
        rw [← polarMat_add, hf, polarMat_add, polarMat_aff_mul 0 0 u v,
          ((isAffine_iff_isQuad_polarMat_zero gaff).mp hgaff).2, add_zero]
      have hqt_pm : polarMat (qt t) = polarMat rem + wedgeMat u v := by
        rw [← hpm]
        ext a b; simp only [Matrix.add_apply]
        calc polarMat (qt t) a b = polarMat (qt t) a b + (polarMat rem a b + polarMat rem a b) := by
                rw [zmod2_add_self, add_zero]
          _ = polarMat rem a b + (polarMat (qt t) a b + polarMat rem a b) := by ring
      rw [hqt_pm]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨rem, hrem, rfl⟩)
        (Submodule.mem_sup_right (Submodule.subset_span rfl))
    -- Express qt t = (α t • h + Pt t) * (β t • h + Qt t) + γ t • h!
    have hqt_expr : qt t = (α t • h + Pt t) * (β t • h + Qt t) + γ t • h := by
      have hm := MCProgram.gateFun_eq_mul C.program t
      rw [hgeq t, hLeq t, hReq t] at hm
      ext x
      have hx := congr_fun hm x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      calc qt t x = (γ t * h x + qt t x) + γ t * h x := by
              calc qt t x = (γ t * h x + γ t * h x) + qt t x := by rw [zmod2_add_self, zero_add]
                _ = (γ t * h x + qt t x) + γ t * h x := by ring
        _ = (α t * h x + Pt t x) * (β t * h x + Qt t x) + γ t * h x := by rw [hx]
    by_cases hαβ : α t = 0 ∧ β t = 0
    · -- (α t, β t) = (0, 0): must have γ t = 0!
      have hγ0 : γ t = 0 := by
        by_cases hst : s_val ≤ t.val
        · rcases zmod2_eq_zero_or_one (γ t) with h0 | h1
          · exact h0
          · exact (hnc ⟨hst, hαβ.1, hαβ.2, h1⟩).elim
        · -- t < s, so gateFun t is quadratic! Thus γ t must be 0!
          rcases zmod2_eq_zero_or_one (γ t) with h0 | h1
          · exact h0
          · exfalso
            have hgq : IsQuad (C.program.gateFun t) := hs_min t (by omega)
            rw [hgeq t, h1, one_smul] at hgq
            have hh_q : IsQuad h := by
              have := isQuad_add hgq hqt_q
              have heq : h + qt t + qt t = h := by
                ext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
              rwa [heq] at this
            exact hs_not_quad hh_q
      simp only [hαβ.1, hαβ.2, hγ0, zero_smul, zero_add, add_zero] at hqt_expr
      rw [hqt_expr] at hqt_q
      rcases deg2_product_polar_rank_le_2 hPt_q hQt_q hqt_q with ⟨a, b, hrk⟩
      refine from_rk2 (a • Pt t + b • Qt t)
        (Submodule.add_mem _ (Submodule.smul_mem _ a (hPt t)) (Submodule.smul_mem _ b (hQt t))) ?_
      rw [hqt_expr, ← add_assoc]; exact hrk
    · -- (α t, β t) ≠ (0, 0): necessarily s_val < t.val, so Pt s, Qt s ∈ wireSpan t ⊓ A!
      have hgt : s_val < t.val := by
        by_contra hle; push Not at hle; exact hαβ (hle0 t hle)
      have hws_sub : wireSpan C.program s_val ≤ wireSpan C.program t.val := by
        refine sup_le le_sup_left ?_
        rw [Submodule.span_le]
        rintro f ⟨i, hi, rfl⟩
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, lt_trans hi hgt, rfl⟩)
      have hPs_in : Pt s ∈ wireSpan C.program t.val ⊓ A := ⟨hws_sub (hPt s).1, (hPt s).2⟩
      have hQs_in : Qt s ∈ wireSpan C.program t.val ⊓ A := ⟨hws_sub (hQt s).1, (hQt s).2⟩
      have hne : α t ≠ 0 ∨ β t ≠ 0 := by
        by_contra h0; push Not at h0; exact hαβ h0
      rw [hh_fac] at hqt_expr
      rw [hqt_expr] at hqt_q
      rcases nested_depth2_all_variants hPs_q hQs_q hPt_q hQt_q (α t) (β t) (γ t) hne hqt_q with
        ⟨c₁, c₂, c₃, c₄, hrk⟩
      refine from_rk2 (c₁ • Pt s + c₂ • Qt s + c₃ • Pt t + c₄ • Qt t)
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ c₁ hPs_in) (Submodule.smul_mem _ c₂ hQs_in))
          (Submodule.smul_mem _ c₃ (hPt t))) (Submodule.smul_mem _ c₄ (hQt t))) ?_
      rw [hqt_expr]
      have heq : (α t • (Pt s * Qt s) + Pt t) * (β t • (Pt s * Qt s) + Qt t) + γ t • (Pt s * Qt s) +
            (c₁ • Pt s + c₂ • Qt s + c₃ • Pt t + c₄ • Qt t) =
          (α t • (Pt s * Qt s) + Pt t) * (β t • (Pt s * Qt s) + Qt t) + γ t • (Pt s * Qt s) +
            c₁ • Pt s + c₂ • Qt s + c₃ • Pt t + c₄ • Qt t := by abel
      rw [heq]; exact hrk
  -- Now define the set K of colliding indices!
  let K : Finset (Fin C.mcSize) :=
    Finset.univ.filter fun t => s_val ≤ t.val ∧ α t = 0 ∧ β t = 0 ∧ γ t = 1
  have hs_in_K : s ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, (hle0 s le_rfl).1, (hle0 s le_rfl).2, hγs⟩
  -- Helper: inductively build polarMat(wireSpan t ⊓ A) from per-step wedge lists!
  -- Actually, even cleaner: directly split on K.card ≤ 2 vs K.card ≥ 3!
  by_cases hK2 : K.card ≤ 2
  · -- Subcases A & B: K.card ≤ 2!
    -- Every t ∉ K contributes 1 wedge; s contributes 0; if there is a 2nd t* ∈ K \ {s}, t* contributes 2 wedges!
    -- So total wedges ≤ (C.mcSize - K.card) + 2*(K.card - 1) ≤ C.mcSize = outDim F + 1!
    -- Even cleaner: build a Finset of ≤ C.mcSize wedges!
    -- Actually prove directly by induction on k ≤ C.mcSize that polarMat(wireSpan k ⊓ A) is contained in
    -- the span of a Finset of wedges of cardinality ≤ (if k ≤ s_val then k else if K_before_k.card ≤ 1 then k - 1 else k)!
    -- Wait: K_before k = K.filter (·.val < k)!
    -- Count of wedges needed up to step k:
    --   t < s (∉ K): +1
    --   t = s (∈ K, 1st in K): +0!
    --   t ∈ K \ {s} (2nd in K): +2!
    --   t > s, t ∉ K: +1!
    -- Check total at step k = C.mcSize:
    --   If K.card = 1: C.mcSize - 1 ≤ C.mcSize!
    --   If K.card = 2: (C.mcSize - 2) + 0 + 2 = C.mcSize!
    let stepCost (t : Fin C.mcSize) : ℕ :=
      if t = s then 0 else if t ∈ K then 2 else 1
    have hstep_wedges : ∀ t : Fin C.mcSize,
        ∃ L : List (Vec n × Vec n), L.length = stepCost t ∧
          polarMat (qt t) ∈ Submodule.map (polarMatLin n) (wireSpan C.program t.val ⊓ A) ⊔
            Submodule.span (ZMod 2) (Set.range fun p : Fin L.length => wedgeMat (L[p.val].1) (L[p.val].2)) := by
      intro t
      by_cases hts : t = s
      · subst hts
        refine ⟨[], by simp [stepCost], ?_⟩
        -- qt s = 0!
        have hqts0 : qt s = 0 := by
          have heq := hgeq s; rw [hγs, one_smul] at heq
          ext x
          have hx := congr_fun heq x
          simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
          calc qt s x = h x + (h x + qt s x) := by rw [← add_assoc, zmod2_add_self, zero_add]
            _ = h x + h x := by rw [← hx]
            _ = 0 := zmod2_add_self _
        rw [hqts0, polarMat_zero]; exact Submodule.zero_mem _
      · by_cases htK : t ∈ K
        · -- t ∈ K \ {s}: qt t = Pt t * Qt t + Pt s * Qt s! Use Theorem 3 (rank ≤ 4 → 2 wedges)!
          have hmemK := (Finset.mem_filter.mp htK).2
          have hgt : s_val < t.val := by
            have hne : t.val ≠ s_val := fun h' => hts (Fin.ext h')
            omega
          have hws_sub : wireSpan C.program s_val ≤ wireSpan C.program t.val := by
            refine sup_le le_sup_left ?_
            rw [Submodule.span_le]
            rintro f ⟨i, hi, rfl⟩
            exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, lt_trans hi hgt, rfl⟩)
          have hPs_in : Pt s ∈ wireSpan C.program t.val ⊓ A := ⟨hws_sub (hPt s).1, (hPt s).2⟩
          have hQs_in : Qt s ∈ wireSpan C.program t.val ⊓ A := ⟨hws_sub (hQt s).1, (hQt s).2⟩
          have hqt_eq : qt t = Pt s * Qt s + Pt t * Qt t := by
            have hm := MCProgram.gateFun_eq_mul C.program t
            simp only [hgeq t, hLeq t, hReq t, hmemK.2.1, hmemK.2.2.1, hmemK.2.2.2,
              zero_smul, zero_add, one_smul, hh_fac] at hm
            ext x
            have hx := congr_fun hm x
            simp only [Pi.add_apply, Pi.mul_apply] at hx ⊢
            calc qt t x = Pt s x * Qt s x + (Pt s x * Qt s x + qt t x) := by
                    rw [← add_assoc, zmod2_add_self, zero_add]
              _ = Pt s x * Qt s x + Pt t x * Qt t x := by rw [hx]
          have hqt_q : IsQuad (Pt s * Qt s + Pt t * Qt t) := by rw [← hqt_eq]; exact hA_quad (hqt t)
          rcases two_product_sum_polar_rank_le_4 (hA_quad (hPt s).2) (hA_quad (hQt s).2)
            (hA_quad (hPt t).2) (hA_quad (hQt t).2) hqt_q with ⟨c₁, c₂, c₃, c₄, hrk⟩
          let rem : BFun n := c₁ • Pt s + c₂ • Qt s + c₃ • Pt t + c₄ • Qt t
          have hrem_in : rem ∈ wireSpan C.program t.val ⊓ A :=
            Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ c₁ hPs_in) (Submodule.smul_mem _ c₂ hQs_in))
              (Submodule.smul_mem _ c₃ (hPt t))) (Submodule.smul_mem _ c₄ (hQt t))
          have hrk' : quadRank (qt t + rem) ≤ 4 := by
            rw [hqt_eq]
            have : Pt s * Qt s + Pt t * Qt t + rem =
                Pt s * Qt s + Pt t * Qt t + c₁ • Pt s + c₂ • Qt s + c₃ • Pt t + c₄ • Qt t := by
              dsimp only [rem]; abel
            rw [this]; exact hrk
          rcases exists_two_aff_mul_of_quadRank_le_four
            (isQuad_add (hA_quad (hqt t)) (hA_quad hrem_in.2)) hrk' with
            ⟨u₁, v₁, u₂, v₂, gaff, hgaff, heq⟩
          refine ⟨[(u₁, v₁), (u₂, v₂)], by simp [stepCost, hts, htK], ?_⟩
          have hpm : polarMat (qt t) + polarMat rem = wedgeMat u₁ v₁ + wedgeMat u₂ v₂ := by
            have hf : qt t + rem =
                ((fun x => (0 + dotProduct u₁ x) * (0 + dotProduct v₁ x)) +
                 (fun x => (0 + dotProduct u₂ x) * (0 + dotProduct v₂ x))) + gaff :=
              funext fun x => by simpa [Pi.add_apply] using heq x
            rw [← polarMat_add, hf, polarMat_add, polarMat_add, polarMat_aff_mul 0 0 u₁ v₁,
              polarMat_aff_mul 0 0 u₂ v₂, ((isAffine_iff_isQuad_polarMat_zero gaff).mp hgaff).2, add_zero]
          have hqt_pm : polarMat (qt t) = polarMat rem + (wedgeMat u₁ v₁ + wedgeMat u₂ v₂) := by
            rw [← hpm]; ext a b; simp only [Matrix.add_apply]
            calc polarMat (qt t) a b = polarMat (qt t) a b + (polarMat rem a b + polarMat rem a b) := by
                    rw [zmod2_add_self, add_zero]
              _ = polarMat rem a b + (polarMat (qt t) a b + polarMat rem a b) := by ring
          rw [hqt_pm]
          refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨rem, hrem_in, rfl⟩)
            (Submodule.mem_sup_right (Submodule.add_mem _ ?_ ?_))
          · exact Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩
          · exact Submodule.subset_span ⟨⟨1, by simp⟩, rfl⟩
        · -- t ∉ K: 1 wedge from hstep_noncoll!
          have hnc : ¬ (s_val ≤ t.val ∧ α t = 0 ∧ β t = 0 ∧ γ t = 1) := by
            intro hcond; exact htK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩)
          rcases hstep_noncoll t hnc with ⟨u, v, hmem⟩
          refine ⟨[(u, v)], by simp [stepCost, hts, htK], ?_⟩
          have hle : Submodule.span (ZMod 2) {wedgeMat u v} ≤
              Submodule.span (ZMod 2) (Set.range fun p : Fin [(u, v)].length => wedgeMat ([(u, v)][p.val].1) ([(u, v)][p.val].2)) := by
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩
          exact sup_le_sup_left hle _ hmem
    choose L hLlen hLmem using hstep_wedges
    -- Concatenate all L t for t : Fin C.mcSize!
    let allL : List (Vec n × Vec n) := (List.finRange C.mcSize).flatMap L
    have hallL_len : allL.length ≤ C.mcSize := by
      have hsum_len : allL.length = ∑ t : Fin C.mcSize, stepCost t := by
        dsimp only [allL]
        rw [List.length_flatMap, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun t _ => hLlen t
      rw [hsum_len]
      -- ∑ t, stepCost t = (C.mcSize - K.card) + 2*(K.card - 1) ≤ C.mcSize since K.card ≤ 2 and s ∈ K!
      have hsK_pos : 1 ≤ K.card := Finset.card_pos.mpr ⟨s, hs_in_K⟩
      have hsc : ∑ t : Fin C.mcSize, stepCost t =
          (Finset.univ.filter fun t => t ∉ K).card + 2 * (K.erase s).card := by
        have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin C.mcSize)))
          (p := fun t => t ∈ K) (f := stepCost)
        rw [← hsplit]
        have h1 : (∑ t ∈ Finset.univ.filter (fun t => t ∉ K), stepCost t) =
            (Finset.univ.filter fun t => t ∉ K).card := by
          trans (∑ _t ∈ Finset.univ.filter (fun t => t ∉ K), 1)
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hntK : t ∉ K := (Finset.mem_filter.mp ht).2
            have hnts : t ≠ s := fun h' => hntK (h' ▸ hs_in_K)
            simp [stepCost, hnts, hntK]
          · simp
        have h2 : (∑ t ∈ Finset.univ.filter (fun t => t ∈ K), stepCost t) = 2 * (K.erase s).card := by
          have hfilt : Finset.univ.filter (fun t : Fin C.mcSize => t ∈ K) = K := by ext t; simp
          rw [hfilt, ← Finset.add_sum_erase K stepCost hs_in_K]
          have hs0 : stepCost s = 0 := by simp [stepCost]
          rw [hs0, zero_add]
          trans (∑ _t ∈ K.erase s, 2)
          · refine Finset.sum_congr rfl fun t ht => ?_
            have hne : t ≠ s := (Finset.mem_erase.mp ht).1
            have htk : t ∈ K := (Finset.mem_erase.mp ht).2
            simp [stepCost, hne, htk]
          · simp [mul_comm]
        rw [h1, h2, add_comm]
      have htot : (Finset.univ.filter fun t : Fin C.mcSize => t ∈ K).card +
          (Finset.univ.filter fun t : Fin C.mcSize => t ∉ K).card = C.mcSize := by
        simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin C.mcSize))) (p := fun t => t ∈ K)
      have hfilt_eq : (Finset.univ.filter fun t : Fin C.mcSize => t ∈ K) = K := by ext t; simp
      rw [hfilt_eq] at htot
      have herase : (K.erase s).card + 1 = K.card := Finset.card_erase_add_one hs_in_K
      omega
    -- Show polarMat(wireSpan k ⊓ A) ≤ W_all := span {wedgeMat p.1 p.2 | p ∈ allL} by induction on k!
    let W_all : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
      Submodule.span (ZMod 2) (Set.range fun r : Fin allL.length => wedgeMat (allL[r.val].1) (allL[r.val].2))
    have hL_in_Wall : ∀ t : Fin C.mcSize,
        Submodule.span (ZMod 2) (Set.range fun p : Fin (L t).length => wedgeMat ((L t)[p.val].1) ((L t)[p.val].2)) ≤ W_all := by
      intro t
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      have hmem : (L t)[p.val] ∈ allL := by
        dsimp only [allL]
        rw [List.mem_flatMap]
        exact ⟨t, List.mem_finRange t, List.getElem_mem p.isLt⟩
      rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget⟩
      exact Submodule.subset_span ⟨⟨idx, hidx⟩, by dsimp only; rw [hget]⟩
    have hind_A : ∀ k : ℕ, k ≤ C.mcSize →
        Submodule.map (polarMatLin n) (wireSpan C.program k ⊓ A) ≤ W_all := by
      intro k
      induction k with
      | zero =>
          intro _
          have hws0 : wireSpan C.program 0 = D := by
            dsimp only [wireSpan]
            have hemp : {f : BFun n | ∃ i : Fin C.mcSize, i.val < 0 ∧ f = C.program.gateFun i} = ∅ := by
              ext f; simp
            rw [hemp, Submodule.span_empty, sup_bot_eq]
          rw [hws0, Submodule.map_le_iff_le_comap]
          intro f hf
          change polarMat f ∈ W_all
          rw [((isAffine_iff_isQuad_polarMat_zero f).mp hf.1).2]
          exact Submodule.zero_mem _
      | succ k ih =>
          intro hle
          have ih' := ih (Nat.le_of_succ_le hle)
          let kfin : Fin C.mcSize := ⟨k, hle⟩
          -- Every f ∈ wireSpan (k + 1) ⊓ A is in (wireSpan k ⊓ A) + span{qt kfin}!
          have hstep_A : wireSpan C.program (k + 1) ⊓ A ≤
              (wireSpan C.program k ⊓ A) ⊔ Submodule.span (ZMod 2) {qt kfin} := by
            intro f ⟨hf_ws, hf_A⟩
            -- Decompose hf_ws ∈ wireSpan (k + 1) = wireSpan k ⊔ span{gateFun kfin}!
            have hws_succ : wireSpan C.program (k + 1) =
                wireSpan C.program k ⊔ Submodule.span (ZMod 2) {C.program.gateFun kfin} := by
              apply le_antisymm
              · refine sup_le (le_trans le_sup_left le_sup_left) ?_
                rw [Submodule.span_le]
                rintro g ⟨i, hi, rfl⟩
                by_cases hilt : i.val < k
                · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hilt, rfl⟩))
                · have hieq : i = kfin := Fin.ext (show i.val = k by omega)
                  rw [hieq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
              · refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
                    (Submodule.mem_sup_right (Submodule.subset_span ⟨kfin, Nat.lt_succ_self k, rfl⟩))))
                refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
                rintro g ⟨i, hi, rfl⟩
                exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, Nat.lt_succ_of_lt hi, rfl⟩)
            rw [hws_succ] at hf_ws
            rcases Submodule.mem_sup.mp hf_ws with ⟨g, hg_k, y, hy, rfl⟩
            rw [Submodule.mem_span_singleton] at hy
            rcases hy with ⟨c, rfl⟩
            -- Now g + c • gateFun kfin ∈ A, and gateFun kfin = γ kfin • h + qt kfin!
            -- So g + c • γ kfin • h ∈ A, meaning g' := g + c • qt kfin? No, g + c • (γ kfin • h) ∈ A!
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · simp only [zero_smul, add_zero] at hf_A ⊢
              exact Submodule.mem_sup_left ⟨hg_k, hf_A⟩
            · rw [one_smul] at hf_A ⊢
              rw [hgeq kfin] at hf_A ⊢
              -- g + (γ kfin • h + qt kfin) ∈ A, and qt kfin ∈ A, so g + γ kfin • h ∈ A!
              have hgh_A : g + γ kfin • h ∈ A := by
                have := Submodule.add_mem A hf_A (hqt kfin)
                have heq : g + (γ kfin • h + qt kfin) + qt kfin = g + γ kfin • h := by
                  ext x; simp only [Pi.add_apply]; rw [add_assoc, add_assoc, zmod2_add_self, add_zero]
                rwa [heq] at this
              -- Check whether k < s_val, k = s_val, or s_val < k!
              by_cases hks : k ≤ s_val
              · -- Then wireSpan k ≤ A, so g ∈ A! Thus γ kfin • h ∈ A, forcing γ kfin = 0!
                have hgA : g ∈ A := hws_before_s k hks hg_k
                have hγhA : γ kfin • h ∈ A := by
                  have := Submodule.add_mem A hgh_A hgA
                  have heq : g + γ kfin • h + g = γ kfin • h := by
                    ext x; simp only [Pi.add_apply]
                    calc g x + (γ kfin • h) x + g x = (g x + g x) + (γ kfin • h) x := by ring
                      _ = (γ kfin • h) x := by rw [zmod2_add_self, zero_add]
                  rwa [heq] at this
                have hγ0 : γ kfin = 0 := by
                  rcases zmod2_eq_zero_or_one (γ kfin) with h0 | h1
                  · exact h0
                  · rw [h1, one_smul] at hγhA; exact (hh_not_A hγhA).elim
                rw [hγ0, zero_smul, zero_add]
                exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hg_k, hgA⟩)
                  (Submodule.mem_sup_right (Submodule.subset_span rfl))
              · -- s_val < k: h ∈ wireSpan k, so g + γ kfin • h ∈ wireSpan k ⊓ A!
                have hh_k : h ∈ wireSpan C.program k :=
                  Submodule.mem_sup_right (Submodule.subset_span ⟨s, show s_val < k by omega, rfl⟩)
                have hgh_k : g + γ kfin • h ∈ wireSpan C.program k :=
                  Submodule.add_mem _ hg_k (Submodule.smul_mem _ _ hh_k)
                have hrew : g + (γ kfin • h + qt kfin) = (g + γ kfin • h) + qt kfin := (add_assoc _ _ _).symm
                rw [hrew]
                exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hgh_k, hgh_A⟩)
                  (Submodule.mem_sup_right (Submodule.subset_span rfl))
          refine le_trans (Submodule.map_mono hstep_A) ?_
          rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
          refine sup_le ih' ?_
          rw [Submodule.span_le, Set.singleton_subset_iff]
          exact sup_le ih' (hL_in_Wall kfin) (hLmem kfin)
    -- At k = C.mcSize: A = S ⊓ A = wireSpan C.mcSize ⊓ A, so polarMat(F j) ∈ W_all!
    have hqmc_all : HasDepth1QMC F allL.length := by
      rw [hasDepth1QMC_iff_polarMat_span hF]
      refine ⟨fun r => allL[r.val].1, fun r => allL[r.val].2, fun j => ?_⟩
      have hFj_mem : F j ∈ wireSpan C.program C.mcSize ⊓ A :=
        ⟨hA_le_S (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)),
         Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)⟩
      exact hind_A C.mcSize le_rfl ⟨F j, hFj_mem, rfl⟩
    exact pad_qmc (le_trans hallL_len hsize) hqmc_all
  · -- Subcase C: K.card ≥ 3!!
    -- Since every t ∈ K has s_val ≤ t.val < C.mcSize = outDim F + 1 ≤ 5, we get s_val ≤ 2!
    have hK_ge_3 : 3 ≤ K.card := by omega
    have hK_sub : K.card ≤ C.mcSize - s_val := by
      have h1 : K ⊆ Finset.univ.filter (fun t : Fin C.mcSize => s_val ≤ t.val) := by
        intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
      have h2 : (Finset.univ.filter (fun t : Fin C.mcSize => s_val ≤ t.val)).card = C.mcSize - s_val := by
        have hbij : (Finset.univ.filter (fun t : Fin C.mcSize => s_val ≤ t.val)).card =
            (Finset.Ico s_val C.mcSize).card := by
          refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
          · intro t ht; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩
          · intro t₁ _ t₂ _ heq; exact Fin.ext heq
          · intro b hb; rw [Finset.mem_Ico] at hb
            exact ⟨⟨b, hb.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      exact (Finset.card_le_card h1).trans_eq h2
    have hs_le_2 : s_val ≤ 2 := by omega
    -- Show h = Pt s * Qt s has a quadratic shift qstar with STRICT > 1/2 bias!
    have hex_qstar : ∃ qstar : BFun n, IsQuad qstar ∧ (2 : ℤ) ^ n < 2 * |biasSum (h + qstar)| := by
      have hPs_q : IsQuad (Pt s) := hA_quad (hPt s).2
      have hQs_q : IsQuad (Qt s) := hA_quad (hQt s).2
      have hws_dim : ∃ (R₀ R₁ : BFun n), IsQuad R₀ ∧ IsQuad R₁ ∧ quadRank R₀ ≤ 2 ∧ quadRank R₁ ≤ 2 ∧
          ∀ f ∈ wireSpan C.program s_val, ∃ (a b : ZMod 2), IsAffine (f + a • R₀ + b • R₁) := by
        -- Gate 0 is a product of two affines (quadRank ≤ 2)!
        have h0_lt : 0 < C.mcSize := by omega
        let g0 : BFun n := C.program.gateFun ⟨0, h0_lt⟩
        have hg0_L : IsAffine (C.program.gateLhs ⟨0, h0_lt⟩) := by
          have hm := gateLhs_mem_wireSpan C.program ⟨0, h0_lt⟩
          have hws0 : wireSpan C.program 0 = D := by
            dsimp only [wireSpan]
            have hemp : {f : BFun n | ∃ i : Fin C.mcSize, i.val < 0 ∧ f = C.program.gateFun i} = ∅ := by ext f; simp
            rw [hemp, Submodule.span_empty, sup_bot_eq]
          rwa [hws0] at hm
        have hg0_R : IsAffine (C.program.gateRhs ⟨0, h0_lt⟩) := by
          have hm := gateRhs_mem_wireSpan C.program ⟨0, h0_lt⟩
          have hws0 : wireSpan C.program 0 = D := by
            dsimp only [wireSpan]
            have hemp : {f : BFun n | ∃ i : Fin C.mcSize, i.val < 0 ∧ f = C.program.gateFun i} = ∅ := by ext f; simp
            rw [hemp, Submodule.span_empty, sup_bot_eq]
          rwa [hws0] at hm
        have hg0_q : IsQuad g0 := by dsimp only [g0]; rw [MCProgram.gateFun_eq_mul]; exact isAffine_mul_isQuad hg0_L hg0_R
        have hg0_rk : quadRank g0 ≤ 2 := by
          rcases hg0_L with ⟨c₁, u₁, hL⟩; rcases hg0_R with ⟨c₂, u₂, hR⟩
          have hgf : g0 = fun x => (c₁ + dotProduct u₁ x) * (c₂ + dotProduct u₂ x) := by
            ext x; dsimp only [g0]; rw [MCProgram.gateFun_eq_mul]; simp [Pi.mul_apply, hL x, hR x]
          have hpm : polarMat g0 = wedgeMat u₁ u₂ := by rw [hgf]; exact polarMat_aff_mul c₁ c₂ u₁ u₂
          -- wedgeMat u₁ u₂ has rank ≤ 2!
          unfold quadRank; rw [hpm]
          have hle : LinearMap.range (wedgeMat u₁ u₂).mulVecLin ≤ Submodule.span (ZMod 2) {u₁, u₂} := by
            rintro y ⟨x, rfl⟩
            have hmv : (wedgeMat u₁ u₂).mulVec x = (dotProduct u₂ x) • u₁ + (dotProduct u₁ x) • u₂ := by
              ext a; simp only [Matrix.mulVec, dotProduct, wedgeMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => by ring
            change (wedgeMat u₁ u₂).mulVec x ∈ Submodule.span (ZMod 2) {u₁, u₂}
            rw [hmv]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          calc (wedgeMat u₁ u₂).rank ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u₁, u₂}) :=
                Submodule.finrank_mono hle
            _ ≤ 2 := by
                have hsp : Submodule.span (ZMod 2) {u₁, u₂} = Submodule.span (ZMod 2) (Set.range ![u₁, u₂]) := by
                  congr 1; ext w; simp [Set.range, Fin.exists_fin_two, eq_comm]
                rw [hsp]
                calc Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![u₁, u₂]))
                    ≤ (Set.range ![u₁, u₂]).toFinset.card := finrank_span_le_card _
                  _ ≤ Fintype.card (Fin 2) := by rw [Set.toFinset_range]; exact Finset.card_image_le
                  _ = 2 := Fintype.card_fin 2
        rcases (show s_val = 1 ∨ s_val = 2 by omega) with hs1 | hs2
        · -- s_val = 1: wireSpan 1 = D ⊔ span{g0}!
          refine ⟨g0, 0, hg0_q, isQuad_zero, hg0_rk, by simp [quadRank, polarMat_zero], fun f hf => ?_⟩
          rw [hs1] at hf
          rcases Submodule.mem_sup.mp hf with ⟨aff, haff, y, hy, rfl⟩
          have hsp1 : Submodule.span (ZMod 2) {g | ∃ i : Fin C.mcSize, i.val < 1 ∧ g = C.program.gateFun i} =
              Submodule.span (ZMod 2) {g0} := by
            congr 1; ext g; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · rintro ⟨i, hi, rfl⟩; have : i = ⟨0, h0_lt⟩ := Fin.ext (show i.val = 0 by omega); rw [this]
            · rintro rfl; exact ⟨⟨0, h0_lt⟩, Nat.zero_lt_one, rfl⟩
          rw [hsp1, Submodule.mem_span_singleton] at hy
          rcases hy with ⟨a, rfl⟩
          refine ⟨a, 0, ?_⟩
          have heq : aff + a • g0 + a • g0 + (0 : ZMod 2) • (0 : BFun n) = aff := by
            ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
            rw [add_assoc, zmod2_add_self, add_zero]
          rw [heq]; exact haff
        · -- s_val = 2: wireSpan 2 = D ⊔ span{g0, g1}, where g1 is quadratic and by Theorem 1,
          -- g1 + c•g0 has quadRank ≤ 2!
          have h1_lt : 1 < C.mcSize := by omega
          let g1 : BFun n := C.program.gateFun ⟨1, h1_lt⟩
          have hg1_q : IsQuad g1 := hs_min ⟨1, h1_lt⟩ (show 1 < s_val by omega)
          have hg1_L : C.program.gateLhs ⟨1, h1_lt⟩ ∈ wireSpan C.program 1 := gateLhs_mem_wireSpan C.program ⟨1, h1_lt⟩
          have hg1_R : C.program.gateRhs ⟨1, h1_lt⟩ ∈ wireSpan C.program 1 := gateRhs_mem_wireSpan C.program ⟨1, h1_lt⟩
          have hws1_q : ∀ f ∈ wireSpan C.program 1, ∃ (c : ZMod 2), IsAffine (f + c • g0) := by
            intro f hf
            rcases Submodule.mem_sup.mp hf with ⟨aff, haff, y, hy, rfl⟩
            have hsp1 : Submodule.span (ZMod 2) {g | ∃ i : Fin C.mcSize, i.val < 1 ∧ g = C.program.gateFun i} =
                Submodule.span (ZMod 2) {g0} := by
              congr 1; ext g; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
              constructor
              · rintro ⟨i, hi, rfl⟩; have : i = ⟨0, h0_lt⟩ := Fin.ext (show i.val = 0 by omega); rw [this]
              · rintro rfl; exact ⟨⟨0, h0_lt⟩, Nat.zero_lt_one, rfl⟩
            rw [hsp1, Submodule.mem_span_singleton] at hy
            rcases hy with ⟨c, rfl⟩
            refine ⟨c, ?_⟩
            have heq : aff + c • g0 + c • g0 = aff := by
              ext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
            rw [heq]; exact haff
          rcases hws1_q _ hg1_L with ⟨cL, haffL⟩
          rcases hws1_q _ hg1_R with ⟨cR, haffR⟩
          have hLq : IsQuad (C.program.gateLhs ⟨1, h1_lt⟩) := by
            have := isQuad_add (isQuad_of_isAffine haffL) (isQuad_smul cL hg0_q)
            have heq : C.program.gateLhs ⟨1, h1_lt⟩ + cL • g0 + cL • g0 = C.program.gateLhs ⟨1, h1_lt⟩ := by
              ext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
            rwa [heq] at this
          have hRq : IsQuad (C.program.gateRhs ⟨1, h1_lt⟩) := by
            have := isQuad_add (isQuad_of_isAffine haffR) (isQuad_smul cR hg0_q)
            have heq : C.program.gateRhs ⟨1, h1_lt⟩ + cR • g0 + cR • g0 = C.program.gateRhs ⟨1, h1_lt⟩ := by
              ext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
            rwa [heq] at this
          have hg1_mul : g1 = C.program.gateLhs ⟨1, h1_lt⟩ * C.program.gateRhs ⟨1, h1_lt⟩ :=
            MCProgram.gateFun_eq_mul C.program ⟨1, h1_lt⟩
          rcases deg2_product_polar_rank_le_2 hLq hRq (hg1_mul ▸ hg1_q) with ⟨a, b, hrk⟩
          -- Let R₁ := g1 + (a*cL + b*cR) • g0! Then polarMat R₁ = polarMat (g1 + a•L + b•R) has rank ≤ 2!
          let c0 : ZMod 2 := a * cL + b * cR
          let R₁ : BFun n := g1 + c0 • g0
          have hR₁_q : IsQuad R₁ := isQuad_add hg1_q (isQuad_smul c0 hg0_q)
          have hR₁_rk : quadRank R₁ ≤ 2 := by
            have hpm : polarMat R₁ = polarMat (C.program.gateLhs ⟨1, h1_lt⟩ * C.program.gateRhs ⟨1, h1_lt⟩ +
                a • C.program.gateLhs ⟨1, h1_lt⟩ + b • C.program.gateRhs ⟨1, h1_lt⟩) := by
              have hLa : polarMat (C.program.gateLhs ⟨1, h1_lt⟩) = cL • polarMat g0 := by
                have h0 := ((isAffine_iff_isQuad_polarMat_zero _).mp haffL).2
                rw [polarMat_add, polarMat_smul] at h0
                ext p q
                have hpq := congr_fun (congr_fun h0 p) q
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hpq ⊢
                calc polarMat (C.program.gateLhs ⟨1, h1_lt⟩) p q
                    = (polarMat (C.program.gateLhs ⟨1, h1_lt⟩) p q + cL * polarMat g0 p q) + cL * polarMat g0 p q := by
                        rw [add_assoc, zmod2_add_self, add_zero]
                  _ = cL * polarMat g0 p q := by rw [hpq, zero_add]
              have hRa : polarMat (C.program.gateRhs ⟨1, h1_lt⟩) = cR • polarMat g0 := by
                have h0 := ((isAffine_iff_isQuad_polarMat_zero _).mp haffR).2
                rw [polarMat_add, polarMat_smul] at h0
                ext p q
                have hpq := congr_fun (congr_fun h0 p) q
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hpq ⊢
                calc polarMat (C.program.gateRhs ⟨1, h1_lt⟩) p q
                    = (polarMat (C.program.gateRhs ⟨1, h1_lt⟩) p q + cR * polarMat g0 p q) + cR * polarMat g0 p q := by
                        rw [add_assoc, zmod2_add_self, add_zero]
                  _ = cR * polarMat g0 p q := by rw [hpq, zero_add]
              dsimp only [R₁, c0]
              rw [← hg1_mul]
              simp only [polarMat_add, polarMat_smul, hLa, hRa]
              ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            unfold quadRank at hrk ⊢; rw [hpm]; exact hrk
          refine ⟨g0, R₁, hg0_q, hR₁_q, hg0_rk, hR₁_rk, fun f hf => ?_⟩
          rw [hs2] at hf
          rcases Submodule.mem_sup.mp hf with ⟨aff, haff, y, hy, rfl⟩
          have hsp2 : Submodule.span (ZMod 2) {g | ∃ i : Fin C.mcSize, i.val < 2 ∧ g = C.program.gateFun i} =
              Submodule.span (ZMod 2) {g0, g1} := by
            congr 1; ext g; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨i, hi, rfl⟩
              rcases (show i.val = 0 ∨ i.val = 1 by omega) with h0 | h1
              · left; congr 1; exact Fin.ext h0
              · right; congr 1; exact Fin.ext h1
            · rintro (rfl | rfl)
              · exact ⟨⟨0, h0_lt⟩, show 0 < 2 by decide, rfl⟩
              · exact ⟨⟨1, h1_lt⟩, show 1 < 2 by decide, rfl⟩
          rw [hsp2, Submodule.mem_span_pair] at hy
          rcases hy with ⟨d0, d1, rfl⟩
          refine ⟨d0 + d1 * c0, d1, ?_⟩
          have heq : aff + (d0 • g0 + d1 • g1) + (d0 + d1 * c0) • g0 + d1 • R₁ = aff := by
            ext x; simp only [R₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h2 : (2 : ZMod 2) = 0 := rfl
            calc aff x + (d0 * g0 x + d1 * g1 x) + (d0 + d1 * c0) * g0 x + d1 * (g1 x + c0 * g0 x)
                = aff x + 2 * (d0 * g0 x + d1 * g1 x + d1 * c0 * g0 x) := by ring
              _ = aff x := by rw [h2, zero_mul, add_zero]
          rw [heq]; exact haff
      -- Now use R₀, R₁ (both rank ≤ 2) and the 1-line trick P*Q = P*(P+Q+1) to show h = P' * Q'
      -- with either an affine factor or both factors rank ≤ 2!
      rcases hws_dim with ⟨R₀, R₁, hR₀_q, hR₁_q, hR₀_rk, hR₁_rk, hspan2⟩
      rcases hspan2 (Pt s) (hPt s).1 with ⟨a₀, a₁, hPa⟩
      rcases hspan2 (Qt s) (hQt s).1 with ⟨b₀, b₁, hQa⟩
      have hpm_P : polarMat (Pt s) = a₀ • polarMat R₀ + a₁ • polarMat R₁ := by
        have h0 := ((isAffine_iff_isQuad_polarMat_zero _).mp hPa).2
        rw [polarMat_add, polarMat_add, polarMat_smul, polarMat_smul] at h0
        ext p q
        have hpq := congr_fun (congr_fun h0 p) q
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hpq ⊢
        calc polarMat (Pt s) p q
            = (polarMat (Pt s) p q + a₀ * polarMat R₀ p q + a₁ * polarMat R₁ p q) +
              (a₀ * polarMat R₀ p q + a₁ * polarMat R₁ p q) := by
                have h2 : (2 : ZMod 2) = 0 := rfl
                calc polarMat (Pt s) p q = polarMat (Pt s) p q + 2 * (a₀ * polarMat R₀ p q + a₁ * polarMat R₁ p q) := by
                        rw [h2, zero_mul, add_zero]
                  _ = _ := by ring
          _ = a₀ * polarMat R₀ p q + a₁ * polarMat R₁ p q := by rw [hpq, zero_add]
      have hpm_Q : polarMat (Qt s) = b₀ • polarMat R₀ + b₁ • polarMat R₁ := by
        have h0 := ((isAffine_iff_isQuad_polarMat_zero _).mp hQa).2
        rw [polarMat_add, polarMat_add, polarMat_smul, polarMat_smul] at h0
        ext p q
        have hpq := congr_fun (congr_fun h0 p) q
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hpq ⊢
        calc polarMat (Qt s) p q
            = (polarMat (Qt s) p q + b₀ * polarMat R₀ p q + b₁ * polarMat R₁ p q) +
              (b₀ * polarMat R₀ p q + b₁ * polarMat R₁ p q) := by
                have h2 : (2 : ZMod 2) = 0 := rfl
                calc polarMat (Qt s) p q = polarMat (Qt s) p q + 2 * (b₀ * polarMat R₀ p q + b₁ * polarMat R₁ p q) := by
                        rw [h2, zero_mul, add_zero]
                  _ = _ := by ring
          _ = b₀ * polarMat R₀ p q + b₁ * polarMat R₁ p q := by rw [hpq, zero_add]
      have rk_from_ab : ∀ {f : BFun n}, polarMat f = (0 : ZMod 2) • polarMat R₀ + (0 : ZMod 2) • polarMat R₁ → quadRank f ≤ 2 := by
        intro f hf; unfold quadRank; rw [hf, zero_smul, zero_smul, add_zero, Matrix.rank_zero]; exact Nat.zero_le _
      have rk_from_10 : ∀ {f : BFun n}, polarMat f = (1 : ZMod 2) • polarMat R₀ + (0 : ZMod 2) • polarMat R₁ → quadRank f ≤ 2 := by
        intro f hf; unfold quadRank; rw [hf]; simpa [quadRank] using hR₀_rk
      have rk_from_01 : ∀ {f : BFun n}, polarMat f = (0 : ZMod 2) • polarMat R₀ + (1 : ZMod 2) • polarMat R₁ → quadRank f ≤ 2 := by
        intro f hf; unfold quadRank; rw [hf]; simpa [quadRank] using hR₁_rk
      -- Helper for P * Q = P * (P + Q + 1) and P * Q = (P + Q + 1) * Q!
      have hmul_flipR : Pt s * Qt s = Pt s * (Pt s + Qt s + fun _ => 1) := by
        ext x; simp only [Pi.mul_apply, Pi.add_apply]
        have : ∀ a b : ZMod 2, a * b = a * (a + b + 1) := by intro a b; fin_cases a <;> fin_cases b <;> decide
        exact this (Pt s x) (Qt s x)
      have hmul_flipL : Pt s * Qt s = (Pt s + Qt s + fun _ => 1) * Qt s := by
        ext x; simp only [Pi.mul_apply, Pi.add_apply]
        have : ∀ a b : ZMod 2, a * b = (a + b + 1) * b := by intro a b; fin_cases a <;> fin_cases b <;> decide
        exact this (Pt s x) (Qt s x)
      have hPQ1_q : IsQuad (Pt s + Qt s + fun _ => 1) := isQuad_add (isQuad_add hPs_q hQs_q) (isQuad_const 1)
      have hPQ1_pm : polarMat (Pt s + Qt s + fun _ => 1) = (a₀ + b₀) • polarMat R₀ + (a₁ + b₁) • polarMat R₁ := by
        rw [polarMat_add, polarMat_add, ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const 1)).2,
          add_zero, hpm_P, hpm_Q]
        ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hh_fac]
      -- Case split on (a₀, a₁, b₀, b₁) ∈ (ZMod 2)^4 — every single one of the 16 cases falls cleanly!
      rcases zmod2_eq_zero_or_one a₀ with rfl | rfl <;> rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b₀ with rfl | rfl <;> rcases zmod2_eq_zero_or_one b₁ with rfl | rfl
      -- (0,0,*,*): Pt s is affine!
      · exact aff_mul_quad_strict_bias ((isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hPs_q, by simpa using hpm_P⟩) hQs_q
      · exact aff_mul_quad_strict_bias ((isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hPs_q, by simpa using hpm_P⟩) hQs_q
      · exact aff_mul_quad_strict_bias ((isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hPs_q, by simpa using hpm_P⟩) hQs_q
      · exact aff_mul_quad_strict_bias ((isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hPs_q, by simpa using hpm_P⟩) hQs_q
      -- (0,1,*,*): Pt s has rank ≤ 2!
      · exact rank_le_2_product_strict_bias hPs_q hQs_q (rk_from_01 hpm_P) (rk_from_ab hpm_Q)
      · exact rank_le_2_product_strict_bias hPs_q hQs_q (rk_from_01 hpm_P) (rk_from_01 hpm_Q)
      · exact rank_le_2_product_strict_bias hPs_q hQs_q (rk_from_01 hpm_P) (rk_from_10 hpm_Q)
      · -- (0,1,1,1): flip R! Pt s + Qt s + 1 has (1, 0) → rank ≤ 2!
        rw [hmul_flipR]
        exact rank_le_2_product_strict_bias hPs_q hPQ1_q (rk_from_01 hpm_P)
          (rk_from_10 (by simpa [zmod2_add_self] using hPQ1_pm))
      -- (1,0,*,*): Pt s has rank ≤ 2!
      · exact rank_le_2_product_strict_bias hPs_q hQs_q (rk_from_10 hpm_P) (rk_from_ab hpm_Q)
      · exact rank_le_2_product_strict_bias hPs_q hQs_q (rk_from_10 hpm_P) (rk_from_01 hpm_Q)
      · exact rank_le_2_product_strict_bias hPs_q hQs_q (rk_from_10 hpm_P) (rk_from_10 hpm_Q)
      · -- (1,0,1,1): flip R! Pt s + Qt s + 1 has (0, 1) → rank ≤ 2!
        rw [hmul_flipR]
        exact rank_le_2_product_strict_bias hPs_q hPQ1_q (rk_from_10 hpm_P)
          (rk_from_01 (by simpa [zmod2_add_self] using hPQ1_pm))
      -- (1,1,*,*):
      · -- (1,1,0,0): Qt s is affine!
        rw [mul_comm]
        exact aff_mul_quad_strict_bias ((isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hQs_q, by simpa using hpm_Q⟩) hPs_q
      · -- (1,1,0,1): flip L! Pt s + Qt s + 1 has (1, 0) → rank ≤ 2!
        rw [hmul_flipL]
        exact rank_le_2_product_strict_bias hPQ1_q hQs_q
          (rk_from_10 (by simpa [zmod2_add_self] using hPQ1_pm)) (rk_from_01 hpm_Q)
      · -- (1,1,1,0): flip L! Pt s + Qt s + 1 has (0, 1) → rank ≤ 2!
        rw [hmul_flipL]
        exact rank_le_2_product_strict_bias hPQ1_q hQs_q
          (rk_from_01 (by simpa [zmod2_add_self] using hPQ1_pm)) (rk_from_10 hpm_Q)
      · -- (1,1,1,1): flip L! Pt s + Qt s + 1 is AFFINE (0, 0)!!
        rw [hmul_flipL]
        exact aff_mul_quad_strict_bias
          ((isAffine_iff_isQuad_polarMat_zero _).mpr ⟨hPQ1_q, by simpa [zmod2_add_self] using hPQ1_pm⟩) hQs_q
    -- Now with qstar in hand, EVERY SINGLE GATE t = 0..C.mcSize-1 adds AT MOST ONE rank-2 wedge!
    -- Specifically, build (u, v : Fin C.mcSize → Vec n) such that:
    --   for k ≤ s_val: polarMat(wireSpan k ⊓ A) ≤ W_k
    --   for k > s_val: polarMat(wireSpan k ⊓ A) ⊔ span{polarMat qstar} ≤ W_k!
    rcases hex_qstar with ⟨qstar, hqstar_q, hqstar_bias⟩
    have hstep_K : ∀ t : Fin C.mcSize, t ∈ K →
        ∃ u v : Vec n,
          polarMat (qt t + qstar) ∈ Submodule.map (polarMatLin n) (wireSpan C.program t.val ⊓ A) ⊔
            Submodule.span (ZMod 2) {wedgeMat u v} := by
      intro t htK
      have hmemK := (Finset.mem_filter.mp htK).2
      have hcoll_eq : Pt t * Qt t + h = qt t := by
        have hm := MCProgram.gateFun_eq_mul C.program t
        simp only [hgeq t, hLeq t, hReq t, hmemK.2.1, hmemK.2.2.1, hmemK.2.2.2,
          zero_smul, zero_add, one_smul] at hm
        ext x
        have hx := congr_fun hm x
        simp only [Pi.add_apply, Pi.mul_apply] at hx ⊢
        calc Pt t x * Qt t x + h x = (h x + qt t x) + h x := by rw [← hx]
          _ = qt t x := by
              calc h x + qt t x + h x = (h x + h x) + qt t x := by ring
                _ = qt t x := by rw [zmod2_add_self, zero_add]
      have hcoll_q : IsQuad (Pt t * Qt t + h) := by rw [hcoll_eq]; exact hA_quad (hqt t)
      rcases strict_bias_colliding_rank_le_2 hqstar_q hqstar_bias
        (hA_quad (hPt t).2) (hA_quad (hQt t).2) hcoll_q with ⟨a, b, hrk⟩
      rw [hcoll_eq] at hrk
      let rem : BFun n := a • Pt t + b • Qt t
      have hrem_in : rem ∈ wireSpan C.program t.val ⊓ A :=
        Submodule.add_mem _ (Submodule.smul_mem _ a (hPt t)) (Submodule.smul_mem _ b (hQt t))
      have hrk' : quadRank ((qt t + qstar) + rem) ≤ 2 := by
        have : qt t + qstar + rem = qt t + qstar + a • Pt t + b • Qt t := by dsimp only [rem]; abel
        rw [this]; exact hrk
      rcases exists_aff_mul_of_quadRank_le_two
        (isQuad_add (isQuad_add (hA_quad (hqt t)) hqstar_q) (hA_quad hrem_in.2)) hrk' with
        ⟨u, v, gaff, hgaff, heq⟩
      refine ⟨u, v, ?_⟩
      have hpm : polarMat (qt t + qstar) + polarMat rem = wedgeMat u v := by
        have hf : (qt t + qstar) + rem = (fun x => (0 + dotProduct u x) * (0 + dotProduct v x)) + gaff :=
          funext fun x => by simpa [Pi.add_apply] using heq x
        rw [← polarMat_add, hf, polarMat_add, polarMat_aff_mul 0 0 u v,
          ((isAffine_iff_isQuad_polarMat_zero gaff).mp hgaff).2, add_zero]
      have hqt_pm : polarMat (qt t + qstar) = polarMat rem + wedgeMat u v := by
        rw [← hpm]; ext p q; simp only [Matrix.add_apply]
        calc polarMat (qt t + qstar) p q =
              polarMat (qt t + qstar) p q + (polarMat rem p q + polarMat rem p q) := by
                rw [zmod2_add_self, add_zero]
          _ = polarMat rem p q + (polarMat (qt t + qstar) p q + polarMat rem p q) := by ring
      rw [hqt_pm]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨rem, hrem_in, rfl⟩)
        (Submodule.mem_sup_right (Submodule.subset_span rfl))
    -- Pick ONE wedge (u t, v t) for EVERY t : Fin C.mcSize!
    have hall_one : ∀ t : Fin C.mcSize, ∃ u v : Vec n,
        (t ∈ K → polarMat (qt t + qstar) ∈ Submodule.map (polarMatLin n) (wireSpan C.program t.val ⊓ A) ⊔
          Submodule.span (ZMod 2) {wedgeMat u v}) ∧
        (t ∉ K → polarMat (qt t) ∈ Submodule.map (polarMatLin n) (wireSpan C.program t.val ⊓ A) ⊔
          Submodule.span (ZMod 2) {wedgeMat u v}) := by
      intro t
      by_cases htK : t ∈ K
      · rcases hstep_K t htK with ⟨u, v, hm⟩
        exact ⟨u, v, fun _ => hm, fun hnt => (hnt htK).elim⟩
      · have hnc : ¬ (s_val ≤ t.val ∧ α t = 0 ∧ β t = 0 ∧ γ t = 1) :=
          fun hc => htK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        rcases hstep_noncoll t hnc with ⟨u, v, hm⟩
        exact ⟨u, v, fun htk => (htK htk).elim, fun _ => hm⟩
    choose u v huvK huvNC using hall_one
    -- Inductively prove:
    --   k ≤ s_val → polarMat(wireSpan k ⊓ A) ≤ W_k
    --   s_val < k → polarMat(wireSpan k ⊓ A) ⊔ span{polarMat qstar} ≤ W_k!
    let W_k (k : ℕ) : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) :=
      Submodule.span (ZMod 2) {M | ∃ r : Fin C.mcSize, r.val < k ∧ M = wedgeMat (u r) (v r)}
    have hind_C : ∀ k : ℕ, k ≤ C.mcSize →
        Submodule.map (polarMatLin n) (wireSpan C.program k ⊓ A) ≤ W_k k ∧
        (s_val < k → polarMat qstar ∈ W_k k) := by
      intro k
      induction k with
      | zero =>
          intro _
          refine ⟨?_, fun h => (Nat.not_lt_zero _ h).elim⟩
          have hws0 : wireSpan C.program 0 = D := by
            dsimp only [wireSpan]
            have hemp : {f : BFun n | ∃ i : Fin C.mcSize, i.val < 0 ∧ f = C.program.gateFun i} = ∅ := by ext f; simp
            rw [hemp, Submodule.span_empty, sup_bot_eq]
          rw [hws0, Submodule.map_le_iff_le_comap]
          intro f hf
          change polarMat f ∈ W_k 0
          rw [((isAffine_iff_isQuad_polarMat_zero f).mp hf.1).2]; exact Submodule.zero_mem _
      | succ k ih =>
          intro hle
          rcases ih (Nat.le_of_succ_le hle) with ⟨ihA, ihQ⟩
          let kfin : Fin C.mcSize := ⟨k, hle⟩
          have hW_mono : W_k k ≤ W_k (k + 1) := by
            refine Submodule.span_mono ?_
            rintro M ⟨r, hr, rfl⟩; exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩
          have hwk_in : wedgeMat (u kfin) (v kfin) ∈ W_k (k + 1) :=
            Submodule.subset_span ⟨kfin, Nat.lt_succ_self k, rfl⟩
          have hstep_A : wireSpan C.program (k + 1) ⊓ A ≤
              (wireSpan C.program k ⊓ A) ⊔ Submodule.span (ZMod 2) {qt kfin} := by
            intro f ⟨hf_ws, hf_A⟩
            have hws_succ : wireSpan C.program (k + 1) =
                wireSpan C.program k ⊔ Submodule.span (ZMod 2) {C.program.gateFun kfin} := by
              apply le_antisymm
              · refine sup_le (le_trans le_sup_left le_sup_left) ?_
                rw [Submodule.span_le]; rintro g ⟨i, hi, rfl⟩
                by_cases hilt : i.val < k
                · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hilt, rfl⟩))
                · have hieq : i = kfin := Fin.ext (show i.val = k by omega)
                  rw [hieq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
              · refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
                    (Submodule.mem_sup_right (Submodule.subset_span ⟨kfin, Nat.lt_succ_self k, rfl⟩))))
                refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
                rintro g ⟨i, hi, rfl⟩
                exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, Nat.lt_succ_of_lt hi, rfl⟩)
            rw [hws_succ] at hf_ws
            rcases Submodule.mem_sup.mp hf_ws with ⟨g, hg_k, y, hy, rfl⟩
            rw [Submodule.mem_span_singleton] at hy; rcases hy with ⟨c, rfl⟩
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · simp only [zero_smul, add_zero] at hf_A ⊢
              exact Submodule.mem_sup_left ⟨hg_k, hf_A⟩
            · rw [one_smul, hgeq kfin] at hf_A ⊢
              have hgh_A : g + γ kfin • h ∈ A := by
                have := Submodule.add_mem A hf_A (hqt kfin)
                have heq : g + (γ kfin • h + qt kfin) + qt kfin = g + γ kfin • h := by
                  ext x; simp only [Pi.add_apply]; rw [add_assoc, add_assoc, zmod2_add_self, add_zero]
                rwa [heq] at this
              by_cases hks : k ≤ s_val
              · have hgA : g ∈ A := hws_before_s k hks hg_k
                have hγhA : γ kfin • h ∈ A := by
                  have := Submodule.add_mem A hgh_A hgA
                  have heq : g + γ kfin • h + g = γ kfin • h := by
                    ext x; simp only [Pi.add_apply]
                    calc g x + (γ kfin • h) x + g x = (g x + g x) + (γ kfin • h) x := by ring
                      _ = (γ kfin • h) x := by rw [zmod2_add_self, zero_add]
                  rwa [heq] at this
                have hγ0 : γ kfin = 0 := by
                  rcases zmod2_eq_zero_or_one (γ kfin) with h0 | h1
                  · exact h0
                  · rw [h1, one_smul] at hγhA; exact (hh_not_A hγhA).elim
                rw [hγ0, zero_smul, zero_add]
                exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hg_k, hgA⟩)
                  (Submodule.mem_sup_right (Submodule.subset_span rfl))
              · have hh_k : h ∈ wireSpan C.program k :=
                  Submodule.mem_sup_right (Submodule.subset_span ⟨s, show s_val < k by omega, rfl⟩)
                have hgh_k : g + γ kfin • h ∈ wireSpan C.program k :=
                  Submodule.add_mem _ hg_k (Submodule.smul_mem _ _ hh_k)
                rw [← add_assoc]
                exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hgh_k, hgh_A⟩)
                  (Submodule.mem_sup_right (Submodule.subset_span rfl))
          have hqstar_next : s_val < k + 1 → polarMat qstar ∈ W_k (k + 1) := by
            intro hlt
            by_cases heq : k = s_val
            · have hkfs : kfin = s := Fin.ext heq
              have hm := huvK kfin (hkfs ▸ hs_in_K)
              have hqts0 : qt kfin = 0 := by
                rw [hkfs]
                have h' := hgeq s; rw [hγs, one_smul] at h'
                ext x
                have hx := congr_fun h' x
                simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
                calc qt s x = h x + (h x + qt s x) := by rw [← add_assoc, zmod2_add_self, zero_add]
                  _ = h x + h x := by rw [← hx]
                  _ = 0 := zmod2_add_self _
              rw [hqts0, zero_add] at hm
              exact sup_le (le_trans ihA hW_mono) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwk_in)) hm
            · exact hW_mono (ihQ (by omega))
          refine ⟨?_, hqstar_next⟩
          refine le_trans (Submodule.map_mono hstep_A) ?_
          rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
          refine sup_le (le_trans ihA hW_mono) ?_
          rw [Submodule.span_le, Set.singleton_subset_iff]
          by_cases hkK : kfin ∈ K
          · have hm := huvK kfin hkK
            have hsum_in : polarMat (qt kfin + qstar) ∈ W_k (k + 1) :=
              sup_le (le_trans ihA hW_mono) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwk_in)) hm
            have hqs_in : polarMat qstar ∈ W_k (k + 1) :=
              hqstar_next (by have hsk : s_val ≤ k := (Finset.mem_filter.mp hkK).2.1; omega)
            rw [polarMat_add] at hsum_in
            have hrew : polarMat (qt kfin) = (polarMat (qt kfin) + polarMat qstar) + polarMat qstar := by
              ext a b; simp only [Matrix.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
            change polarMat (qt kfin) ∈ W_k (k + 1)
            rw [hrew]
            exact Submodule.add_mem _ hsum_in hqs_in
          · exact sup_le (le_trans ihA hW_mono)
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwk_in)) (huvNC kfin hkK)
    -- Conclude HasDepth1QMC F C.mcSize (= outDim F + 1)!
    rw [← hmc_eq, hasDepth1QMC_iff_polarMat_span hF]
    refine ⟨u, v, fun j => ?_⟩
    have hFj_mem : F j ∈ wireSpan C.program C.mcSize ⊓ A :=
      ⟨hA_le_S (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)),
       Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)⟩
    have hmem := (hind_C C.mcSize le_rfl).1 ⟨F j, hFj_mem, rfl⟩
    refine Submodule.span_mono ?_ hmem
    rintro M ⟨r, _, rfl⟩; exact ⟨r, rfl⟩

/-- **Corollary 1B (Zero-Slack Rigidity for ALL `n` and ALL `d`):**
Any unrestricted XOR–AND circuit of size `≤ outDim F` computing a quadratic map `F`
must be all-wire degree `≤ 2` and therefore flattens to a depth-1 quadratic circuit of size `outDim F`! -/
theorem zero_slack_rigidity {n m : ℕ} {F : Fin m → BFun n}
    (hF : ∀ j, IsQuad (F j)) (C : MCCircuit n m) (hC : C.computes F)
    (hsize : C.mcSize ≤ outDim F) :
    HasDepth1QMC F (outDim F) := by
  classical
  have pad_qmc : ∀ {k : ℕ}, k ≤ outDim F → HasDepth1QMC F k → HasDepth1QMC F (outDim F) := by
    intro k hk hq
    rw [hasDepth1QMC_iff_polarMat_span hF] at hq ⊢
    rcases hq with ⟨u, v, huv⟩
    refine ⟨fun i => if h : i.val < k then u ⟨i.val, h⟩ else 0,
            fun i => if h : i.val < k then v ⟨i.val, h⟩ else 0, fun j => ?_⟩
    refine Submodule.span_mono ?_ (huv j)
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨t.val, lt_of_lt_of_le t.isLt hk⟩, by simp [t.isLt]⟩
  by_cases hdeg2 : IsDeg2Program C.program
  · exact pad_qmc hsize (mc_deg2_eq_qmc hF C hC hdeg2)
  · exfalso
    have hex_nonquad : ∃ t : Fin C.mcSize, ¬ IsQuad (C.program.gateFun t) := by
      by_contra hall; push Not at hall; apply hdeg2; intro i
      refine Fin.addCases (fun j => ?_) (fun t => hall t) i
      have hxj : (fun x : Vec n => C.program.allWires x (Fin.castAdd C.mcSize j)) =
          fun x => (0 : ZMod 2) + dotProduct (Pi.single j 1) x := by
        ext x; rw [C.program.allWires_castAdd]; simp
      rw [hxj]; exact isQuad_of_isAffine ⟨0, Pi.single j 1, fun _ => rfl⟩
    rcases hex_nonquad with ⟨s, hs⟩
    let D := affineSubmodule n
    let A : Submodule (ZMod 2) (BFun n) := D ⊔ Submodule.span (ZMod 2) (Set.range F)
    let S : Submodule (ZMod 2) (BFun n) := wireSpan C.program C.mcSize
    let π := D.mkQ
    have hA_quad : A ≤ quadSubmodule n := sup_le (fun _ hf => isQuad_of_isAffine hf)
      (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hF j))
    have hA_le_S : A ≤ S := sup_le le_sup_left (Submodule.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      have hFj : F j = fun x => (C.outputs j).eval (C.program.allWires x) := funext fun x => (hC x j).symm
      rw [hFj]; exact affine_eval_mem_wireSpan C.program (C.outputs j)))
    have hdim_A : Module.finrank (ZMod 2) (Submodule.map π A) = outDim F := by
      have hmap_pm : Submodule.map (polarMatLin n) A =
          Submodule.span (ZMod 2) (Set.range fun j : Fin m => polarMat (F j)) := by
        dsimp only [A]; rw [Submodule.map_sup, Submodule.map_span]
        have hD0 : Submodule.map (polarMatLin n) D = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨f, hf, rfl⟩; exact ((isAffine_iff_isQuad_polarMat_zero f).mp hf).2
        rw [hD0, bot_sup_eq]; congr 1; ext M; simp [polarMatLin]
      rw [outDim, ← hmap_pm]
      have hker_eq : LinearMap.ker (π.domRestrict A) = LinearMap.ker ((polarMatLin n).domRestrict A) := by
        ext ⟨f, hf⟩
        simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, π, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        change IsAffine f ↔ polarMat f = 0
        rw [isAffine_iff_isQuad_polarMat_zero]
        exact ⟨fun h => h.2, fun h => ⟨hA_quad hf, h⟩⟩
      have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict A)
      have h2 := LinearMap.finrank_range_add_finrank_ker ((polarMatLin n).domRestrict A)
      have hr1 : LinearMap.range (π.domRestrict A) = Submodule.map π A := by ext y; simp [Submodule.mem_map]
      have hr2 : LinearMap.range ((polarMatLin n).domRestrict A) = Submodule.map (polarMatLin n) A := by ext y; simp [Submodule.mem_map]
      rw [hr1] at h1; rw [hr2] at h2; rw [hker_eq] at h1; omega
    have hdim_S_le : Module.finrank (ZMod 2) (Submodule.map π S) ≤ C.mcSize := by
      have hS_map : Submodule.map π S =
          Submodule.span (ZMod 2) (Set.range fun i : Fin C.mcSize => π (C.program.gateFun i)) := by
        dsimp only [S, wireSpan]; rw [Submodule.map_sup, Submodule.map_span]
        have hD0 : Submodule.map π D = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨f, hf, rfl⟩; exact (Submodule.Quotient.mk_eq_zero D).mpr hf
        rw [hD0, bot_sup_eq]; congr 1; ext y; simp [Fin.is_lt]
      rw [hS_map]
      calc Module.finrank (ZMod 2) _
          ≤ (Set.range fun i : Fin C.mcSize => π (C.program.gateFun i)).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card (Fin C.mcSize) := by rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = C.mcSize := Fintype.card_fin _
    let h := C.program.gateFun s
    have hph_not_A : π h ∉ Submodule.map π A := by
      rintro ⟨a, ha, hpa⟩
      have hdiff : h + a ∈ D := by
        have := (Submodule.Quotient.eq D).mp hpa.symm
        have hsub : h - a = h + a := by ext x; exact zmod2_sub (h x) (a x)
        rwa [hsub] at this
      have hhA : h ∈ A := by
        have : h = (h + a) + a := by ext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
        rw [this]; exact Submodule.add_mem A (Submodule.mem_sup_left hdiff) ha
      exact hs (hA_quad hhA)
    have hinf : Submodule.map π A ⊓ Submodule.span (ZMod 2) {π h} = ⊥ := by
      rw [eq_bot_iff]; rintro y ⟨hyA, hyh⟩
      change y ∈ Submodule.span (ZMod 2) {π h} at hyh
      rw [Submodule.mem_span_singleton] at hyh
      rcases hyh with ⟨c, rfl⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hyA; exact (hph_not_A hyA).elim
    have hne0 : π h ≠ 0 := fun h0 => hph_not_A (by rw [h0]; exact Submodule.zero_mem _)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map π A) (Submodule.span (ZMod 2) {π h})
    rw [hinf, finrank_bot, add_zero, hdim_A, finrank_span_singleton hne0] at hsup
    have hle : Submodule.map π A ⊔ Submodule.span (ZMod 2) {π h} ≤ Submodule.map π S :=
      sup_le (Submodule.map_mono hA_le_S)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ⟨h, Submodule.mem_sup_right (Submodule.subset_span ⟨s, s.isLt, rfl⟩), rfl⟩))
    have := Submodule.finrank_mono hle
    omega

/-- **Corollary 1C (No-Rank-2 Slack-1 Rigidity for ALL `n` and ALL `d`):**
If `F` is a quadratic map whose output span `D ⊔ span(F)` contains NO non-affine function of
polar rank `≤ 2` (e.g., `Cross_3`, `F2MM_2`, `Sq_3`, `Adj_3`, or Yuki Obuchi's 8-var separation),
then ANY unrestricted circuit of size `≤ outDim F + 1` flattens to a depth-1 quadratic circuit.
*(Independent Lean 4 formalization of Yuki Obuchi's Lemma R; hence every no-rank-2 counterexample
to `MC = qMC` must have slack `≥ 2`, attained by Obuchi's 8-variable separation.)* -/
theorem no_rank2_slack1_rigidity {n m : ℕ} {F : Fin m → BFun n}
    (hF : ∀ j, IsQuad (F j))
    (hnork2 : ∀ f ∈ affineSubmodule n ⊔ Submodule.span (ZMod 2) (Set.range F), quadRank f ≤ 2 → IsAffine f)
    (C : MCCircuit n m) (hC : C.computes F) (hsize : C.mcSize ≤ outDim F + 1) :
    HasDepth1QMC F (outDim F + 1) := by
  classical
  have pad_qmc : ∀ {k : ℕ}, k ≤ outDim F + 1 → HasDepth1QMC F k → HasDepth1QMC F (outDim F + 1) := by
    intro k hk hq
    rw [hasDepth1QMC_iff_polarMat_span hF] at hq ⊢
    rcases hq with ⟨u, v, huv⟩
    refine ⟨fun i => if h : i.val < k then u ⟨i.val, h⟩ else 0,
            fun i => if h : i.val < k then v ⟨i.val, h⟩ else 0, fun j => ?_⟩
    refine Submodule.span_mono ?_ (huv j)
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨t.val, lt_of_lt_of_le t.isLt hk⟩, by simp [t.isLt]⟩
  by_cases hdeg2 : IsDeg2Program C.program
  · exact pad_qmc hsize (mc_deg2_eq_qmc hF C hC hdeg2)
  · exfalso
    have hex_nonquad : ∃ t : Fin C.mcSize, ¬ IsQuad (C.program.gateFun t) := by
      by_contra hall; push Not at hall; apply hdeg2; intro i
      refine Fin.addCases (fun j => ?_) (fun t => hall t) i
      have hxj : (fun x : Vec n => C.program.allWires x (Fin.castAdd C.mcSize j)) =
          fun x => (0 : ZMod 2) + dotProduct (Pi.single j 1) x := by
        ext x; rw [C.program.allWires_castAdd]; simp
      rw [hxj]; exact isQuad_of_isAffine ⟨0, Pi.single j 1, fun _ => rfl⟩
    rcases hex_nonquad with ⟨s, hs⟩
    let D := affineSubmodule n
    let A : Submodule (ZMod 2) (BFun n) := D ⊔ Submodule.span (ZMod 2) (Set.range F)
    let S : Submodule (ZMod 2) (BFun n) := wireSpan C.program C.mcSize
    let π := D.mkQ
    have hA_quad : A ≤ quadSubmodule n := sup_le (fun _ hf => isQuad_of_isAffine hf)
      (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hF j))
    have hA_le_S : A ≤ S := sup_le le_sup_left (Submodule.span_le.mpr (by
      rintro _ ⟨j, rfl⟩
      have hFj : F j = fun x => (C.outputs j).eval (C.program.allWires x) := funext fun x => (hC x j).symm
      rw [hFj]; exact affine_eval_mem_wireSpan C.program (C.outputs j)))
    have hdim_A : Module.finrank (ZMod 2) (Submodule.map π A) = outDim F := by
      have hmap_pm : Submodule.map (polarMatLin n) A =
          Submodule.span (ZMod 2) (Set.range fun j : Fin m => polarMat (F j)) := by
        dsimp only [A]; rw [Submodule.map_sup, Submodule.map_span]
        have hD0 : Submodule.map (polarMatLin n) D = ⊥ := by
          rw [eq_bot_iff]; rintro _ ⟨f, hf, rfl⟩; exact ((isAffine_iff_isQuad_polarMat_zero f).mp hf).2
        rw [hD0, bot_sup_eq]; congr 1; ext M; simp [polarMatLin]
      rw [outDim, ← hmap_pm]
      have hker_eq : LinearMap.ker (π.domRestrict A) = LinearMap.ker ((polarMatLin n).domRestrict A) := by
        ext ⟨f, hf⟩
        simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, π, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        change IsAffine f ↔ polarMat f = 0
        rw [isAffine_iff_isQuad_polarMat_zero]
        exact ⟨fun h => h.2, fun h => ⟨hA_quad hf, h⟩⟩
      have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict A)
      have h2 := LinearMap.finrank_range_add_finrank_ker ((polarMatLin n).domRestrict A)
      have hr1 : LinearMap.range (π.domRestrict A) = Submodule.map π A := by ext y; simp [Submodule.mem_map]
      have hr2 : LinearMap.range ((polarMatLin n).domRestrict A) = Submodule.map (polarMatLin n) A := by ext y; simp [Submodule.mem_map]
      rw [hr1] at h1; rw [hr2] at h2; rw [hker_eq] at h1; omega
    have hS_map : Submodule.map π S =
        Submodule.span (ZMod 2) (Set.range fun i : Fin C.mcSize => π (C.program.gateFun i)) := by
      dsimp only [S, wireSpan]; rw [Submodule.map_sup, Submodule.map_span]
      have hD0 : Submodule.map π D = ⊥ := by
        rw [eq_bot_iff]; rintro _ ⟨f, hf, rfl⟩; exact (Submodule.Quotient.mk_eq_zero D).mpr hf
      rw [hD0, bot_sup_eq]; congr 1; ext y; simp [Fin.is_lt]
    have hdim_S_le : Module.finrank (ZMod 2) (Submodule.map π S) ≤ C.mcSize := by
      rw [hS_map]
      calc Module.finrank (ZMod 2) _
          ≤ (Set.range fun i : Fin C.mcSize => π (C.program.gateFun i)).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card (Fin C.mcSize) := by rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = C.mcSize := Fintype.card_fin _
    let h := C.program.gateFun s
    have hph_not_A : π h ∉ Submodule.map π A := by
      rintro ⟨a, ha, hpa⟩
      have hdiff : h + a ∈ D := by
        have := (Submodule.Quotient.eq D).mp hpa.symm
        have hsub : h - a = h + a := by ext x; exact zmod2_sub (h x) (a x)
        rwa [hsub] at this
      have hhA : h ∈ A := by
        have : h = (h + a) + a := by ext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
        rw [this]; exact Submodule.add_mem A (Submodule.mem_sup_left hdiff) ha
      exact hs (hA_quad hhA)
    have hinf : Submodule.map π A ⊓ Submodule.span (ZMod 2) {π h} = ⊥ := by
      rw [eq_bot_iff]; rintro y ⟨hyA, hyh⟩
      change y ∈ Submodule.span (ZMod 2) {π h} at hyh
      rw [Submodule.mem_span_singleton] at hyh
      rcases hyh with ⟨c, rfl⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [one_smul] at hyA; exact (hph_not_A hyA).elim
    have hne0 : π h ≠ 0 := fun h0 => hph_not_A (by rw [h0]; exact Submodule.zero_mem _)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map π A) (Submodule.span (ZMod 2) {π h})
    rw [hinf, finrank_bot, add_zero, hdim_A, finrank_span_singleton hne0] at hsup
    have hAh_le : Submodule.map π A ⊔ Submodule.span (ZMod 2) {π h} ≤ Submodule.map π S :=
      sup_le (Submodule.map_mono hA_le_S)
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ⟨h, Submodule.mem_sup_right (Submodule.subset_span ⟨s, s.isLt, rfl⟩), rfl⟩))
    have hdim_S_eq : Module.finrank (ZMod 2) (Submodule.map π S) = outDim F + 1 := by
      have := Submodule.finrank_mono hAh_le; omega
    have hmap_eq : Submodule.map π A ⊔ Submodule.span (ZMod 2) {π h} = Submodule.map π S :=
      Submodule.eq_of_le_of_finrank_eq hAh_le (by omega)
    -- Gate 0 is a product of two affines, hence quadratic with quadRank ≤ 2!
    have h0_lt : 0 < C.mcSize := Nat.lt_of_le_of_lt (Nat.zero_le s.val) s.isLt
    let g0 : BFun n := C.program.gateFun ⟨0, h0_lt⟩
    have hg0_L : IsAffine (C.program.gateLhs ⟨0, h0_lt⟩) := by
      have hm := gateLhs_mem_wireSpan C.program ⟨0, h0_lt⟩
      have hws0 : wireSpan C.program 0 = D := by
        dsimp only [wireSpan]
        have hemp : {f : BFun n | ∃ i : Fin C.mcSize, i.val < 0 ∧ f = C.program.gateFun i} = ∅ := by ext f; simp
        rw [hemp, Submodule.span_empty, sup_bot_eq]
      rwa [hws0] at hm
    have hg0_R : IsAffine (C.program.gateRhs ⟨0, h0_lt⟩) := by
      have hm := gateRhs_mem_wireSpan C.program ⟨0, h0_lt⟩
      have hws0 : wireSpan C.program 0 = D := by
        dsimp only [wireSpan]
        have hemp : {f : BFun n | ∃ i : Fin C.mcSize, i.val < 0 ∧ f = C.program.gateFun i} = ∅ := by ext f; simp
        rw [hemp, Submodule.span_empty, sup_bot_eq]
      rwa [hws0] at hm
    have hg0_q : IsQuad g0 := by dsimp only [g0]; rw [MCProgram.gateFun_eq_mul]; exact isAffine_mul_isQuad hg0_L hg0_R
    have hg0_rk : quadRank g0 ≤ 2 := by
      rcases hg0_L with ⟨c₁, u₁, hL⟩; rcases hg0_R with ⟨c₂, u₂, hR⟩
      have hgf : g0 = fun x => (c₁ + dotProduct u₁ x) * (c₂ + dotProduct u₂ x) := by
        ext x; dsimp only [g0]; rw [MCProgram.gateFun_eq_mul]; simp [Pi.mul_apply, hL x, hR x]
      unfold quadRank; rw [hgf, polarMat_aff_mul c₁ c₂ u₁ u₂]
      have hle : LinearMap.range (wedgeMat u₁ u₂).mulVecLin ≤ Submodule.span (ZMod 2) {u₁, u₂} := by
        rintro y ⟨x, rfl⟩
        have hmv : (wedgeMat u₁ u₂).mulVec x = (dotProduct u₂ x) • u₁ + (dotProduct u₁ x) • u₂ := by
          ext a; simp only [Matrix.mulVec, dotProduct, wedgeMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
        change (wedgeMat u₁ u₂).mulVec x ∈ Submodule.span (ZMod 2) {u₁, u₂}
        rw [hmv]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      calc (wedgeMat u₁ u₂).rank ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u₁, u₂}) :=
            Submodule.finrank_mono hle
        _ ≤ 2 := by
            have hsp : Submodule.span (ZMod 2) {u₁, u₂} = Submodule.span (ZMod 2) (Set.range ![u₁, u₂]) := by
              congr 1; ext w; simp [Set.range, Fin.exists_fin_two, eq_comm]
            rw [hsp]
            calc Module.finrank (ZMod 2) _ ≤ (Set.range ![u₁, u₂]).toFinset.card := finrank_span_le_card _
              _ ≤ Fintype.card (Fin 2) := by rw [Set.toFinset_range]; exact Finset.card_image_le
              _ = 2 := Fintype.card_fin 2
    -- Since g0 ∈ S and IsQuad g0, g0 ∈ A!
    have hg0_A : g0 ∈ A := by
      have hpg0 : π g0 ∈ Submodule.map π A ⊔ Submodule.span (ZMod 2) {π h} := by
        rw [hmap_eq]; exact ⟨g0, Submodule.mem_sup_right (Submodule.subset_span ⟨⟨0, h0_lt⟩, h0_lt, rfl⟩), rfl⟩
      rcases Submodule.mem_sup.mp hpg0 with ⟨pa, ⟨a, ha, rfl⟩, ph, hph, heq⟩
      rw [Submodule.mem_span_singleton] at hph
      rcases hph with ⟨γ, rfl⟩
      have hdiff : g0 + (a + γ • h) ∈ D := by
        have hq : π g0 = π (a + γ • h) := by rw [map_add, map_smul]; exact heq.symm
        have := (Submodule.Quotient.eq D).mp hq
        have hsub : g0 - (a + γ • h) = g0 + (a + γ • h) := by ext x; exact zmod2_sub _ _
        rwa [hsub] at this
      rcases zmod2_eq_zero_or_one γ with rfl | rfl
      · simp only [zero_smul, add_zero] at hdiff
        have : g0 = (g0 + a) + a := by ext x; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
        rw [this]; exact Submodule.add_mem A (Submodule.mem_sup_left hdiff) ha
      · exfalso; rw [one_smul] at hdiff
        have hh_q : IsQuad h := by
          have := isQuad_add (isQuad_add (isQuad_of_isAffine hdiff) hg0_q) (hA_quad ha)
          have heq' : g0 + (a + h) + g0 + a = h := by
            ext x; simp only [Pi.add_apply]
            have h2 : (2 : ZMod 2) = 0 := rfl
            calc g0 x + (a x + h x) + g0 x + a x = h x + 2 * (g0 x + a x) := by ring
              _ = h x := by rw [h2, zero_mul, add_zero]
          rwa [heq'] at this
        exact hs hh_q
    -- By hnork2, g0 is affine, so π g0 = 0!
    have hpg0_zero : π g0 = 0 := (Submodule.Quotient.mk_eq_zero D).mpr (hnork2 g0 hg0_A hg0_rk)
    -- Therefore map π S is spanned by the remaining (C.mcSize - 1) gates!
    have hS_small : Submodule.map π S ≤
        Submodule.span (ZMod 2) (Set.range fun j : Fin (C.mcSize - 1) =>
          π (C.program.gateFun ⟨j.val + 1, by omega⟩)) := by
      rw [hS_map, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, h0_lt⟩ := Fin.ext hi0
        rw [this]; change π g0 ∈ _; rw [hpg0_zero]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i.val - 1, by omega⟩, by dsimp only; congr 2; exact Fin.ext (show i.val - 1 + 1 = i.val by omega)⟩
    have hdim_small : Module.finrank (ZMod 2) (Submodule.map π S) ≤ C.mcSize - 1 := by
      calc Module.finrank (ZMod 2) (Submodule.map π S)
          ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun j : Fin (C.mcSize - 1) =>
              π (C.program.gateFun ⟨j.val + 1, by omega⟩))) := Submodule.finrank_mono hS_small
        _ ≤ (Set.range fun j : Fin (C.mcSize - 1) =>
              π (C.program.gateFun ⟨j.val + 1, by omega⟩)).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card (Fin (C.mcSize - 1)) := by rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = C.mcSize - 1 := Fintype.card_fin _
    omega

/-! ## Section 5: Hyperplane Restriction, Colspace Rigidity, and Exact Unrestricted MCs -/

/-- Substitute an affine map `y ↦ x₀ + ι y` into an `MCAffine (n' + g)` wire formula. -/
def MCAffine.substAffine {n n' g : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    (a : MCAffine (n' + g)) : MCAffine (n + g) where
  const := a.const + ∑ i : Fin n', a.mask (Fin.castAdd g i) * x₀ i
  mask idx := Fin.addCases
    (fun j : Fin n => ∑ i : Fin n', a.mask (Fin.castAdd g i) * ι (Pi.single j 1) i)
    (fun t : Fin g => a.mask (Fin.natAdd n' t))
    idx

lemma MCAffine.substAffine_eval {n n' g : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    (a : MCAffine (n' + g)) (y : Vec n) (w : Fin (n' + g) → ZMod 2) (w' : Fin (n + g) → ZMod 2)
    (hin : ∀ i : Fin n', w (Fin.castAdd g i) = x₀ i + ι y i)
    (hin' : ∀ j : Fin n, w' (Fin.castAdd g j) = y j)
    (hgate : ∀ t : Fin g, w (Fin.natAdd n' t) = w' (Fin.natAdd n t)) :
    (a.substAffine x₀ ι).eval w' = a.eval w := by
  have hιy : ∀ i : Fin n', ι y i = ∑ j : Fin n, y j * ι (Pi.single j 1) i := by
    intro i
    have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : ZMod 2) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [MCAffine.eval, MCAffine.substAffine, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  have h1 : (∑ j : Fin n, (∑ i : Fin n', a.mask (Fin.castAdd g i) * ι (Pi.single j 1) i) *
      w' (Fin.castAdd g j)) =
      ∑ i : Fin n', a.mask (Fin.castAdd g i) * ι y i := by
    simp_rw [hin', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hιy i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i : Fin n', a.mask (Fin.castAdd g i) * w (Fin.castAdd g i)) =
      (∑ i : Fin n', a.mask (Fin.castAdd g i) * x₀ i) +
      (∑ i : Fin n', a.mask (Fin.castAdd g i) * ι y i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hin i]; ring
  have h3 : (∑ t : Fin g, a.mask (Fin.natAdd n' t) * w' (Fin.natAdd n t)) =
      ∑ t : Fin g, a.mask (Fin.natAdd n' t) * w (Fin.natAdd n' t) :=
    Finset.sum_congr rfl fun t _ => by rw [hgate t]
  rw [h1, h2, h3]; ring

def MCProgram.substAffine {n n' : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n') :
    ∀ {g : ℕ}, MCProgram n' g → MCProgram n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate (prev.substAffine x₀ ι)
        ⟨line.lhs.substAffine x₀ ι, line.rhs.substAffine x₀ ι⟩

lemma MCProgram.substAffine_allWires_gate {n n' : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n') :
    ∀ {g : ℕ} (P : MCProgram n' g) (y : Vec n) (t : Fin g),
      (P.substAffine x₀ ι).allWires y (Fin.natAdd n t) = P.allWires (x₀ + ι y) (Fin.natAdd n' t)
  | 0, .empty, _, t => Fin.elim0 t
  | g + 1, .gate prev line, y, t => by
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.substAffine, MCProgram.allWires]
        have h1 : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by ext; simp
        have h2 : Fin.natAdd n' (Fin.last g) = Fin.last (n' + g) := by ext; simp
        rw [h1, h2]
        refine (Fin.snoc_last _ _).trans ((Fin.snoc_last _ _).symm ▸ ?_)
        have hL := line.lhs.substAffine_eval x₀ ι y (prev.allWires (x₀ + ι y))
          ((prev.substAffine x₀ ι).allWires y)
          (fun i => by rw [prev.allWires_castAdd]; rfl)
          (fun j => (prev.substAffine x₀ ι).allWires_castAdd y j)
          (fun u => (prev.substAffine_allWires_gate x₀ ι y u).symm)
        have hR := line.rhs.substAffine_eval x₀ ι y (prev.allWires (x₀ + ι y))
          ((prev.substAffine x₀ ι).allWires y)
          (fun i => by rw [prev.allWires_castAdd]; rfl)
          (fun j => (prev.substAffine x₀ ι).allWires_castAdd y j)
          (fun u => (prev.substAffine_allWires_gate x₀ ι y u).symm)
        rw [hL, hR]
      · intro u
        have hc1 : Fin.natAdd n u.castSucc = (Fin.natAdd n u).castSucc := by ext; simp
        have hc2 : Fin.natAdd n' u.castSucc = (Fin.natAdd n' u).castSucc := by ext; simp
        simp only [MCProgram.substAffine]
        rw [hc1, hc2, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc]
        exact prev.substAffine_allWires_gate x₀ ι y u

def MCCircuit.substAffine {n n' m : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    (C : MCCircuit n' m) : MCCircuit n m where
  mcSize := C.mcSize
  program := C.program.substAffine x₀ ι
  outputs j := (C.outputs j).substAffine x₀ ι

lemma MCCircuit.substAffine_computes {n n' m : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    (C : MCCircuit n' m) {F : Fin m → BFun n'} (hC : C.computes F) :
    (C.substAffine x₀ ι).computes (fun j y => F j (x₀ + ι y)) := by
  intro y j
  dsimp only
  rw [← hC (x₀ + ι y) j]
  exact (C.outputs j).substAffine_eval x₀ ι y (C.program.allWires (x₀ + ι y))
    ((C.program.substAffine x₀ ι).allWires y)
    (fun i => by rw [C.program.allWires_castAdd]; rfl)
    (fun k => (C.program.substAffine x₀ ι).allWires_castAdd y k)
    (fun t => (C.program.substAffine_allWires_gate x₀ ι y t).symm)

/-- Eliminate gate 0 when gate 0 equals an affine function `r0 : MCAffine n` of the inputs! -/
def MCAffine.elimGate0 {n g : ℕ} (a : MCAffine (n + (g + 1))) (r0 : MCAffine n) : MCAffine (n + g) where
  const := a.const + a.mask (Fin.natAdd n 0) * r0.const
  mask idx := Fin.addCases
    (fun i : Fin n => a.mask (Fin.castAdd (g + 1) i) + a.mask (Fin.natAdd n 0) * r0.mask i)
    (fun t : Fin g => a.mask (Fin.natAdd n t.succ))
    idx

lemma MCAffine.elimGate0_eval {n g : ℕ} (a : MCAffine (n + (g + 1))) (r0 : MCAffine n)
    (x : Vec n) (w : Fin (n + (g + 1)) → ZMod 2) (w' : Fin (n + g) → ZMod 2)
    (hin : ∀ i : Fin n, w (Fin.castAdd (g + 1) i) = x i)
    (hin' : ∀ i : Fin n, w' (Fin.castAdd g i) = x i)
    (hg0 : w (Fin.natAdd n 0) = r0.eval x)
    (hgate : ∀ t : Fin g, w (Fin.natAdd n t.succ) = w' (Fin.natAdd n t)) :
    (a.elimGate0 r0).eval w' = a.eval w := by
  simp only [MCAffine.eval, MCAffine.elimGate0]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [Fin.sum_univ_succ (f := fun t : Fin (g + 1) => a.mask (Fin.natAdd n t) * w (Fin.natAdd n t))]
  have h1 : (∑ i : Fin n, (a.mask (Fin.castAdd (g + 1) i) + a.mask (Fin.natAdd n 0) * r0.mask i) *
      w' (Fin.castAdd g i)) =
      (∑ i : Fin n, a.mask (Fin.castAdd (g + 1) i) * w (Fin.castAdd (g + 1) i)) +
      a.mask (Fin.natAdd n 0) * ∑ i : Fin n, r0.mask i * x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hin i, hin' i]; ring
  have h2 : (∑ t : Fin g, a.mask (Fin.natAdd n t.succ) * w' (Fin.natAdd n t)) =
      ∑ t : Fin g, a.mask (Fin.natAdd n t.succ) * w (Fin.natAdd n t.succ) :=
    Finset.sum_congr rfl fun t _ => by rw [hgate t]
  rw [h1, h2, hg0]; simp only [MCAffine.eval]; ring

def MCProgram.elimGate0 {n : ℕ} (r0 : MCAffine n) : ∀ {g : ℕ}, MCProgram n (g + 1) → MCProgram n g
  | 0, .gate _ _ => .empty
  | _ + 1, .gate prev line =>
      .gate (prev.elimGate0 r0) ⟨line.lhs.elimGate0 r0, line.rhs.elimGate0 r0⟩

lemma MCProgram.elimGate0_allWires {n : ℕ} (r0 : MCAffine n) :
    ∀ {g : ℕ} (P : MCProgram n (g + 1)) (x : Vec n),
      P.allWires x (Fin.natAdd n 0) = r0.eval x →
      ∀ t : Fin g, (P.elimGate0 r0).allWires x (Fin.natAdd n t) = P.allWires x (Fin.natAdd n t.succ)
  | 0, .gate _ _, _, _, t => Fin.elim0 t
  | g + 1, .gate prev line, x, hg0, t => by
      have hg0_prev : prev.allWires x (Fin.natAdd n 0) = r0.eval x := by
        have hc : Fin.natAdd n (0 : Fin (g + 2)) = (Fin.natAdd n (0 : Fin (g + 1))).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc] at hg0
        exact hg0
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.elimGate0, MCProgram.allWires]
        have h1 : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by ext; simp
        have h2 : Fin.natAdd n (Fin.last g).succ = Fin.last (n + (g + 1)) := by ext; simp
        rw [h1, h2]
        have hL := line.lhs.elimGate0_eval r0 x (prev.allWires x) ((prev.elimGate0 r0).allWires x)
          (prev.allWires_castAdd x) ((prev.elimGate0 r0).allWires_castAdd x) hg0_prev
          (fun u => (prev.elimGate0_allWires r0 x hg0_prev u).symm)
        have hR := line.rhs.elimGate0_eval r0 x (prev.allWires x) ((prev.elimGate0 r0).allWires x)
          (prev.allWires_castAdd x) ((prev.elimGate0 r0).allWires_castAdd x) hg0_prev
          (fun u => (prev.elimGate0_allWires r0 x hg0_prev u).symm)
        refine (Fin.snoc_last _ _).trans ?_
        rw [hL, hR]
        symm
        exact Fin.snoc_last (α := fun _ => ZMod 2)
          (line.lhs.eval (prev.allWires x) * line.rhs.eval (prev.allWires x)) (prev.allWires x)
      · intro u
        have hc1 : Fin.natAdd n u.castSucc = (Fin.natAdd n u).castSucc := by ext; simp
        have hc2 : Fin.natAdd n u.castSucc.succ = (Fin.natAdd n u.succ).castSucc := by ext; simp
        simp only [MCProgram.elimGate0]
        rw [hc1, hc2, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc]
        exact prev.elimGate0_allWires r0 x hg0_prev u

/-- **Hyperplane Restriction Lemma (Unrestricted XOR–AND Circuits):**
Every `(k + 1)`-gate unrestricted XOR–AND circuit on `n + 1` inputs computing `F` reduces on some
codimension-1 affine hyperplane `x₀ + ι(Vec n)` (with injective `ι : Vec n →ₗ Vec (n + 1)`)
to a `k`-gate unrestricted circuit computing `fun j y => F j (x₀ + ι y)`! -/
theorem circuit_restrict_hyperplane {n m k : ℕ} {F : Fin m → BFun (n + 1)}
    (C : MCCircuit (n + 1) m) (hsz : C.mcSize = k + 1) (hC : C.computes F) :
    ∃ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)) (C' : MCCircuit n m),
      Function.Injective ι ∧ C'.mcSize = k ∧ C'.computes (fun j y => F j (x₀ + ι y)) := by
  rcases C with ⟨g, P, out⟩
  dsimp only at hsz hC
  subst hsz
  have hws0 : wireSpan P 0 = affineSubmodule (n + 1) := by
    dsimp only [wireSpan]
    have hemp : {f : BFun (n + 1) | ∃ i : Fin (k + 1), i.val < 0 ∧ f = P.gateFun i} = ∅ := by ext f; simp
    rw [hemp, Submodule.span_empty, sup_bot_eq]
  have hL0 : IsAffine (P.gateLhs 0) := by
    have hm := gateLhs_mem_wireSpan P 0; change P.gateLhs 0 ∈ wireSpan P 0 at hm; rwa [hws0] at hm
  have hR0 : IsAffine (P.gateRhs 0) := by
    have hm := gateRhs_mem_wireSpan P 0; change P.gateRhs 0 ∈ wireSpan P 0 at hm; rwa [hws0] at hm
  rcases hL0 with ⟨d, u, hu⟩
  rcases hR0 with ⟨dR, uR, huR⟩
  have drop0 : ∀ (r0 : MCAffine (n + 1)), (∀ x, P.allWires x (Fin.natAdd (n + 1) 0) = r0.eval x) →
      ∃ C0 : MCCircuit (n + 1) m, C0.mcSize = k ∧ C0.computes F := by
    intro r0 hr0
    refine ⟨⟨k, P.elimGate0 r0, fun j => (out j).elimGate0 r0⟩, rfl, fun x j => ?_⟩
    rw [← hC x j]
    exact (out j).elimGate0_eval r0 x (P.allWires x) ((P.elimGate0 r0).allWires x)
      (P.allWires_castAdd x) ((P.elimGate0 r0).allWires_castAdd x) (hr0 x)
      (fun t => (P.elimGate0_allWires r0 x (hr0 x) t).symm)
  by_cases hu0 : u = 0
  · have hg0_aff : ∃ r0 : MCAffine (n + 1), ∀ x, P.allWires x (Fin.natAdd (n + 1) 0) = r0.eval x := by
      rcases zmod2_eq_zero_or_one d with rfl | rfl
      · refine ⟨⟨0, 0⟩, fun x => ?_⟩
        change P.gateFun 0 x = _
        rw [MCProgram.gateFun_eq_mul, Pi.mul_apply, hu x, hu0]
        simp [MCAffine.eval]
      · refine ⟨⟨dR, uR⟩, fun x => ?_⟩
        change P.gateFun 0 x = _
        rw [MCProgram.gateFun_eq_mul, Pi.mul_apply, hu x, hu0, huR x]
        simp [MCAffine.eval, dotProduct]
    rcases hg0_aff with ⟨r0, hr0⟩
    rcases drop0 r0 hr0 with ⟨C0, hC0sz, hC0comp⟩
    let ι₀ : Vec n →ₗ[ZMod 2] Vec (n + 1) :=
      { toFun := fun y => Fin.cons 0 y
        map_add' := fun y₁ y₂ => by ext i; refine Fin.cases (by simp) (fun j => by simp) i
        map_smul' := fun c y => by ext i; refine Fin.cases (by simp) (fun j => by simp) i }
    have hinj : Function.Injective ι₀ := fun y₁ y₂ h => by
      ext j; have := congr_fun h j.succ; simpa [ι₀] using this
    exact ⟨0, ι₀, C0.substAffine 0 ι₀, hinj, hC0sz, C0.substAffine_computes 0 ι₀ hC0comp⟩
  · have hex_i : ∃ i₀ : Fin (n + 1), u i₀ = 1 := by
      by_contra h; push Not at h; apply hu0; ext i
      rcases zmod2_eq_zero_or_one (u i) with h0 | h1
      · exact h0
      · exact (h i h1).elim
    rcases hex_i with ⟨i₀, hi₀⟩
    let x₀ : Vec (n + 1) := d • Pi.single i₀ 1
    let ι : Vec n →ₗ[ZMod 2] Vec (n + 1) :=
      { toFun := fun y => i₀.insertNth (∑ j : Fin n, u (i₀.succAbove j) * y j) y
        map_add' := fun y₁ y₂ => by
          ext i
          refine Fin.succAboveCases i₀ ?_ ?_ i
          · simp only [Fin.insertNth_apply_same, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          · intro j; simp [Fin.insertNth_apply_succAbove]
        map_smul' := fun c y => by
          ext i
          refine Fin.succAboveCases i₀ ?_ ?_ i
          · simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          · intro j; simp [Fin.insertNth_apply_succAbove] }
    have hinj : Function.Injective ι := by
      intro y₁ y₂ h
      ext j
      have hj := congr_fun h (i₀.succAbove j)
      simpa [ι, Fin.insertNth_apply_succAbove] using hj
    have hkill : ∀ y : Vec n, d + dotProduct u (x₀ + ι y) = 0 := by
      intro y
      rw [dotProduct_add]
      have hx0 : dotProduct u x₀ = d := by
        simp [dotProduct, x₀, Pi.single_apply, hi₀]
      have hι : dotProduct u (ι y) = 0 := by
        unfold dotProduct
        rw [Fin.sum_univ_succAbove _ i₀]
        simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove, hi₀, one_mul]
        exact zmod2_add_self _
      rw [hx0, hι, add_zero, zmod2_add_self]
    let P1 : MCProgram n (k + 1) := P.substAffine x₀ ι
    let out1 : Fin m → MCAffine (n + (k + 1)) := fun j => (out j).substAffine x₀ ι
    have hC1_comp : (MCCircuit.mk (k + 1) P1 out1).computes (fun j y => F j (x₀ + ι y)) :=
      (MCCircuit.mk (k + 1) P out).substAffine_computes x₀ ι hC
    have hg0_zero : ∀ y : Vec n, P1.allWires y (Fin.natAdd n 0) = (⟨0, 0⟩ : MCAffine n).eval y := by
      intro y
      have heq := P.substAffine_allWires_gate x₀ ι y 0
      change (P.substAffine x₀ ι).allWires y (Fin.natAdd n 0) = _
      rw [heq]
      change P.gateFun 0 (x₀ + ι y) = _
      rw [MCProgram.gateFun_eq_mul, Pi.mul_apply, hu (x₀ + ι y), hkill y, zero_mul]
      simp [MCAffine.eval]
    refine ⟨x₀, ι, ⟨k, P1.elimGate0 ⟨0, 0⟩, fun j => (out1 j).elimGate0 ⟨0, 0⟩⟩,
      hinj, rfl, fun y j => ?_⟩
    have hcomp := hC1_comp y j
    dsimp only at hcomp ⊢
    rw [← hcomp]
    exact (out1 j).elimGate0_eval ⟨0, 0⟩ y (P1.allWires y)
      ((P1.elimGate0 ⟨0, 0⟩).allWires y)
      (P1.allWires_castAdd y) ((P1.elimGate0 ⟨0, 0⟩).allWires_castAdd y)
      (hg0_zero y) (fun t => (P1.elimGate0_allWires ⟨0, 0⟩ y (hg0_zero y) t).symm)

/-! ### Polar Matrix Under Affine Restriction & Colspace Preservation -/

/-- Matrix representation of a linear map `ι : Vec n →ₗ Vec n'`: `linMat ι i j = ι (e_j) i`. -/
def linMat {n n' : ℕ} (ι : Vec n →ₗ[ZMod 2] Vec n') : Matrix (Fin n') (Fin n) (ZMod 2) :=
  fun i j => ι (Pi.single j 1) i

lemma linMat_mulVec {n n' : ℕ} (ι : Vec n →ₗ[ZMod 2] Vec n') (y : Vec n) :
    (linMat ι).mulVec y = ι y := by
  ext i
  have hy : y = ∑ j : Fin n, y j • Pi.single j (1 : ZMod 2) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, linMat, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma isQuad_comp_affine {n n' : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    {f : BFun n'} (hf : IsQuad f) : IsQuad (fun y => f (x₀ + ι y)) := by
  intro a b c
  ext y
  have h := congr_fun (hf (ι a) (ι b) (ι c)) (x₀ + ι y)
  simp only [f2Deriv, Pi.zero_apply, map_add] at h ⊢
  have h1 : x₀ + (ι y + ι a) = x₀ + ι y + ι a := by abel
  have h2 : x₀ + (ι y + ι b) = x₀ + ι y + ι b := by abel
  have h3 : x₀ + (ι y + ι c) = x₀ + ι y + ι c := by abel
  have h4 : x₀ + (ι y + ι a + ι b) = x₀ + ι y + ι a + ι b := by abel
  have h5 : x₀ + (ι y + ι a + ι c) = x₀ + ι y + ι a + ι c := by abel
  have h6 : x₀ + (ι y + ι b + ι c) = x₀ + ι y + ι b + ι c := by abel
  have h7 : x₀ + (ι y + ι a + ι b + ι c) = x₀ + ι y + ι a + ι b + ι c := by abel
  rw [h1, h2, h3, h4, h5, h6, h7]; exact h

/-- For a quadratic function `f`, the second finite difference `f(x+v+w) + f(x+v) + f(x+w) + f(x)`
is independent of `x` and equals `polarForm f v w = v ⬝ᵥ (polarMat f).mulVec w`! -/
lemma quad_second_diff_eq_polar {n : ℕ} {f : BFun n} (hf : IsQuad f) (x v w : Vec n) :
    f (x + v + w) + f (x + v) + f (x + w) + f x = dotProduct v ((polarMat f).mulVec w) := by
  rw [← polarForm_eq_dotProduct_polarMat hf]
  have h := congr_fun (hf x v w) 0
  simp only [f2Deriv, Pi.zero_apply, zero_add] at h
  unfold polarForm
  have h2 : (2 : ZMod 2) = 0 := rfl
  have heq : f (x + v + w) + f (x + v) + f (x + w) + f x =
      (f (x + v + w) + f (x + v) + (f (x + w) + f x) + (f (v + w) + f v + (f w + f 0))) +
      (f (v + w) + f v + f w + f 0) := by
    calc f (x + v + w) + f (x + v) + f (x + w) + f x
        = f (x + v + w) + f (x + v) + f (x + w) + f x + 2 * (f (v + w) + f v + f w + f 0) := by
            rw [h2, zero_mul, add_zero]
      _ = _ := by ring
  rw [heq, h, zero_add]

/-- **Functoriality of Polar Matrices:**
`polarMat (fun y => f (x₀ + ι y)) = (linMat ι)ᵀ * polarMat f * linMat ι`! -/
theorem polarMat_comp_affine {n n' : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    {f : BFun n'} (hf : IsQuad f) :
    polarMat (fun y => f (x₀ + ι y)) = (linMat ι)ᵀ * polarMat f * linMat ι := by
  ext a b
  simp only [polarMat, polarForm, map_add, map_zero, add_zero]
  have h1 : x₀ + (ι (Pi.single a 1) + ι (Pi.single b 1)) = x₀ + ι (Pi.single a 1) + ι (Pi.single b 1) := by abel
  rw [h1, quad_second_diff_eq_polar hf x₀ (ι (Pi.single a 1)) (ι (Pi.single b 1))]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, linMat]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- Wedge matrices transform contravariantly under `Bᵀ · B`! -/
lemma wedgeMat_comp_affine {n n' : ℕ} (B : Matrix (Fin n') (Fin n) (ZMod 2)) (u v : Vec n') :
    Bᵀ * wedgeMat u v * B = wedgeMat (Bᵀ.mulVec u) (Bᵀ.mulVec v) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, wedgeMat, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : (∑ l : Fin n', ∑ k : Fin n', B l a * (u l * v k + v l * u k) * B k b) =
      (∑ l : Fin n', ∑ k : Fin n', B l a * u l * (B k b * v k)) +
      (∑ l : Fin n', ∑ k : Fin n', B l a * v l * (B k b * u k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1]

/-- Codimension-1 restriction drops matrix rank by at most 2! -/
lemma rank_comp_affine_ge {n : ℕ} (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)) (hinj : Function.Injective ι)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) :
    M.rank ≤ ((linMat ι)ᵀ * M * linMat ι).rank + 2 := by
  let B := linMat ι
  have hB_inj : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro y₁ y₂ h
    exact hinj (by simpa [B, linMat_mulVec] using h)
  have hstep1 : M.rank ≤ (M * B).rank + 1 := by
    let R := LinearMap.range B.mulVecLin
    have hdimR : Module.finrank (ZMod 2) R = n := by
      have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [hB_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h
      exact h
    have hker_dom := LinearMap.finrank_range_add_finrank_ker (M.mulVecLin.domRestrict R)
    have hker_all := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hker_mono : Module.finrank (ZMod 2) (LinearMap.ker (M.mulVecLin.domRestrict R)) ≤
        Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
      let f : LinearMap.ker (M.mulVecLin.domRestrict R) →ₗ[ZMod 2] LinearMap.ker M.mulVecLin :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := f) fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h =>
        Subtype.ext (Subtype.ext (congr_arg Subtype.val h : _ = _))
    have hrange_eq : LinearMap.range (M.mulVecLin.domRestrict R) = LinearMap.range (M * B).mulVecLin := by
      ext v; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, R, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩; exact ⟨y, (Matrix.mulVec_mulVec y M B).symm⟩
      · rintro ⟨y, rfl⟩; exact ⟨⟨B.mulVec y, ⟨y, rfl⟩⟩, Matrix.mulVec_mulVec y M B⟩
    rw [hdimR, hrange_eq] at hker_dom
    rw [Module.finrank_fin_fun] at hker_all
    change Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) ≤
      Module.finrank (ZMod 2) (LinearMap.range (M * B).mulVecLin) + 1
    omega
  have hdim_kerBT : Module.finrank (ZMod 2) (LinearMap.ker Bᵀ.mulVecLin) = 1 := by
    have hrkB : B.rank = n := by
      unfold Matrix.rank
      have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
      rw [hB_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h; exact h
    have hrkBT : Bᵀ.rank = n := by rw [Matrix.rank_transpose, hrkB]
    have h := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    change Bᵀ.rank + Module.finrank (ZMod 2) (LinearMap.ker Bᵀ.mulVecLin) = _ at h
    rw [hrkBT, Module.finrank_fin_fun] at h; omega
  have hstep2 : (M * B).rank ≤ (Bᵀ * M * B).rank + 1 := by
    let S := LinearMap.range (M * B).mulVecLin
    have hdom := LinearMap.finrank_range_add_finrank_ker (Bᵀ.mulVecLin.domRestrict S)
    have hker_le : Module.finrank (ZMod 2) (LinearMap.ker (Bᵀ.mulVecLin.domRestrict S)) ≤
        Module.finrank (ZMod 2) (LinearMap.ker Bᵀ.mulVecLin) := by
      let f : LinearMap.ker (Bᵀ.mulVecLin.domRestrict S) →ₗ[ZMod 2] LinearMap.ker Bᵀ.mulVecLin :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearMap.finrank_le_finrank_of_injective (f := f) fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h =>
        Subtype.ext (Subtype.ext (congr_arg Subtype.val h : _ = _))
    have hrange_eq : LinearMap.range (Bᵀ.mulVecLin.domRestrict S) = LinearMap.range (Bᵀ * M * B).mulVecLin := by
      ext v
      constructor
      · rintro ⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩
        exact ⟨y, by change (Bᵀ * M * B).mulVec y = Bᵀ.mulVec ((M * B).mulVec y); rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨(M * B).mulVec y, ⟨y, rfl⟩⟩, by change Bᵀ.mulVec ((M * B).mulVec y) = (Bᵀ * M * B).mulVec y; rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]⟩
    rw [hrange_eq] at hdom
    change Module.finrank (ZMod 2) (LinearMap.range (Bᵀ * M * B).mulVecLin) + _ = (M * B).rank at hdom
    change (M * B).rank ≤ Module.finrank (ZMod 2) (LinearMap.range (Bᵀ * M * B).mulVecLin) + 1
    omega
  exact le_trans hstep1 (Nat.add_le_add_right hstep2 1)

/-- Every injective `ι : Vec n →ₗ Vec (n + 1)` has a nonzero normal vector `w` spanning `ker (linMat ι)ᵀ`! -/
lemma exists_normal_vec {n : ℕ} (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)) (hinj : Function.Injective ι) :
    ∃ w : Vec (n + 1), w ≠ 0 ∧
      LinearMap.ker (linMat ι)ᵀ.mulVecLin = Submodule.span (ZMod 2) {w} ∧
      ∀ x : Vec (n + 1), dotProduct w x = 0 ↔ x ∈ LinearMap.range ι := by
  let B := linMat ι
  have hB_inj : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro y₁ y₂ h; exact hinj (by simpa [B, linMat_mulVec] using h)
  have hrkB : B.rank = n := by
    unfold Matrix.rank
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [hB_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at h; exact h
  have hdim_kerBT : Module.finrank (ZMod 2) (LinearMap.ker Bᵀ.mulVecLin) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    change Bᵀ.rank + Module.finrank (ZMod 2) (LinearMap.ker Bᵀ.mulVecLin) = _ at h
    rw [Matrix.rank_transpose, hrkB, Module.finrank_fin_fun] at h; omega
  have hne_bot : LinearMap.ker Bᵀ.mulVecLin ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim_kerBT; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨w, hw_ker, hw_ne⟩
  have hker_eq : LinearMap.ker Bᵀ.mulVecLin = Submodule.span (ZMod 2) {w} := by
    apply (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_ker))
      (by rw [finrank_span_singleton hw_ne, hdim_kerBT])).symm
  let φ : Vec (n + 1) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => dotProduct w x
      map_add' := fun x y => dotProduct_add w x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hle : LinearMap.range ι ≤ LinearMap.ker φ := by
    rintro _ ⟨y, rfl⟩
    change dotProduct w (ι y) = 0
    rw [← linMat_mulVec ι y, Matrix.dotProduct_mulVec]
    have hw0 : Bᵀ.mulVec w = 0 := hw_ker
    have : Matrix.vecMul w B = Bᵀ.mulVec w := by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [this, hw0, zero_dotProduct]
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]; intro c _
    have hex : ∃ i, w i = 1 := by
      by_contra h; push Not at h; apply hw_ne; ext i
      rcases zmod2_eq_zero_or_one (w i) with h0 | h1; exact h0; exact (h i h1).elim
    rcases hex with ⟨i, hi⟩
    exact ⟨c • Pi.single i 1, by simp [φ, hi]⟩
  have hdim_kerφ : Module.finrank (ZMod 2) (LinearMap.ker φ) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h; omega
  have hdim_rangeι : Module.finrank (ZMod 2) (LinearMap.range ι) = n := by
    have h := LinearMap.finrank_range_add_finrank_ker ι
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, Module.finrank_fin_fun] at h; exact h
  have hr_eq : LinearMap.range ι = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  refine ⟨w, hw_ne, hker_eq, fun x => ?_⟩
  rw [hr_eq]; rfl

/-- **Exact Colspace Preservation Lemma:**
If `M` is symmetric and the hyperplane normal `w` does NOT lie in `range(M)`, then
restricting `M` to the hyperplane preserves its rank EXACTLY: `((linMat ι)ᵀ * M * linMat ι).rank = M.rank`! -/
lemma rank_comp_affine_eq_of_not_mem_range {n : ℕ}
    (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)) {w : Vec (n + 1)}
    (hker : LinearMap.ker (linMat ι)ᵀ.mulVecLin = Submodule.span (ZMod 2) {w})
    (hrange : ∀ x : Vec (n + 1), dotProduct w x = 0 ↔ x ∈ LinearMap.range ι)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hsym : Mᵀ = M)
    (hw : w ∉ LinearMap.range M.mulVecLin) :
    ((linMat ι)ᵀ * M * linMat ι).rank = M.rank := by
  let B := linMat ι
  have hex_z : ∃ z : Vec (n + 1), M.mulVec z = 0 ∧ dotProduct w z = 1 := by
    by_contra hall; push Not at hall
    let K := LinearMap.ker M.mulVecLin
    let ψ : Vec (n + 1) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun u =>
          { toFun := fun z => dotProduct u z.val
            map_add' := fun z₁ z₂ => dotProduct_add u z₁.val z₂.val
            map_smul' := fun c z => by simp [dotProduct_smul] }
        map_add' := fun u₁ u₂ => by ext z; exact add_dotProduct u₁ u₂ z.val
        map_smul' := fun c u => by ext z; simp [smul_dotProduct] }
    have hR_le : LinearMap.range M.mulVecLin ≤ LinearMap.ker ψ := by
      rintro _ ⟨x, rfl⟩
      ext ⟨z, hz⟩
      change dotProduct (M.mulVec x) z = 0
      rw [dotProduct_comm, Matrix.dotProduct_mulVec]
      have hMz : Matrix.vecMul z M = 0 := by
        have : Matrix.vecMul z M = Mᵀ.mulVec z := by ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [this, hsym]; exact hz
      rw [hMz, zero_dotProduct]
    have hψ_surj : LinearMap.range ψ = ⊤ := by
      rw [eq_top_iff]; intro f _
      rcases Submodule.exists_isCompl K with ⟨T, hKT⟩
      let F : Vec (n + 1) →ₗ[ZMod 2] ZMod 2 := f.comp (K.projectionOnto T hKT)
      refine ⟨fun i => F (Pi.single i 1), ?_⟩
      ext ⟨z, hz⟩
      change dotProduct (fun i => F (Pi.single i 1)) z = f ⟨z, hz⟩
      have hz_sum : z = ∑ i : Fin (n + 1), z i • Pi.single i (1 : ZMod 2) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hFz : F z = dotProduct (fun i => F (Pi.single i 1)) z := by
        conv_lhs => rw [hz_sum]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, dotProduct]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [← hFz]
      change f (K.projectionOnto T hKT (⟨z, hz⟩ : K).val) = f ⟨z, hz⟩
      rw [Submodule.projectionOnto_apply_left hKT ⟨z, hz⟩]
    have hdim_kerψ : Module.finrank (ZMod 2) (LinearMap.ker ψ) = M.rank := by
      have h1 := LinearMap.finrank_range_add_finrank_ker ψ
      rw [hψ_surj, finrank_top, Module.finrank_fin_fun] at h1
      have hdual : Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) = Module.finrank (ZMod 2) K :=
        Subspace.dual_finrank_eq
      have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_fin_fun] at h2
      change M.rank + Module.finrank (ZMod 2) K = n + 1 at h2
      omega
    have hR_eq : LinearMap.range M.mulVecLin = LinearMap.ker ψ :=
      Submodule.eq_of_le_of_finrank_eq hR_le hdim_kerψ.symm
    apply hw
    rw [hR_eq]
    ext ⟨z, hz⟩
    change dotProduct w z = 0
    rcases zmod2_eq_zero_or_one (dotProduct w z) with h0 | h1
    · exact h0
    · exact (hall z hz h1).elim
  rcases hex_z with ⟨z, hMz, hwz⟩
  have hMB_eq : LinearMap.range (M * B).mulVecLin = LinearMap.range M.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩; exact ⟨B.mulVec y, by simp [Matrix.mulVec_mulVec]⟩
    · rintro _ ⟨x, rfl⟩
      let x' : Vec (n + 1) := x + (dotProduct w x) • z
      have hx' : dotProduct w x' = 0 := by
        simp only [x', dotProduct_add, dotProduct_smul, smul_eq_mul, hwz, mul_one, zmod2_add_self]
      rcases (hrange x').mp hx' with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      change (M * B).mulVec y = M.mulVec x
      rw [← Matrix.mulVec_mulVec, linMat_mulVec, hy]
      simp only [x', Matrix.mulVec_add, Matrix.mulVec_smul, hMz, smul_zero, add_zero]
  let R := LinearMap.range M.mulVecLin
  have hker_dom : LinearMap.ker (Bᵀ.mulVecLin.domRestrict R) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨v, hv⟩ hBv
    have hv_ker : v ∈ LinearMap.ker Bᵀ.mulVecLin := hBv
    rw [hker, Submodule.mem_span_singleton] at hv_ker
    rcases hv_ker with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · ext; simp
    · rw [one_smul] at hv; exact (hw hv).elim
  have hrange_eq : LinearMap.range (Bᵀ.mulVecLin.domRestrict R) = LinearMap.range (Bᵀ * M * B).mulVecLin := by
    ext v
    constructor
    · rintro ⟨⟨u, hu⟩, rfl⟩
      have hu' : u ∈ LinearMap.range (M * B).mulVecLin := hMB_eq.symm ▸ hu
      rcases hu' with ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      change (Bᵀ * M * B).mulVec y = Bᵀ.mulVec ((M * B).mulVec y)
      rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rintro ⟨y, rfl⟩
      have hy : (M * B).mulVec y ∈ R := by dsimp only [R]; rw [← hMB_eq]; exact ⟨y, rfl⟩
      refine ⟨⟨(M * B).mulVec y, hy⟩, ?_⟩
      change Bᵀ.mulVec ((M * B).mulVec y) = (Bᵀ * M * B).mulVec y
      rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have h := LinearMap.finrank_range_add_finrank_ker (Bᵀ.mulVecLin.domRestrict R)
  rw [hker_dom, finrank_bot, add_zero, hrange_eq] at h
  exact h

/-! ### Shared Linear-Algebraic Killers for `TruncMul_3`, `Cross_3`, and `F2MM_2` -/

/-- **Shared Killer 1 (`no_three_wedges_span_two_pairings`):**
If `y : Fin 6 → Vec n` are 6 linearly independent vectors over `𝔽₂`, then the two rank-4 alternating
matrices `M₁ = y₀ ∧ y₂ + y₁ ∧ y₃` and `M₂ = y₀ ∧ y₄ + y₁ ∧ y₅` CANNOT share a rank-2 wedge `R₁`
in the form `M₁ = R₀ + R₁` and `M₂ = R₁ + R₂`!
*(Kills BOTH `Cross_3` in `𝔽₂⁴` AND the `wt(p) = 3` case of `F2MM_2|_H` in `𝔽₂⁵`!)* -/
theorem no_three_wedges_span_two_pairings {n : ℕ} {y : Fin 6 → Vec n}
    (hy : LinearIndependent (ZMod 2) y)
    (u₀ v₀ u₁ v₁ u₂ v₂ : Vec n)
    (h1 : wedgeMat (y 0) (y 2) + wedgeMat (y 1) (y 3) = wedgeMat u₀ v₀ + wedgeMat u₁ v₁)
    (h2 : wedgeMat (y 0) (y 4) + wedgeMat (y 1) (y 5) = wedgeMat u₁ v₁ + wedgeMat u₂ v₂) : False := by
  have hwedge_le : ∀ a b : Vec n, LinearMap.range (wedgeMat a b).mulVecLin ≤ Submodule.span (ZMod 2) {a, b} := by
    intro a b; rintro w ⟨x, rfl⟩
    have hmv : (wedgeMat a b).mulVec x = (dotProduct b x) • a + (dotProduct a x) • b := by
      ext i; simp only [Matrix.mulVec, dotProduct, wedgeMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    change (wedgeMat a b).mulVec x ∈ _
    rw [hmv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hwedge_rk : ∀ a b : Vec n, (wedgeMat a b).rank ≤ 2 := by
    intro a b
    calc (wedgeMat a b).rank ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a, b}) :=
          Submodule.finrank_mono (hwedge_le a b)
      _ ≤ 2 := by
          have hsp : Submodule.span (ZMod 2) {a, b} = Submodule.span (ZMod 2) (Set.range ![a, b]) := by
            congr 1; ext w; simp [Set.range, Fin.exists_fin_two, eq_comm]
          rw [hsp]
          calc Module.finrank (ZMod 2) _ ≤ (Set.range ![a, b]).toFinset.card := finrank_span_le_card _
            _ ≤ Fintype.card (Fin 2) := by rw [Set.toFinset_range]; exact Finset.card_image_le
            _ = 2 := Fintype.card_fin 2
  have hex_dual : ∀ k : Fin 6, ∃ e : Vec n, ∀ i : Fin 6, dotProduct (y i) e = if i = k then 1 else 0 := by
    intro k
    let S := Submodule.span (ZMod 2) (Set.range y)
    let b : Module.Basis (Fin 6) (ZMod 2) S := Module.Basis.span hy
    let f : S →ₗ[ZMod 2] ZMod 2 := b.coord k
    rcases Submodule.exists_isCompl S with ⟨T, hST⟩
    let F : Vec n →ₗ[ZMod 2] ZMod 2 := f.comp (S.projectionOnto T hST)
    refine ⟨fun j => F (Pi.single j 1), fun i => ?_⟩
    have hyi_sum : y i = ∑ j : Fin n, y i j • Pi.single j (1 : ZMod 2) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have hFyi : F (y i) = dotProduct (y i) (fun j => F (Pi.single j 1)) := by
      conv_lhs => rw [hyi_sum]
      rw [map_sum]; simp [map_smul, dotProduct]
    rw [← hFyi]
    have hmem : y i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hproj : F (y i) = f ⟨y i, hmem⟩ := by
      change f (S.projectionOnto T hST (⟨y i, hmem⟩ : S).val) = f ⟨y i, hmem⟩
      rw [Submodule.projectionOnto_apply_left hST ⟨y i, hmem⟩]
    rw [hproj]
    have hb : (⟨y i, hmem⟩ : S) = b i := (Module.Basis.span_apply hy i).symm
    rw [hb]
    simp [f, Finsupp.single_apply, eq_comm]
  choose e he using hex_dual
  let M₁ := wedgeMat (y 0) (y 2) + wedgeMat (y 1) (y 3)
  let M₂ := wedgeMat (y 0) (y 4) + wedgeMat (y 1) (y 5)
  have hmv_w : ∀ a b x : Vec n, (wedgeMat a b).mulVec x = (dotProduct b x) • a + (dotProduct a x) • b := by
    intro a b x; ext i; simp only [Matrix.mulVec, dotProduct, wedgeMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hM1_eq : LinearMap.range M₁.mulVecLin = Submodule.span (ZMod 2) {y 0, y 1, y 2, y 3} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change M₁.mulVec x ∈ _
      simp only [M₁, Matrix.add_mulVec, hmv_w]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_) <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro w (rfl | rfl | rfl | rfl)
      · exact ⟨e 2, by change M₁.mulVec (e 2) = y 0; simp [M₁, Matrix.add_mulVec, hmv_w, he]⟩
      · exact ⟨e 3, by change M₁.mulVec (e 3) = y 1; simp [M₁, Matrix.add_mulVec, hmv_w, he]⟩
      · exact ⟨e 0, by change M₁.mulVec (e 0) = y 2; simp [M₁, Matrix.add_mulVec, hmv_w, he]⟩
      · exact ⟨e 1, by change M₁.mulVec (e 1) = y 3; simp [M₁, Matrix.add_mulVec, hmv_w, he]⟩
  have hM2_eq : LinearMap.range M₂.mulVecLin = Submodule.span (ZMod 2) {y 0, y 1, y 4, y 5} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change M₂.mulVec x ∈ _
      simp only [M₂, Matrix.add_mulVec, hmv_w]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_) <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro w (rfl | rfl | rfl | rfl)
      · exact ⟨e 4, by change M₂.mulVec (e 4) = y 0; simp [M₂, Matrix.add_mulVec, hmv_w, he]⟩
      · exact ⟨e 5, by change M₂.mulVec (e 5) = y 1; simp [M₂, Matrix.add_mulVec, hmv_w, he]⟩
      · exact ⟨e 0, by change M₂.mulVec (e 0) = y 4; simp [M₂, Matrix.add_mulVec, hmv_w, he]⟩
      · exact ⟨e 1, by change M₂.mulVec (e 1) = y 5; simp [M₂, Matrix.add_mulVec, hmv_w, he]⟩
  have hset4 : ∀ (a b c d : Fin 6),
      ({y a, y b, y c, y d} : Set (Vec n)) = Set.range (y ∘ (![a, b, c, d] : Fin 4 → Fin 6)) := by
    intro a b c d; ext w; constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  have hM1_rk : M₁.rank = 4 := by
    unfold Matrix.rank; rw [hM1_eq, hset4,
      finrank_span_eq_card (hy.comp _ (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)),
      Fintype.card_fin]
  have hM2_rk : M₂.rank = 4 := by
    unfold Matrix.rank; rw [hM2_eq, hset4,
      finrank_span_eq_card (hy.comp _ (by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)),
      Fintype.card_fin]
  let R₀ := wedgeMat u₀ v₀
  let R₁ := wedgeMat u₁ v₁
  let R₂ := wedgeMat u₂ v₂
  have hR_in : ∀ (M Ra Rb : Matrix (Fin n) (Fin n) (ZMod 2)),
      M = Ra + Rb → M.rank = 4 → Ra.rank ≤ 2 → Rb.rank ≤ 2 →
      LinearMap.range Rb.mulVecLin ≤ LinearMap.range M.mulVecLin ∧ Rb.rank = 2 := by
    intro M Ra Rb hEq hMrk hRa hRb
    have hle : LinearMap.range M.mulVecLin ≤ LinearMap.range Ra.mulVecLin ⊔ LinearMap.range Rb.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      rw [hEq]; change (Ra + Rb).mulVec x ∈ _; rw [Matrix.add_mulVec]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range Ra.mulVecLin) (LinearMap.range Rb.mulVecLin)
    have hmono := Submodule.finrank_mono hle
    unfold Matrix.rank at hMrk hRa hRb ⊢
    have hEq_sub : LinearMap.range M.mulVecLin = LinearMap.range Ra.mulVecLin ⊔ LinearMap.range Rb.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    exact ⟨by rw [hEq_sub]; exact le_sup_right, by omega⟩
  have hR1_M1 := hR_in M₁ R₀ R₁ h1 hM1_rk (hwedge_rk u₀ v₀) (hwedge_rk u₁ v₁)
  have hR1_M2 := hR_in M₂ R₂ R₁ (by rw [add_comm]; exact h2) hM2_rk (hwedge_rk u₂ v₂) (hwedge_rk u₁ v₁)
  have hinf_eq : LinearMap.range M₁.mulVecLin ⊓ LinearMap.range M₂.mulVecLin =
      Submodule.span (ZMod 2) {y 0, y 1} := by
    rw [hM1_eq, hM2_eq]
    apply le_antisymm
    · intro w ⟨hw1, hw2⟩
      have hvan : ∀ k : Fin 6, k ≠ 0 → k ≠ 1 → k ≠ 4 → k ≠ 5 → dotProduct w (e k) = 0 := by
        intro k hk0 hk1 hk4 hk5
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
          (fun c a _ ha => by rw [smul_dotProduct, ha, smul_zero]) hw2
        rintro _ (rfl | rfl | rfl | rfl) <;> simp [he, hk0.symm, hk1.symm, hk4.symm, hk5.symm]
      change w ∈ Submodule.span (ZMod 2) {y 0, y 1, y 2, y 3} at hw1
      rw [hset4, Submodule.mem_span_range_iff_exists_fun] at hw1
      rcases hw1 with ⟨c, rfl⟩
      have hc2 : c 2 = 0 := by
        have h := hvan 2 (by decide) (by decide) (by decide) (by decide)
        rw [Fin.sum_univ_four] at h
        simpa [add_dotProduct, smul_dotProduct, he] using h
      have hc3 : c 3 = 0 := by
        have h := hvan 3 (by decide) (by decide) (by decide) (by decide)
        rw [Fin.sum_univ_four] at h
        simpa [add_dotProduct, smul_dotProduct, he] using h
      rw [Fin.sum_univ_four, hc2, hc3]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, add_zero]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · refine le_inf ?_ ?_ <;> (rw [Submodule.span_le]; rintro _ (rfl | rfl) <;>
        exact Submodule.subset_span (by simp))
  have hR1_le_y01 : LinearMap.range R₁.mulVecLin ≤ Submodule.span (ZMod 2) {y 0, y 1} := by
    rw [← hinf_eq]; exact le_inf hR1_M1.1 hR1_M2.1
  have hu1v1_in : u₁ ∈ Submodule.span (ZMod 2) {y 0, y 1} ∧ v₁ ∈ Submodule.span (ZMod 2) {y 0, y 1} := by
    have hdim2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u₁, v₁}) ≤ 2 := by
      have hsp : Submodule.span (ZMod 2) {u₁, v₁} = Submodule.span (ZMod 2) (Set.range ![u₁, v₁]) := by
        congr 1; ext w; simp [Set.range, Fin.exists_fin_two, eq_comm]
      rw [hsp]
      calc Module.finrank (ZMod 2) _ ≤ (Set.range ![u₁, v₁]).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card (Fin 2) := by rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = 2 := Fintype.card_fin 2
    have hEq_uv : LinearMap.range R₁.mulVecLin = Submodule.span (ZMod 2) {u₁, v₁} :=
      Submodule.eq_of_le_of_finrank_eq (hwedge_le u₁ v₁)
        (le_antisymm (Submodule.finrank_mono (hwedge_le u₁ v₁)) (hdim2.trans (le_of_eq hR1_M1.2.symm)))
    rw [hEq_uv] at hR1_le_y01
    exact ⟨hR1_le_y01 (Submodule.subset_span (by simp)), hR1_le_y01 (Submodule.subset_span (by simp))⟩
  rcases Submodule.mem_span_pair.mp hu1v1_in.1 with ⟨α, β, hu1⟩
  rcases Submodule.mem_span_pair.mp hu1v1_in.2 with ⟨γ, δ, hv1⟩
  have hR1_eq_w : R₁ = (α * δ + β * γ) • wedgeMat (y 0) (y 1) := by
    dsimp only [R₁]; rw [← hu1, ← hv1]
    ext a b; simp only [wedgeMat, Pi.add_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 : (2 : ZMod 2) = 0 := rfl
    calc (α * y 0 a + β * y 1 a) * (γ * y 0 b + δ * y 1 b) + (γ * y 0 a + δ * y 1 a) * (α * y 0 b + β * y 1 b)
        = (α * δ + β * γ) * (y 0 a * y 1 b + y 1 a * y 0 b) +
          2 * (α * γ * y 0 a * y 0 b + β * δ * y 1 a * y 1 b) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  have hdet1 : α * δ + β * γ = 1 := by
    rcases zmod2_eq_zero_or_one (α * δ + β * γ) with h0 | h1'
    · exfalso; rw [h0, zero_smul] at hR1_eq_w
      have h0rk : R₁.rank = 0 := by rw [hR1_eq_w, Matrix.rank_zero]
      omega
    · exact h1'
  rw [hdet1, one_smul] at hR1_eq_w
  -- FINAL KILL: R₀ = M₁ + R₁ = wedgeMat (y 0) (y 2) + wedgeMat (y 1) (y 3) + wedgeMat (y 0) (y 1) has RANK 4!
  have hR0_eq : R₀ = M₁ + wedgeMat (y 0) (y 1) := by
    rw [← hR1_eq_w]
    ext a b
    have hab := congr_fun (congr_fun h1 a) b
    simp only [Matrix.add_apply] at hab ⊢
    calc R₀ a b = (R₀ a b + R₁ a b) + R₁ a b := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = M₁ a b + R₁ a b := by rw [← hab]; rfl
  have hR0_surj : Submodule.span (ZMod 2) {y 0, y 1, y 2, y 3} ≤ LinearMap.range R₀.mulVecLin := by
    rw [Submodule.span_le]
    have hmv0 : (R₀.mulVec (e 2)) = y 0 := by
      rw [hR0_eq]; simp [M₁, Matrix.add_mulVec, hmv_w, he]
    have hmv1 : (R₀.mulVec (e 3)) = y 1 := by
      rw [hR0_eq]; simp [M₁, Matrix.add_mulVec, hmv_w, he]
    have hmv2 : (R₀.mulVec (e 0)) = y 2 + y 1 := by
      rw [hR0_eq]; simp [M₁, Matrix.add_mulVec, hmv_w, he]
    have hmv3 : (R₀.mulVec (e 1)) = y 3 + y 0 := by
      rw [hR0_eq]; simp [M₁, Matrix.add_mulVec, hmv_w, he]
    rintro w (rfl | rfl | rfl | rfl)
    · exact ⟨e 2, hmv0⟩
    · exact ⟨e 3, hmv1⟩
    · exact ⟨e 0 + e 3, by
        change R₀.mulVec (e 0 + e 3) = y 2
        rw [Matrix.mulVec_add, hmv2, hmv1, add_assoc, vec_add_self, add_zero]⟩
    · exact ⟨e 1 + e 2, by
        change R₀.mulVec (e 1 + e 2) = y 3
        rw [Matrix.mulVec_add, hmv3, hmv0, add_assoc, vec_add_self, add_zero]⟩
  have hR0_ge4 : 4 ≤ R₀.rank := by
    rw [← hM1_rk]; unfold Matrix.rank; rw [hM1_eq]
    exact Submodule.finrank_mono hR0_surj
  have hR0_le2 : R₀.rank ≤ 2 := hwedge_rk u₀ v₀
  omega

/-- **Shared Killer 2 (`exists_parity_check_of_hasDepth1QMC`):**
If `F : Fin d → BFun n` is quadratic with linearly independent polar matrices (`outDim F = d`) and
`HasDepth1QMC F (d + 1)`, then `F` embeds into a codimension-1 binary code `C = {x ∈ 𝔽₂^{d+1} | p ⬝ᵥ x = 0}`
(`p ≠ 0`) via an injective linear map `L : (Fin d → ZMod 2) →ₗ (Fin (d+1) → ZMod 2)` such that
`quadRank (∑ j, c j • F j) ≤ 2 * wt(L c)`! -/
theorem exists_parity_check_of_hasDepth1QMC {n d : ℕ} {F : Fin d → BFun n}
    (hF : ∀ j, IsQuad (F j))
    (hli : LinearIndependent (ZMod 2) (fun j : Fin d => polarMat (F j)))
    (hqmc : HasDepth1QMC F (d + 1)) :
    ∃ (u v : Fin (d + 1) → Vec n)
      (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin (d + 1) → ZMod 2))
      (p : Fin (d + 1) → ZMod 2),
      p ≠ 0 ∧ Function.Injective L ∧
      (∀ c : Fin d → ZMod 2, ∑ j : Fin d, c j • polarMat (F j) =
        ∑ t : Fin (d + 1), L c t • wedgeMat (u t) (v t)) ∧
      (∀ x : Fin (d + 1) → ZMod 2, x ∈ LinearMap.range L ↔ dotProduct p x = 0) ∧
      (∀ c : Fin d → ZMod 2, quadRank (∑ j : Fin d, c j • F j) ≤
        2 * (Finset.univ.filter fun t : Fin (d + 1) => L c t = 1).card) := by
  classical
  rw [hasDepth1QMC_iff_polarMat_span hF] at hqmc
  rcases hqmc with ⟨u, v, hspan⟩
  have hex_x : ∀ j : Fin d, ∃ x : Fin (d + 1) → ZMod 2,
      polarMat (F j) = ∑ t : Fin (d + 1), x t • wedgeMat (u t) (v t) := by
    intro j
    have hj := hspan j
    rw [Submodule.mem_span_range_iff_exists_fun] at hj
    rcases hj with ⟨x, hx⟩; exact ⟨x, hx.symm⟩
  choose X hX using hex_x
  let L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin (d + 1) → ZMod 2) :=
    { toFun := fun c t => ∑ j : Fin d, c j * X j t
      map_add' := fun c₁ c₂ => by ext t; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext t; simp [Finset.mul_sum, mul_assoc] }
  have hL_sum : ∀ c : Fin d → ZMod 2,
      ∑ j : Fin d, c j • polarMat (F j) = ∑ t : Fin (d + 1), L c t • wedgeMat (u t) (v t) := by
    intro c
    simp_rw [hX, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul, smul_smul]
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : ∑ j : Fin d, c j • polarMat (F j) = 0 := by
      rw [hL_sum c, hc]; simp
    have hlin := Fintype.linearIndependent_iff.mp hli c h0
    ext j; exact hlin j
  rcases exists_normal_vec L hL_inj with ⟨p, hp_ne, _, hp_range⟩
  refine ⟨u, v, L, p, hp_ne, hL_inj, hL_sum, fun x => (hp_range x).symm, fun c => ?_⟩
  -- Bound quadRank(∑ j, c j • F j) ≤ 2 * wt(L c)!
  have hpm : polarMat (∑ j : Fin d, c j • F j) = ∑ t : Fin (d + 1), L c t • wedgeMat (u t) (v t) := by
    change polarMatLin n (∑ j : Fin d, c j • F j) = _
    rw [map_sum]; simp_rw [map_smul]; exact hL_sum c
  unfold quadRank; rw [hpm]
  -- Reduce sum to filter {t | L c t = 1}, then induct on Finset!
  have hfilt : (∑ t : Fin (d + 1), L c t • wedgeMat (u t) (v t)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (d + 1) => L c t = 1), wedgeMat (u t) (v t) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rcases zmod2_eq_zero_or_one (L c t) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hfilt]
  have hwedge_rk : ∀ a b : Vec n, (wedgeMat a b).rank ≤ 2 := by
    intro a b
    have hle : LinearMap.range (wedgeMat a b).mulVecLin ≤ Submodule.span (ZMod 2) {a, b} := by
      rintro w ⟨x, rfl⟩
      have hmv : (wedgeMat a b).mulVec x = (dotProduct b x) • a + (dotProduct a x) • b := by
        ext i; simp only [Matrix.mulVec, dotProduct, wedgeMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      change (wedgeMat a b).mulVec x ∈ _; rw [hmv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    calc (wedgeMat a b).rank ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a, b}) :=
          Submodule.finrank_mono hle
      _ ≤ 2 := by
          have hsp : Submodule.span (ZMod 2) {a, b} = Submodule.span (ZMod 2) (Set.range ![a, b]) := by
            congr 1; ext w; simp [Set.range, Fin.exists_fin_two, eq_comm]
          rw [hsp]
          calc Module.finrank (ZMod 2) _ ≤ (Set.range ![a, b]).toFinset.card := finrank_span_le_card _
            _ ≤ Fintype.card (Fin 2) := by rw [Set.toFinset_range]; exact Finset.card_image_le
            _ = 2 := Fintype.card_fin 2
  have hsum_rk : ∀ (s : Finset (Fin (d + 1))), (∑ t ∈ s, wedgeMat (u t) (v t)).rank ≤ 2 * s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Matrix.rank_zero]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        calc (wedgeMat (u a) (v a) + ∑ t ∈ s, wedgeMat (u t) (v t)).rank
            ≤ (wedgeMat (u a) (v a)).rank + (∑ t ∈ s, wedgeMat (u t) (v t)).rank :=
              matrix_rank_add_le _ _
          _ ≤ 2 + 2 * s.card := Nat.add_le_add (hwedge_rk _ _) ih
          _ = 2 * (s.card + 1) := by ring
  exact hsum_rk _

/-! ### Helper for Explicit Depth-1 Upper Bounds (Instantiated with Bilinear Witnesses) -/

/-- Construct a `HasDepth1QMC F k` witness from `k` linear-form products `(u t ⬝ᵥ x) * (v t ⬝ᵥ x)`.
Note: the conclusion `HasDepth1QMC F k` asserts depth-1 quadratic complexity `≤ k` (it does not
enforce separated bilinear operands at the type level, though our instantiations below use explicit
separated bilinear operands). -/
lemma hasDepth1QMC_of_bilinear {n m k : ℕ} (F : Fin m → BFun n)
    (u v : Fin k → Vec n) (coeff : Fin m → Fin k → ZMod 2)
    (h : ∀ (x : Vec n) (j : Fin m),
      ∑ t : Fin k, coeff j t * (dotProduct (u t) x * dotProduct (v t) x) = F j x) :
    HasDepth1QMC F k := by
  refine ⟨⟨k, depth1Program u v, fun j => ⟨0, fun idx => Fin.addCases (fun _ => 0) (coeff j) idx⟩⟩,
    rfl, depth1Program_isDepth1 u v, fun x j => ?_⟩
  simp only [MCCircuit.eval, MCAffine.eval, zero_add, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right, zero_mul, Finset.sum_const_zero]
  have h1 : (∑ t : Fin k, coeff j t * (depth1Program u v).allWires x (Fin.natAdd n t)) =
      ∑ t : Fin k, coeff j t * (dotProduct (u t) x * dotProduct (v t) x) :=
    Finset.sum_congr rfl fun t _ => by rw [show (depth1Program u v).allWires x (Fin.natAdd n t) =
      (depth1Program u v).gateFun t x from rfl, depth1Program_gateFun]
  rw [h1]; exact h x j

/-- Helper: `IsQuad` for a product of two coordinate projections `x i * x j`. -/
lemma isQuad_coord_mul {n : ℕ} (i j : Fin n) : IsQuad (fun x : Vec n => x i * x j) :=
  isAffine_mul_isQuad ⟨0, Pi.single i 1, fun x => by simp⟩ ⟨0, Pi.single j 1, fun x => by simp⟩

/-- Helper: `polarMat` for a product of two coordinate projections `x i * x j` is `wedgeMat e_i e_j`. -/
lemma polarMat_coord_mul {n : ℕ} (i j : Fin n) :
    polarMat (fun x : Vec n => x i * x j) = wedgeMat (Pi.single i 1) (Pi.single j 1) := by
  have heq : (fun x : Vec n => x i * x j) =
      fun x => (0 + dotProduct (Pi.single i 1) x) * (0 + dotProduct (Pi.single j 1) x) := by
    ext x; simp
  rw [heq]; exact polarMat_aff_mul 0 0 (Pi.single i 1) (Pi.single j 1)

/-! ### Theorem 6: Exact Unrestricted `MC(TruncMul₃) = 5` (`𝔽₂[t]/(t³)`) -/

/-- Multiplication in `𝔽₂[t]/(t³)`: `(a₀, a₁, a₂, b₀, b₁, b₂) ↦ (a₀b₀, a₀b₁ + a₁b₀, a₀b₂ + a₁b₁ + a₂b₀)`. -/
def truncMul3 : Fin 3 → BFun 6
  | 0 => fun x => x 0 * x 3
  | 1 => fun x => x 0 * x 4 + x 1 * x 3
  | 2 => fun x => x 0 * x 5 + x 1 * x 4 + x 2 * x 3

lemma truncMul3_isQuad (j : Fin 3) : IsQuad (truncMul3 j) := by
  fin_cases j
  · exact isQuad_coord_mul 0 3
  · exact isQuad_add (isQuad_coord_mul 0 4) (isQuad_coord_mul 1 3)
  · exact isQuad_add (isQuad_add (isQuad_coord_mul 0 5) (isQuad_coord_mul 1 4)) (isQuad_coord_mul 2 3)

/-- Explicit 5-gate bilinear circuit for `TruncMul₃` (`HasDepth1QMC truncMul3 5`). -/
theorem mc_truncMul3_le_5 : HasDepth1QMC truncMul3 5 := by
  let u : Fin 5 → Vec 6 := ![
    ![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0]]
  let v : Fin 5 → Vec 6 := ![
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0]]
  let coeff : Fin 3 → Fin 5 → ZMod 2 := ![
    ![1, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0],
    ![0, 1, 0, 1, 1]]
  refine hasDepth1QMC_of_bilinear truncMul3 u v coeff fun x j => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  match j with
  | 0 => simp [truncMul3, u, v, coeff, Fin.sum_univ_five, dotProduct, Fin.sum_univ_six]
  | 1 =>
    simp only [truncMul3, u, v, coeff, Fin.sum_univ_five, dotProduct, Fin.sum_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc x 0 * x 3 + x 1 * x 4 + (x 0 + x 1) * (x 3 + x 4)
        = x 0 * x 4 + x 1 * x 3 + 2 * (x 0 * x 3 + x 1 * x 4) := by ring
      _ = x 0 * x 4 + x 1 * x 3 := by rw [h2, zero_mul, add_zero]
  | 2 =>
    simp only [truncMul3, u, v, coeff, Fin.sum_univ_five, dotProduct, Fin.sum_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    ring

/-- **Theorem 6 (Exact Unrestricted Multiplicative Complexity of `𝔽₂[t]/(t³)`):**
Every unrestricted XOR–AND circuit computing `truncMul3` uses at least `5` AND gates! -/
theorem mc_truncMul3_ge_5 (C : MCCircuit 6 3) (hC : C.computes truncMul3) : 5 ≤ C.mcSize := by
  have hpm0 : polarMat (truncMul3 0) = wedgeMat (Pi.single 0 1) (Pi.single 3 1) := polarMat_coord_mul 0 3
  have hpm1 : polarMat (truncMul3 1) = wedgeMat (Pi.single 0 1) (Pi.single 4 1) +
      wedgeMat (Pi.single 1 1) (Pi.single 3 1) := by
    change polarMat ((fun x : Vec 6 => x 0 * x 4) + (fun x : Vec 6 => x 1 * x 3)) = _
    rw [polarMat_add, polarMat_coord_mul, polarMat_coord_mul]
  have hpm2 : polarMat (truncMul3 2) = wedgeMat (Pi.single 0 1) (Pi.single 5 1) +
      wedgeMat (Pi.single 1 1) (Pi.single 4 1) + wedgeMat (Pi.single 2 1) (Pi.single 3 1) := by
    change polarMat (((fun x : Vec 6 => x 0 * x 5) + (fun x : Vec 6 => x 1 * x 4)) +
      (fun x : Vec 6 => x 2 * x 3)) = _
    rw [polarMat_add, polarMat_add, polarMat_coord_mul, polarMat_coord_mul, polarMat_coord_mul]
  have hli : LinearIndependent (ZMod 2) (fun j : Fin 3 => polarMat (truncMul3 j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hentry : ∀ a b : Fin 6, (∑ j : Fin 3, c j • polarMat (truncMul3 j)) a b = 0 := fun a b => by
      rw [hc]; rfl
    have h0 := hentry 0 3
    have h1 := hentry 0 4
    have h2 := hentry 0 5
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hpm0, hpm1, hpm2, wedgeMat, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
    intro j; match j with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  have hd : outDim truncMul3 = 3 := by
    unfold outDim; rw [finrank_span_eq_card hli, Fintype.card_fin]
  -- For every c : Fin 3 → ZMod 2 with c 2 = 1, polarMat(∑ c j • truncMul3 j) has full rank 6!
  have hrk6 : ∀ c : Fin 3 → ZMod 2, c 2 = 1 → quadRank (∑ j : Fin 3, c j • truncMul3 j) = 6 := by
    intro c hc2
    let M := polarMat (∑ j : Fin 3, c j • truncMul3 j)
    have hM : M = c 0 • polarMat (truncMul3 0) + c 1 • polarMat (truncMul3 1) + polarMat (truncMul3 2) := by
      dsimp only [M]
      change polarMatLin 6 (∑ j : Fin 3, c j • truncMul3 j) = _
      rw [map_sum, Fin.sum_univ_three]; simp only [map_smul, hc2, one_smul]; rfl
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      have hrow : ∀ a : Fin 6, M.mulVec x a = 0 := fun a => congr_fun hx a
      have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
      have hr3 := hrow 3; have hr4 := hrow 4; have hr5 := hrow 5
      simp only [hM, hpm0, hpm1, hpm2, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, wedgeMat, Pi.single_apply] at hr0 hr1 hr2 hr3 hr4 hr5
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
        one_mul, zero_mul] at hr0 hr1 hr2 hr3 hr4 hr5
      have hx3 : x 3 = 0 := hr2
      have hx4 : x 4 = 0 := by rw [hx3, mul_zero, zero_add] at hr1; exact hr1
      have hx5 : x 5 = 0 := by rw [hx3, hx4, mul_zero, mul_zero, zero_add, zero_add] at hr0; exact hr0
      have hx0 : x 0 = 0 := hr5
      have hx1 : x 1 = 0 := by rw [hx0, mul_zero, zero_add] at hr4; exact hr4
      have hx2 : x 2 = 0 := by rw [hx0, hx1, mul_zero, mul_zero, zero_add, zero_add] at hr3; exact hr3
      ext i; fin_cases i <;> assumption
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h
  -- Suppose C.mcSize ≤ 4! By Universal Slack-1 Rigidity (d = 3 ≤ 4), HasDepth1QMC truncMul3 4!
  by_contra hlt
  have hle : C.mcSize ≤ outDim truncMul3 + 1 := by omega
  have hqmc : HasDepth1QMC truncMul3 4 := by
    have := slack1_rigidity_d_le_4 truncMul3_isQuad (by omega) C hC hle
    rwa [hd] at this
  rcases exists_parity_check_of_hasDepth1QMC truncMul3_isQuad hli hqmc with
    ⟨u, v, L, p, hp_ne, hL_inj, _, hL_range, hL_rk⟩
  -- L maps the 4 vectors {c | c 2 = 1} injectively into {x : Fin 4 → ZMod 2 | p ⬝ᵥ x = 0 ∧ 3 ≤ wt x}!
  let S_in : Finset (Fin 3 → ZMod 2) := Finset.univ.filter fun c => c 2 = 1
  let S_out : Finset (Fin 4 → ZMod 2) := Finset.univ.filter fun x =>
    dotProduct p x = 0 ∧ 3 ≤ (Finset.univ.filter fun t : Fin 4 => x t = 1).card
  have hsub : S_in.image L ⊆ S_out := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
    have hc2 : c 2 = 1 := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL_range (L c)).mp ⟨c, rfl⟩, ?_⟩
    have h6 := hrk6 c hc2
    have hle6 : quadRank (∑ j : Fin 3, c j • truncMul3 j) ≤
        2 * (Finset.univ.filter fun t : Fin 4 => L c t = 1).card := hL_rk c
    omega
  have hcard_in : S_in.card = 4 := by decide
  have hcard_out : S_out.card ≤ 3 := by
    have hdec : ∀ q : Fin 4 → ZMod 2, q ≠ 0 →
        (Finset.univ.filter fun x : Fin 4 → ZMod 2 =>
          dotProduct q x = 0 ∧ 3 ≤ (Finset.univ.filter fun t : Fin 4 => x t = 1).card).card ≤ 3 := by
      decide
    exact hdec p hp_ne
  have himg : (S_in.image L).card = S_in.card := Finset.card_image_of_injective S_in hL_inj
  have hcard_le := Finset.card_le_card hsub
  omega

/-! ### Theorem 7: Exact Unrestricted `MC(Cross₃) = 5` (3D Binary Cross Product `u × v`) -/

/-- 3D binary cross product `(u, v) ↦ u × v` over `𝔽₂`. -/
def cross3 : Fin 3 → BFun 6
  | 0 => fun x => x 1 * x 5 + x 2 * x 4
  | 1 => fun x => x 2 * x 3 + x 0 * x 5
  | 2 => fun x => x 0 * x 4 + x 1 * x 3

lemma cross3_isQuad (j : Fin 3) : IsQuad (cross3 j) := by
  fin_cases j
  · exact isQuad_add (isQuad_coord_mul 1 5) (isQuad_coord_mul 2 4)
  · exact isQuad_add (isQuad_coord_mul 2 3) (isQuad_coord_mul 0 5)
  · exact isQuad_add (isQuad_coord_mul 0 4) (isQuad_coord_mul 1 3)

/-- Explicit 5-gate bilinear circuit for `Cross₃` (`HasDepth1QMC cross3 5`). -/
theorem mc_cross3_le_5 : HasDepth1QMC cross3 5 := by
  let u : Fin 5 → Vec 6 := ![
    ![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0]]
  let v : Fin 5 → Vec 6 := ![
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 1]]
  let coeff : Fin 3 → Fin 5 → ZMod 2 := ![
    ![1, 0, 0, 1, 1],
    ![1, 0, 1, 0, 1],
    ![1, 1, 0, 0, 0]]
  refine hasDepth1QMC_of_bilinear cross3 u v coeff fun x j => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  match j with
  | 0 =>
    simp only [cross3, u, v, coeff, Fin.sum_univ_five, dotProduct, Fin.sum_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc x 0 * x 4 + (x 0 + x 1 + x 2) * x 5 + (x 0 + x 2) * (x 4 + x 5)
        = x 1 * x 5 + x 2 * x 4 + 2 * (x 0 * x 4 + x 0 * x 5 + x 2 * x 5) := by ring
      _ = x 1 * x 5 + x 2 * x 4 := by rw [h2, zero_mul, add_zero]
  | 1 =>
    simp only [cross3, u, v, coeff, Fin.sum_univ_five, dotProduct, Fin.sum_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc x 0 * x 4 + x 2 * (x 3 + x 4 + x 5) + (x 0 + x 2) * (x 4 + x 5)
        = x 2 * x 3 + x 0 * x 5 + 2 * (x 0 * x 4 + x 2 * x 4 + x 2 * x 5) := by ring
      _ = x 2 * x 3 + x 0 * x 5 := by rw [h2, zero_mul, add_zero]
  | 2 =>
    simp only [cross3, u, v, coeff, Fin.sum_univ_five, dotProduct, Fin.sum_univ_six,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]

/-- **Theorem 7 (Exact Unrestricted Multiplicative Complexity of 3D Binary Cross Product `Cross₃`):**
Every unrestricted XOR–AND circuit computing `cross3` uses at least `5` AND gates! -/
theorem mc_cross3_ge_5 (C : MCCircuit 6 3) (hC : C.computes cross3) : 5 ≤ C.mcSize := by
  have hpm0 : polarMat (cross3 0) = wedgeMat (Pi.single 1 1) (Pi.single 5 1) +
      wedgeMat (Pi.single 2 1) (Pi.single 4 1) := by
    change polarMat ((fun x : Vec 6 => x 1 * x 5) + (fun x : Vec 6 => x 2 * x 4)) = _
    rw [polarMat_add, polarMat_coord_mul, polarMat_coord_mul]
  have hpm1 : polarMat (cross3 1) = wedgeMat (Pi.single 2 1) (Pi.single 3 1) +
      wedgeMat (Pi.single 0 1) (Pi.single 5 1) := by
    change polarMat ((fun x : Vec 6 => x 2 * x 3) + (fun x : Vec 6 => x 0 * x 5)) = _
    rw [polarMat_add, polarMat_coord_mul, polarMat_coord_mul]
  have hpm2 : polarMat (cross3 2) = wedgeMat (Pi.single 0 1) (Pi.single 4 1) +
      wedgeMat (Pi.single 1 1) (Pi.single 3 1) := by
    change polarMat ((fun x : Vec 6 => x 0 * x 4) + (fun x : Vec 6 => x 1 * x 3)) = _
    rw [polarMat_add, polarMat_coord_mul, polarMat_coord_mul]
  have hli : LinearIndependent (ZMod 2) (fun j : Fin 3 => polarMat (cross3 j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hentry : ∀ a b : Fin 6, (∑ j : Fin 3, c j • polarMat (cross3 j)) a b = 0 := fun a b => by
      rw [hc]; rfl
    have h0 := hentry 1 5; have h1 := hentry 2 3; have h2 := hentry 0 4
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hpm0, hpm1, hpm2, wedgeMat, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
    intro j; match j with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2
  have hd : outDim cross3 = 3 := by
    unfold outDim; rw [finrank_span_eq_card hli, Fintype.card_fin]
  -- Every nonzero c : Fin 3 → ZMod 2 has quadRank(∑ c j • cross3 j) ≥ 4 (in fact = 4, via ker dim = 2)!
  have hrk4 : ∀ c : Fin 3 → ZMod 2, c ≠ 0 → 4 ≤ quadRank (∑ j : Fin 3, c j • cross3 j) := by
    intro c hc
    -- By symmetry / direct check on ker M: M(u, v) = (c × v, c × u), so ker M = {(a•c, b•c)} has card 4!
    let M := polarMat (∑ j : Fin 3, c j • cross3 j)
    have hM : M = c 0 • polarMat (cross3 0) + c 1 • polarMat (cross3 1) + c 2 • polarMat (cross3 2) := by
      dsimp only [M]; change polarMatLin 6 (∑ j : Fin 3, c j • cross3 j) = _
      rw [map_sum, Fin.sum_univ_three]; simp only [map_smul]; rfl
    let uVec : Vec 6 := ![c 0, c 1, c 2, 0, 0, 0]
    let vVec : Vec 6 := ![0, 0, 0, c 0, c 1, c 2]
    have hker_le : LinearMap.ker M.mulVecLin ≤ Submodule.span (ZMod 2) {uVec, vVec} := by
      intro x hx
      have hrow : ∀ a : Fin 6, M.mulVec x a = 0 := fun a => congr_fun hx a
      have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
      have hr3 := hrow 3; have hr4 := hrow 4; have hr5 := hrow 5
      simp only [hM, hpm0, hpm1, hpm2, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, wedgeMat, Pi.single_apply] at hr0 hr1 hr2 hr3 hr4 hr5
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
        zero_mul] at hr0 hr1 hr2 hr3 hr4 hr5
      -- Solve for (a, b) ∈ ZMod 2 such that (x 0, x 1, x 2) = a • c and (x 3, x 4, x 5) = b • c!
      have hcol : ∀ (a0 a1 a2 : ZMod 2),
          c 2 * a1 + c 1 * a2 = 0 → c 2 * a0 + c 0 * a2 = 0 → c 1 * a0 + c 0 * a1 = 0 →
          ∃ s : ZMod 2, a0 = s * c 0 ∧ a1 = s * c 1 ∧ a2 = s * c 2 := by
        intro a0 a1 a2 e0 e1 e2
        have hne : c 0 = 1 ∨ c 1 = 1 ∨ c 2 = 1 := by
          by_contra h; push Not at h; apply hc; ext i
          fin_cases i <;> (rcases zmod2_eq_zero_or_one (c _) with h0 | h1; exact h0; simp_all)
        rcases hne with h0 | h1 | h2
        · refine ⟨a0, by simp [h0], ?_, ?_⟩
          · rw [h0, one_mul] at e2
            calc a1 = (c 1 * a0 + a1) + c 1 * a0 := by rw [add_comm (c 1 * a0), add_assoc, zmod2_add_self, add_zero]
              _ = a0 * c 1 := by rw [e2, zero_add, mul_comm]
          · rw [h0, one_mul] at e1
            calc a2 = (c 2 * a0 + a2) + c 2 * a0 := by rw [add_comm (c 2 * a0), add_assoc, zmod2_add_self, add_zero]
              _ = a0 * c 2 := by rw [e1, zero_add, mul_comm]
        · refine ⟨a1, ?_, by simp [h1], ?_⟩
          · rw [h1, one_mul] at e2
            calc a0 = (a0 + c 0 * a1) + c 0 * a1 := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = a1 * c 0 := by rw [e2, zero_add, mul_comm]
          · rw [h1, one_mul] at e0
            calc a2 = (c 2 * a1 + a2) + c 2 * a1 := by rw [add_comm (c 2 * a1), add_assoc, zmod2_add_self, add_zero]
              _ = a1 * c 2 := by rw [e0, zero_add, mul_comm]
        · refine ⟨a2, ?_, ?_, by simp [h2]⟩
          · rw [h2, one_mul] at e1
            calc a0 = (a0 + c 0 * a2) + c 0 * a2 := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = a2 * c 0 := by rw [e1, zero_add, mul_comm]
          · rw [h2, one_mul] at e0
            calc a1 = (a1 + c 1 * a2) + c 1 * a2 := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = a2 * c 1 := by rw [e0, zero_add, mul_comm]
      have hu := hcol (x 0) (x 1) (x 2) hr3 hr4 hr5
      have hv := hcol (x 3) (x 4) (x 5) hr0 hr1 hr2
      rcases hu with ⟨su, hu0, hu1, hu2⟩
      rcases hv with ⟨sv, hv0, hv1, hv2⟩
      rw [Submodule.mem_span_pair]
      refine ⟨su, sv, ?_⟩
      ext i; fin_cases i <;> simp [uVec, vVec, hu0, hu1, hu2, hv0, hv1, hv2]
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) ≤ 2 := by
      calc Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin)
          ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {uVec, vVec}) := Submodule.finrank_mono hker_le
        _ ≤ 2 := by
            have hsp : Submodule.span (ZMod 2) {uVec, vVec} = Submodule.span (ZMod 2) (Set.range ![uVec, vVec]) := by
              congr 1; ext w; simp [Set.range, Fin.exists_fin_two, eq_comm]
            rw [hsp]
            calc Module.finrank (ZMod 2) _ ≤ (Set.range ![uVec, vVec]).toFinset.card := finrank_span_le_card _
              _ ≤ Fintype.card (Fin 2) := by rw [Set.toFinset_range]; exact Finset.card_image_le
              _ = 2 := Fintype.card_fin 2
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at h
    change M.rank + Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 6 at h
    change 4 ≤ M.rank
    omega
  -- Suppose C.mcSize ≤ 4! By Slack-1 Rigidity, HasDepth1QMC cross3 4!
  by_contra hlt
  have hqmc : HasDepth1QMC cross3 4 := by
    have := slack1_rigidity_d_le_4 cross3_isQuad (by omega) C hC (by omega)
    rwa [hd] at this
  rcases exists_parity_check_of_hasDepth1QMC cross3_isQuad hli hqmc with
    ⟨u, v, L, p, hp_ne, hL_inj, hL_sum, hL_range, hL_rk⟩
  -- Since every nonzero c has quadRank ≥ 4, no x ∈ range L has wt(x) = 1!
  have hnowt1 : ∀ x : Fin 4 → ZMod 2, dotProduct p x = 0 →
      (Finset.univ.filter fun t : Fin 4 => x t = 1).card ≠ 1 := by
    intro x hpx hwt1
    rcases (hL_range x).mpr hpx with ⟨c, rfl⟩
    have hc_ne : c ≠ 0 := by
      intro h0; subst h0; simp only [map_zero, Pi.zero_apply] at hwt1
      have : (Finset.univ.filter fun _ : Fin 4 => (0 : ZMod 2) = 1).card = 0 := by decide
      omega
    have h4 := hrk4 c hc_ne
    have hle : quadRank (∑ j : Fin 3, c j • cross3 j) ≤
        2 * (Finset.univ.filter fun t : Fin 4 => L c t = 1).card := hL_rk c
    omega
  -- Hence p = ![1, 1, 1, 1]!
  have hp_all1 : p = ![1, 1, 1, 1] := by
    have hdec : ∀ q : Fin 4 → ZMod 2, q ≠ 0 →
        (∀ x : Fin 4 → ZMod 2, dotProduct q x = 0 →
          (Finset.univ.filter fun t : Fin 4 => x t = 1).card ≠ 1) → q = ![1, 1, 1, 1] := by
      decide
    exact hdec p hp_ne hnowt1
  -- Pull back ![1, 1, 0, 0] and ![0, 1, 1, 0] in range L!
  rcases (hL_range ![1, 1, 0, 0]).mpr (by rw [hp_all1]; decide) with ⟨c₁, hc₁⟩
  rcases (hL_range ![0, 1, 1, 0]).mpr (by rw [hp_all1]; decide) with ⟨c₂, hc₂⟩
  have hc1_ne : c₁ ≠ 0 := fun h0 => by rw [h0, map_zero] at hc₁; exact absurd (congr_fun hc₁ 0) (by decide)
  have hc2_ne : c₂ ≠ 0 := fun h0 => by rw [h0, map_zero] at hc₂; exact absurd (congr_fun hc₂ 1) (by decide)
  have hc12_ne : c₁ ≠ c₂ := fun h => by
    rw [h] at hc₁; have := hc₁.symm.trans hc₂; exact absurd (congr_fun this 0) (by decide)
  -- For ANY two distinct nonzero c₁, c₂ : Fin 3 → ZMod 2, find a basis d₁, d₂, d₃ of 𝔽₂³ with
  -- d₂ × d₃ = c₁ and d₃ × d₁ = c₂ (Lagrange / cofactor dual basis)!
  have hex_dual3 : ∃ d₁ d₂ d₃ : Fin 3 → ZMod 2,
      (∀ a b c : ZMod 2, a • d₁ + b • d₂ + c • d₃ = 0 → a = 0 ∧ b = 0 ∧ c = 0) ∧
      (![d₂ 1 * d₃ 2 + d₂ 2 * d₃ 1, d₂ 2 * d₃ 0 + d₂ 0 * d₃ 2, d₂ 0 * d₃ 1 + d₂ 1 * d₃ 0] = c₁) ∧
      (![d₃ 1 * d₁ 2 + d₃ 2 * d₁ 1, d₃ 2 * d₁ 0 + d₃ 0 * d₁ 2, d₃ 0 * d₁ 1 + d₃ 1 * d₁ 0] = c₂) := by
    -- Pick c₃ completing (c₁, c₂) to det = 1, and set d₁ = c₂ × c₃, d₂ = c₃ × c₁, d₃ = c₁ × c₂!
    have hex_c3 : ∃ c₃ : Fin 3 → ZMod 2,
        c₁ 0 * (c₂ 1 * c₃ 2 + c₂ 2 * c₃ 1) + c₁ 1 * (c₂ 2 * c₃ 0 + c₂ 0 * c₃ 2) +
        c₁ 2 * (c₂ 0 * c₃ 1 + c₂ 1 * c₃ 0) = 1 := by
      have hdec : ∀ a b : Fin 3 → ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b →
          ∃ c : Fin 3 → ZMod 2,
            a 0 * (b 1 * c 2 + b 2 * c 1) + a 1 * (b 2 * c 0 + b 0 * c 2) +
            a 2 * (b 0 * c 1 + b 1 * c 0) = 1 := by decide
      exact hdec c₁ c₂ hc1_ne hc2_ne hc12_ne
    rcases hex_c3 with ⟨c₃, hdet⟩
    let d₁ : Fin 3 → ZMod 2 := ![c₂ 1 * c₃ 2 + c₂ 2 * c₃ 1, c₂ 2 * c₃ 0 + c₂ 0 * c₃ 2, c₂ 0 * c₃ 1 + c₂ 1 * c₃ 0]
    let d₂ : Fin 3 → ZMod 2 := ![c₃ 1 * c₁ 2 + c₃ 2 * c₁ 1, c₃ 2 * c₁ 0 + c₃ 0 * c₁ 2, c₃ 0 * c₁ 1 + c₃ 1 * c₁ 0]
    let d₃ : Fin 3 → ZMod 2 := ![c₁ 1 * c₂ 2 + c₁ 2 * c₂ 1, c₁ 2 * c₂ 0 + c₁ 0 * c₂ 2, c₁ 0 * c₂ 1 + c₁ 1 * c₂ 0]
    refine ⟨d₁, d₂, d₃, ?_, ?_, ?_⟩
    · intro a b c hsum
      -- Dot hsum with c₁, c₂, c₃: d₁·c₁ = hdet = 1, d₂·c₁ = 0, d₃·c₁ = 0!
      have hcheck : ∀ x y z : Fin 3 → ZMod 2,
          x 0 * (y 1 * z 2 + y 2 * z 1) + x 1 * (y 2 * z 0 + y 0 * z 2) +
          x 2 * (y 0 * z 1 + y 1 * z 0) = 1 →
          ∀ a b c : ZMod 2,
            a • ![y 1 * z 2 + y 2 * z 1, y 2 * z 0 + y 0 * z 2, y 0 * z 1 + y 1 * z 0] +
            b • ![z 1 * x 2 + z 2 * x 1, z 2 * x 0 + z 0 * x 2, z 0 * x 1 + z 1 * x 0] +
            c • ![x 1 * y 2 + x 2 * y 1, x 2 * y 0 + x 0 * y 2, x 0 * y 1 + x 1 * y 0] = 0 →
            a = 0 ∧ b = 0 ∧ c = 0 := by decide
      exact hcheck c₁ c₂ c₃ hdet a b c hsum
    · have hcheck : ∀ x y z : Fin 3 → ZMod 2,
          x 0 * (y 1 * z 2 + y 2 * z 1) + x 1 * (y 2 * z 0 + y 0 * z 2) +
          x 2 * (y 0 * z 1 + y 1 * z 0) = 1 →
          let e₂ : Fin 3 → ZMod 2 := ![z 1 * x 2 + z 2 * x 1, z 2 * x 0 + z 0 * x 2, z 0 * x 1 + z 1 * x 0]
          let e₃ : Fin 3 → ZMod 2 := ![x 1 * y 2 + x 2 * y 1, x 2 * y 0 + x 0 * y 2, x 0 * y 1 + x 1 * y 0]
          ![e₂ 1 * e₃ 2 + e₂ 2 * e₃ 1, e₂ 2 * e₃ 0 + e₂ 0 * e₃ 2, e₂ 0 * e₃ 1 + e₂ 1 * e₃ 0] = x := by decide
      exact hcheck c₁ c₂ c₃ hdet
    · have hcheck : ∀ x y z : Fin 3 → ZMod 2,
          x 0 * (y 1 * z 2 + y 2 * z 1) + x 1 * (y 2 * z 0 + y 0 * z 2) +
          x 2 * (y 0 * z 1 + y 1 * z 0) = 1 →
          let e₁ : Fin 3 → ZMod 2 := ![y 1 * z 2 + y 2 * z 1, y 2 * z 0 + y 0 * z 2, y 0 * z 1 + y 1 * z 0]
          let e₃ : Fin 3 → ZMod 2 := ![x 1 * y 2 + x 2 * y 1, x 2 * y 0 + x 0 * y 2, x 0 * y 1 + x 1 * y 0]
          ![e₃ 1 * e₁ 2 + e₃ 2 * e₁ 1, e₃ 2 * e₁ 0 + e₃ 0 * e₁ 2, e₃ 0 * e₁ 1 + e₃ 1 * e₁ 0] = y := by decide
      exact hcheck c₁ c₂ c₃ hdet
  rcases hex_dual3 with ⟨d₁, d₂, d₃, hd_li, hd_c1, hd_c2⟩
  -- Embed into 6 linearly independent vectors in Vec 6:
  let y : Fin 6 → Vec 6 := ![
    ![d₃ 0, d₃ 1, d₃ 2, 0, 0, 0],
    ![0, 0, 0, d₃ 0, d₃ 1, d₃ 2],
    ![0, 0, 0, d₂ 0, d₂ 1, d₂ 2],
    ![d₂ 0, d₂ 1, d₂ 2, 0, 0, 0],
    ![0, 0, 0, d₁ 0, d₁ 1, d₁ 2],
    ![d₁ 0, d₁ 1, d₁ 2, 0, 0, 0]]
  have hy_li : LinearIndependent (ZMod 2) y := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hleft : a 5 • d₁ + a 3 • d₂ + a 0 • d₃ = 0 := by
      ext i
      match i with
      | 0 =>
        have hi := congr_fun ha 0
        simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
          smul_eq_mul, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, add_zero] at hi ⊢
        rw [← hi]; ring
      | 1 =>
        have hi := congr_fun ha 1
        simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
          smul_eq_mul, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, add_zero] at hi ⊢
        rw [← hi]; ring
      | 2 =>
        have hi := congr_fun ha 2
        simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
          smul_eq_mul, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, add_zero] at hi ⊢
        rw [← hi]; ring
    have hright : a 4 • d₁ + a 2 • d₂ + a 1 • d₃ = 0 := by
      ext i
      match i with
      | 0 =>
        have hi := congr_fun ha 3
        simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
          smul_eq_mul, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, add_zero, zero_add] at hi ⊢
        rw [← hi]; ring
      | 1 =>
        have hi := congr_fun ha 4
        simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
          smul_eq_mul, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, add_zero, zero_add] at hi ⊢
        rw [← hi]; ring
      | 2 =>
        have hi := congr_fun ha 5
        simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply,
          smul_eq_mul, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, add_zero, zero_add] at hi ⊢
        rw [← hi]; ring
    rcases hd_li _ _ _ hleft with ⟨h5, h3, h0⟩
    rcases hd_li _ _ _ hright with ⟨h4, h2, h1⟩
    intro i; fin_cases i <;> assumption
  have hlag : ∀ p q : Fin 3 → ZMod 2,
      ∑ j : Fin 3, (![p 1 * q 2 + p 2 * q 1, p 2 * q 0 + p 0 * q 2, p 0 * q 1 + p 1 * q 0] : Fin 3 → ZMod 2) j •
          polarMat (cross3 j) =
        wedgeMat ![q 0, q 1, q 2, 0, 0, 0] ![0, 0, 0, p 0, p 1, p 2] +
        wedgeMat ![0, 0, 0, q 0, q 1, q 2] ![p 0, p 1, p 2, 0, 0, 0] := by
    intro p q
    let cpq : Fin 3 → ZMod 2 := ![p 1 * q 2 + p 2 * q 1, p 2 * q 0 + p 0 * q 2, p 0 * q 1 + p 1 * q 0]
    let u₁ : Vec 6 := ![q 0, q 1, q 2, 0, 0, 0]
    let v₁ : Vec 6 := ![0, 0, 0, p 0, p 1, p 2]
    let u₂ : Vec 6 := ![0, 0, 0, q 0, q 1, q 2]
    let v₂ : Vec 6 := ![p 0, p 1, p 2, 0, 0, 0]
    have hfun : (∑ j : Fin 3, cpq j • cross3 j) =
        (fun x => (0 + dotProduct u₁ x) * (0 + dotProduct v₁ x)) +
        (fun x => (0 + dotProduct u₂ x) * (0 + dotProduct v₂ x)) := by
      ext x
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        cpq, cross3, u₁, v₁, u₂, v₂, dotProduct, Fin.sum_univ_six, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add]
      calc (p 1 * q 2 + p 2 * q 1) * (x 1 * x 5 + x 2 * x 4) +
            (p 2 * q 0 + p 0 * q 2) * (x 2 * x 3 + x 0 * x 5) +
            (p 0 * q 1 + p 1 * q 0) * (x 0 * x 4 + x 1 * x 3)
          = (q 0 * x 0 + q 1 * x 1 + q 2 * x 2) * (p 0 * x 3 + p 1 * x 4 + p 2 * x 5) +
            (q 0 * x 3 + q 1 * x 4 + q 2 * x 5) * (p 0 * x 0 + p 1 * x 1 + p 2 * x 2) -
            2 * (p 0 * q 0 * x 0 * x 3 + p 1 * q 1 * x 1 * x 4 + p 2 * q 2 * x 2 * x 5) := by ring
        _ = (q 0 * x 0 + q 1 * x 1 + q 2 * x 2) * (p 0 * x 3 + p 1 * x 4 + p 2 * x 5) +
            (q 0 * x 3 + q 1 * x 4 + q 2 * x 5) * (p 0 * x 0 + p 1 * x 1 + p 2 * x 2) := by
            rw [h2, zero_mul, sub_zero]
    have hpm : ∑ j : Fin 3, cpq j • polarMat (cross3 j) = polarMat (∑ j : Fin 3, cpq j • cross3 j) := by
      change _ = polarMatLin 6 (∑ j : Fin 3, cpq j • cross3 j)
      rw [map_sum]; simp_rw [map_smul]; rfl
    change ∑ j : Fin 3, cpq j • polarMat (cross3 j) = wedgeMat u₁ v₁ + wedgeMat u₂ v₂
    rw [hpm, hfun, polarMat_add, polarMat_aff_mul, polarMat_aff_mul]
  have hM1 : wedgeMat (y 0) (y 2) + wedgeMat (y 1) (y 3) = wedgeMat (u 0) (v 0) + wedgeMat (u 1) (v 1) := by
    have hl := hlag d₂ d₃
    rw [hd_c1] at hl
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hl, hL_sum c₁, hc₁]
    simp [Fin.sum_univ_four]
  have hM2 : wedgeMat (y 0) (y 4) + wedgeMat (y 1) (y 5) = wedgeMat (u 1) (v 1) + wedgeMat (u 2) (v 2) := by
    have hl := hlag d₁ d₃
    have hswap : (![d₁ 1 * d₃ 2 + d₁ 2 * d₃ 1, d₁ 2 * d₃ 0 + d₁ 0 * d₃ 2, d₁ 0 * d₃ 1 + d₁ 1 * d₃ 0] : Fin 3 → ZMod 2) = c₂ := by
      rw [← hd_c2]; ext i; match i with | 0 => simp [add_comm, mul_comm] | 1 => simp [add_comm, mul_comm] | 2 => simp [add_comm, mul_comm]
    rw [hswap] at hl
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hl, hL_sum c₂, hc₂]
    simp [Fin.sum_univ_four]
  exact no_three_wedges_span_two_pairings hy_li (u 0) (v 0) (u 1) (v 1) (u 2) (v 2) hM1 hM2

/-! ### Theorem 8: Exact Unrestricted `MC(F2MM₂) = 7` (Self-Contained Slack-1 Rigidity Proof with Small Kernel-Checked `decide` Lemmas) -/

/-- `2 × 2` binary matrix multiplication `(a₀₀, a₀₁, a₁₀, a₁₁, b₀₀, b₀₁, b₁₀, b₁₁) ↦ (c₀₀, c₀₁, c₁₀, c₁₁)`. -/
def f2mm2 : Fin 4 → BFun 8
  | 0 => fun x => x 0 * x 4 + x 1 * x 6
  | 1 => fun x => x 0 * x 5 + x 1 * x 7
  | 2 => fun x => x 2 * x 4 + x 3 * x 6
  | 3 => fun x => x 2 * x 5 + x 3 * x 7

lemma f2mm2_isQuad (j : Fin 4) : IsQuad (f2mm2 j) := by
  fin_cases j
  · exact isQuad_add (isQuad_coord_mul 0 4) (isQuad_coord_mul 1 6)
  · exact isQuad_add (isQuad_coord_mul 0 5) (isQuad_coord_mul 1 7)
  · exact isQuad_add (isQuad_coord_mul 2 4) (isQuad_coord_mul 3 6)
  · exact isQuad_add (isQuad_coord_mul 2 5) (isQuad_coord_mul 3 7)

/-- Strassen's (1969) 7-gate bilinear upper bound for `F2MM₂` (`HasDepth1QMC f2mm2 7`). -/
theorem mc_f2mm2_le_7 : HasDepth1QMC f2mm2 7 := by
  let u : Fin 7 → Vec 8 := ![
    ![1, 0, 0, 1, 0, 0, 0, 0], -- a00 + a11
    ![0, 0, 1, 1, 0, 0, 0, 0], -- a10 + a11
    ![1, 0, 0, 0, 0, 0, 0, 0], -- a00
    ![0, 0, 0, 1, 0, 0, 0, 0], -- a11
    ![1, 1, 0, 0, 0, 0, 0, 0], -- a00 + a01
    ![1, 0, 1, 0, 0, 0, 0, 0], -- a00 + a10
    ![0, 1, 0, 1, 0, 0, 0, 0]] -- a01 + a11
  let v : Fin 7 → Vec 8 := ![
    ![0, 0, 0, 0, 1, 0, 0, 1], -- b00 + b11
    ![0, 0, 0, 0, 1, 0, 0, 0], -- b00
    ![0, 0, 0, 0, 0, 1, 0, 1], -- b01 + b11
    ![0, 0, 0, 0, 1, 0, 1, 0], -- b00 + b10
    ![0, 0, 0, 0, 0, 0, 0, 1], -- b11
    ![0, 0, 0, 0, 1, 1, 0, 0], -- b00 + b01
    ![0, 0, 0, 0, 0, 0, 1, 1]] -- b10 + b11
  let coeff : Fin 4 → Fin 7 → ZMod 2 := ![
    ![1, 0, 0, 1, 1, 0, 1],
    ![0, 0, 1, 0, 1, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0],
    ![1, 1, 1, 0, 0, 1, 0]]
  refine hasDepth1QMC_of_bilinear f2mm2 u v coeff fun x j => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  match j with
  | 0 =>
    simp only [f2mm2, u, v, coeff, Fin.sum_univ_seven, dotProduct, Fin.sum_univ_eight,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc (x 0 + x 3) * (x 4 + x 7) + x 3 * (x 4 + x 6) + (x 0 + x 1) * x 7 + (x 1 + x 3) * (x 6 + x 7)
        = x 0 * x 4 + x 1 * x 6 + 2 * (x 0 * x 7 + x 1 * x 7 + x 3 * x 4 + x 3 * x 6 + x 3 * x 7) := by ring
      _ = x 0 * x 4 + x 1 * x 6 := by rw [h2, zero_mul, add_zero]
  | 1 =>
    simp only [f2mm2, u, v, coeff, Fin.sum_univ_seven, dotProduct, Fin.sum_univ_eight,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc x 0 * (x 5 + x 7) + (x 0 + x 1) * x 7
        = x 0 * x 5 + x 1 * x 7 + 2 * (x 0 * x 7) := by ring
      _ = x 0 * x 5 + x 1 * x 7 := by rw [h2, zero_mul, add_zero]
  | 2 =>
    simp only [f2mm2, u, v, coeff, Fin.sum_univ_seven, dotProduct, Fin.sum_univ_eight,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc (x 2 + x 3) * x 4 + x 3 * (x 4 + x 6)
        = x 2 * x 4 + x 3 * x 6 + 2 * (x 3 * x 4) := by ring
      _ = x 2 * x 4 + x 3 * x 6 := by rw [h2, zero_mul, add_zero]
  | 3 =>
    simp only [f2mm2, u, v, coeff, Fin.sum_univ_seven, dotProduct, Fin.sum_univ_eight,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc (x 0 + x 3) * (x 4 + x 7) + (x 2 + x 3) * x 4 + x 0 * (x 5 + x 7) + (x 0 + x 2) * (x 4 + x 5)
        = x 2 * x 5 + x 3 * x 7 + 2 * (x 0 * x 4 + x 0 * x 5 + x 0 * x 7 + x 2 * x 4 + x 3 * x 4) := by ring
      _ = x 2 * x 5 + x 3 * x 7 := by rw [h2, zero_mul, add_zero]

/-- **Theorem 8 (Exact Unrestricted Multiplicative Complexity of `2 × 2` Binary Matrix Multiplication):**
No unrestricted Boolean XOR–AND circuit of `≤ 6` AND gates computes `f2mm2`.
*(Originally established by Vaibhav Tulsyan, with an existing computer-free hand proof by Yuki Obuchi;
formalized here via Hyperplane Restriction + `slack1_rigidity_d_le_4` + 5-case parity check + colspace rigidity,
avoiding external exhaustive search and using only small kernel-reduced finite `decide` checks over `𝔽₂⁴`/`𝔽₂⁵`.)* -/
theorem mc_f2mm2_ge_7 (C : MCCircuit 8 4) (hC : C.computes f2mm2) : 7 ≤ C.mcSize := by
  -- Determinant and outer product helpers on M₂(𝔽₂) ≅ (Fin 4 → ZMod 2):
  let det2 : (Fin 4 → ZMod 2) → ZMod 2 := fun c => c 0 * c 3 + c 1 * c 2
  let outer2 : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) → (Fin 4 → ZMod 2) :=
    fun r s => ![r 0 * s 0, r 0 * s 1, r 1 * s 0, r 1 * s 1]
  let aVec : (Fin 2 → ZMod 2) → Fin 2 → Vec 8 := fun r col =>
    if col = 0 then ![r 0, 0, r 1, 0, 0, 0, 0, 0] else ![0, r 0, 0, r 1, 0, 0, 0, 0]
  let bVec : (Fin 2 → ZMod 2) → Fin 2 → Vec 8 := fun s row =>
    if row = 0 then ![0, 0, 0, 0, s 0, s 1, 0, 0] else ![0, 0, 0, 0, 0, 0, s 0, s 1]
  -- Polar matrices of f2mm2:
  have hpm0 : polarMat (f2mm2 0) = wedgeMat (Pi.single 0 1) (Pi.single 4 1) + wedgeMat (Pi.single 1 1) (Pi.single 6 1) := by
    change polarMat ((fun x : Vec 8 => x 0 * x 4) + (fun x : Vec 8 => x 1 * x 6)) = _
    rw [polarMat_add, polarMat_coord_mul, polarMat_coord_mul]
  have hpm1 : polarMat (f2mm2 1) = wedgeMat (Pi.single 0 1) (Pi.single 5 1) + wedgeMat (Pi.single 1 1) (Pi.single 7 1) := by
    change polarMat ((fun x : Vec 8 => x 0 * x 5) + (fun x : Vec 8 => x 1 * x 7)) = _
    rw [polarMat_add, polarMat_coord_mul, polarMat_coord_mul]
  have hpm2 : polarMat (f2mm2 2) = wedgeMat (Pi.single 2 1) (Pi.single 4 1) + wedgeMat (Pi.single 3 1) (Pi.single 6 1) := by
    change polarMat ((fun x : Vec 8 => x 2 * x 4) + (fun x : Vec 8 => x 3 * x 6)) = _
    rw [polarMat_add, polarMat_coord_mul, polarMat_coord_mul]
  have hpm3 : polarMat (f2mm2 3) = wedgeMat (Pi.single 2 1) (Pi.single 5 1) + wedgeMat (Pi.single 3 1) (Pi.single 7 1) := by
    change polarMat ((fun x : Vec 8 => x 2 * x 5) + (fun x : Vec 8 => x 3 * x 7)) = _
    rw [polarMat_add, polarMat_coord_mul, polarMat_coord_mul]
  -- Helper 1: For every invertible c (det2 c = 1), polarMat(∑ c j • f2mm2 j) has rank 8!
  have hinv_rk8 : ∀ c : Fin 4 → ZMod 2, det2 c = 1 →
      (∑ j : Fin 4, c j • polarMat (f2mm2 j)).rank = 8 := by
    intro c hdet
    let M := ∑ j : Fin 4, c j • polarMat (f2mm2 j)
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      have hrow : ∀ a : Fin 8, M.mulVec x a = 0 := fun a => congr_fun hx a
      have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2; have hr3 := hrow 3
      have hr4 := hrow 4; have hr5 := hrow 5; have hr6 := hrow 6; have hr7 := hrow 7
      simp only [M, Fin.sum_univ_four, hpm0, hpm1, hpm2, hpm3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_eight, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, wedgeMat,
        Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        one_mul, zero_mul, add_zero, zero_add] at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7
      have solve2 : ∀ (p q : ZMod 2), c 0 * p + c 1 * q = 0 → c 2 * p + c 3 * q = 0 → p = 0 ∧ q = 0 := by
        intro p q e1 e2
        have hp : det2 c * p = 0 := by
          dsimp only [det2]
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc (c 0 * c 3 + c 1 * c 2) * p
              = (c 0 * c 3 + c 1 * c 2) * p + 2 * (c 1 * c 3 * q) := by rw [h2, zero_mul, add_zero]
            _ = c 3 * (c 0 * p + c 1 * q) + c 1 * (c 2 * p + c 3 * q) := by ring
            _ = 0 := by rw [e1, e2]; ring
        have hq : det2 c * q = 0 := by
          dsimp only [det2]
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc (c 0 * c 3 + c 1 * c 2) * q
              = (c 0 * c 3 + c 1 * c 2) * q + 2 * (c 0 * c 2 * p) := by rw [h2, zero_mul, add_zero]
            _ = c 2 * (c 0 * p + c 1 * q) + c 0 * (c 2 * p + c 3 * q) := by ring
            _ = 0 := by rw [e1, e2]; ring
        rw [hdet, one_mul] at hp hq; exact ⟨hp, hq⟩
      have solve2T : ∀ (p q : ZMod 2), c 0 * p + c 2 * q = 0 → c 1 * p + c 3 * q = 0 → p = 0 ∧ q = 0 := by
        intro p q e1 e2
        have hp : det2 c * p = 0 := by
          dsimp only [det2]
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc (c 0 * c 3 + c 1 * c 2) * p
              = (c 0 * c 3 + c 1 * c 2) * p + 2 * (c 2 * c 3 * q) := by rw [h2, zero_mul, add_zero]
            _ = c 3 * (c 0 * p + c 2 * q) + c 2 * (c 1 * p + c 3 * q) := by ring
            _ = 0 := by rw [e1, e2]; ring
        have hq : det2 c * q = 0 := by
          dsimp only [det2]
          have h2 : (2 : ZMod 2) = 0 := rfl
          calc (c 0 * c 3 + c 1 * c 2) * q
              = (c 0 * c 3 + c 1 * c 2) * q + 2 * (c 0 * c 1 * p) := by rw [h2, zero_mul, add_zero]
            _ = c 1 * (c 0 * p + c 2 * q) + c 0 * (c 1 * p + c 3 * q) := by ring
            _ = 0 := by rw [e1, e2]; ring
        rw [hdet, one_mul] at hp hq; exact ⟨hp, hq⟩
      rcases solve2 (x 4) (x 5) hr0 hr2 with ⟨hx4, hx5⟩
      rcases solve2 (x 6) (x 7) hr1 hr3 with ⟨hx6, hx7⟩
      rcases solve2T (x 0) (x 2) hr4 hr5 with ⟨hx0, hx2⟩
      rcases solve2T (x 1) (x 3) hr6 hr7 with ⟨hx1, hx3⟩
      ext i; fin_cases i <;> assumption
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h
  -- Helper 2: For every outer product c = outer2 r s, prove polarMat via polarMat_aff_mul (5 lines, instant!)
  have houter_eq : ∀ r s : Fin 2 → ZMod 2,
      ∑ j : Fin 4, outer2 r s j • polarMat (f2mm2 j) =
        wedgeMat (aVec r 0) (bVec s 0) + wedgeMat (aVec r 1) (bVec s 1) := by
    intro r s
    have hfun : (∑ j : Fin 4, outer2 r s j • f2mm2 j) =
        (fun x => (0 + dotProduct (aVec r 0) x) * (0 + dotProduct (bVec s 0) x)) +
        (fun x => (0 + dotProduct (aVec r 1) x) * (0 + dotProduct (bVec s 1) x)) := by
      ext x
      simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        outer2, f2mm2, aVec, bVec, dotProduct, Fin.sum_univ_eight, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add]
      ring
    have hpm : ∑ j : Fin 4, outer2 r s j • polarMat (f2mm2 j) =
        polarMat (∑ j : Fin 4, outer2 r s j • f2mm2 j) := by
      change _ = polarMatLin 8 (∑ j : Fin 4, outer2 r s j • f2mm2 j)
      rw [map_sum]; simp_rw [map_smul]; rfl
    rw [hpm, hfun, polarMat_add, polarMat_aff_mul, polarMat_aff_mul]
  have houter_range : ∀ r s : Fin 2 → ZMod 2, r ≠ 0 → s ≠ 0 →
      LinearMap.range (wedgeMat (aVec r 0) (bVec s 0) + wedgeMat (aVec r 1) (bVec s 1)).mulVecLin =
        Submodule.span (ZMod 2) {aVec r 0, aVec r 1, bVec s 0, bVec s 1} ∧
      (wedgeMat (aVec r 0) (bVec s 0) + wedgeMat (aVec r 1) (bVec s 1)).rank = 4 := by
    intro r s hr hs
    have hr_ex : ∃ i : Fin 2, r i = 1 := by
      by_contra h; push Not at h; apply hr; ext i
      rcases zmod2_eq_zero_or_one (r i) with h0 | h1; exact h0; exact (h i h1).elim
    have hs_ex : ∃ i : Fin 2, s i = 1 := by
      by_contra h; push Not at h; apply hs; ext i
      rcases zmod2_eq_zero_or_one (s i) with h0 | h1; exact h0; exact (h i h1).elim
    rcases hr_ex with ⟨ir, hir⟩; rcases hs_ex with ⟨is, his⟩
    -- 4 linear independence of (aVec r 0, aVec r 1, bVec s 0, bVec s 1):
    let z : Fin 4 → Vec 8 := ![aVec r 0, aVec r 1, bVec s 0, bVec s 1]
    have hz_li : LinearIndependent (ZMod 2) z := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have ha0 : a 0 = 0 := by
        match ir with
        | 0 => have := congr_fun ha 0; simpa [z, aVec, bVec, Fin.sum_univ_four, hir] using this
        | 1 => have := congr_fun ha 2; simpa [z, aVec, bVec, Fin.sum_univ_four, hir] using this
      have ha1 : a 1 = 0 := by
        match ir with
        | 0 => have := congr_fun ha 1; simpa [z, aVec, bVec, Fin.sum_univ_four, hir] using this
        | 1 => have := congr_fun ha 3; simpa [z, aVec, bVec, Fin.sum_univ_four, hir] using this
      have ha2 : a 2 = 0 := by
        match is with
        | 0 => have := congr_fun ha 4; simpa [z, aVec, bVec, Fin.sum_univ_four, his] using this
        | 1 => have := congr_fun ha 5; simpa [z, aVec, bVec, Fin.sum_univ_four, his] using this
      have ha3 : a 3 = 0 := by
        match is with
        | 0 => have := congr_fun ha 6; simpa [z, aVec, bVec, Fin.sum_univ_four, his] using this
        | 1 => have := congr_fun ha 7; simpa [z, aVec, bVec, Fin.sum_univ_four, his] using this
      intro j; fin_cases j <;> assumption
    have hmv_w : ∀ a b x : Vec 8, (wedgeMat a b).mulVec x = (dotProduct b x) • a + (dotProduct a x) • b := by
      intro a b x; ext i; simp only [Matrix.mulVec, dotProduct, wedgeMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    let M := wedgeMat (aVec r 0) (bVec s 0) + wedgeMat (aVec r 1) (bVec s 1)
    have hrange : LinearMap.range M.mulVecLin = Submodule.span (ZMod 2) {aVec r 0, aVec r 1, bVec s 0, bVec s 1} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        change M.mulVec x ∈ _
        simp only [M, Matrix.add_mulVec, hmv_w]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_) <;>
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [Submodule.span_le]
        rintro w (rfl | rfl | rfl | rfl)
        · match is with
          | 0 => exact ⟨Pi.single 4 1, by
              change M.mulVec (Pi.single 4 1) = aVec r 0
              dsimp only [M]; rw [Matrix.add_mulVec, hmv_w, hmv_w]
              simp [aVec, bVec, dotProduct_single, his]⟩
          | 1 => exact ⟨Pi.single 5 1, by
              change M.mulVec (Pi.single 5 1) = aVec r 0
              dsimp only [M]; rw [Matrix.add_mulVec, hmv_w, hmv_w]
              simp [aVec, bVec, dotProduct_single, his]⟩
        · match is with
          | 0 => exact ⟨Pi.single 6 1, by
              change M.mulVec (Pi.single 6 1) = aVec r 1
              dsimp only [M]; rw [Matrix.add_mulVec, hmv_w, hmv_w]
              simp [aVec, bVec, dotProduct_single, his]⟩
          | 1 => exact ⟨Pi.single 7 1, by
              change M.mulVec (Pi.single 7 1) = aVec r 1
              dsimp only [M]; rw [Matrix.add_mulVec, hmv_w, hmv_w]
              simp [aVec, bVec, dotProduct_single, his]⟩
        · match ir with
          | 0 => exact ⟨Pi.single 0 1, by
              change M.mulVec (Pi.single 0 1) = bVec s 0
              dsimp only [M]; rw [Matrix.add_mulVec, hmv_w, hmv_w]
              simp [aVec, bVec, dotProduct_single, hir]⟩
          | 1 => exact ⟨Pi.single 2 1, by
              change M.mulVec (Pi.single 2 1) = bVec s 0
              dsimp only [M]; rw [Matrix.add_mulVec, hmv_w, hmv_w]
              simp [aVec, bVec, dotProduct_single, hir]⟩
        · match ir with
          | 0 => exact ⟨Pi.single 1 1, by
              change M.mulVec (Pi.single 1 1) = bVec s 1
              dsimp only [M]; rw [Matrix.add_mulVec, hmv_w, hmv_w]
              simp [aVec, bVec, dotProduct_single, hir]⟩
          | 1 => exact ⟨Pi.single 3 1, by
              change M.mulVec (Pi.single 3 1) = bVec s 1
              dsimp only [M]; rw [Matrix.add_mulVec, hmv_w, hmv_w]
              simp [aVec, bVec, dotProduct_single, hir]⟩
    refine ⟨hrange, ?_⟩
    unfold Matrix.rank; rw [hrange]
    have hset : ({aVec r 0, aVec r 1, bVec s 0, bVec s 1} : Set (Vec 8)) = Set.range z := by
      ext w; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [z]
    rw [hset, finrank_span_eq_card hz_li, Fintype.card_fin]
  -- Helper 3: Every nonzero singular c : Fin 4 → ZMod 2 is an outer product outer2 r s with r ≠ 0, s ≠ 0!
  have hsing_outer : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → det2 c = 0 →
      ∃ r s : Fin 2 → ZMod 2, r ≠ 0 ∧ s ≠ 0 ∧ c = outer2 r s := by
    decide
  -- Therefore EVERY nonzero c : Fin 4 → ZMod 2 has rank ≥ 4!
  have hge4 : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → 4 ≤ (∑ j : Fin 4, c j • polarMat (f2mm2 j)).rank := by
    intro c hc
    rcases zmod2_eq_zero_or_one (det2 c) with h0 | h1
    · rcases hsing_outer c hc h0 with ⟨r, s, hr, hs, rfl⟩
      rw [houter_eq r s, (houter_range r s hr hs).2]
    · rw [hinv_rk8 c h1]; omega
  -- Suppose for contradiction C.mcSize ≤ 6!
  by_contra hlt
  -- C.mcSize ≠ 0 (since f2mm2 0 is non-affine: quadRank = 4 > 0!)
  have hpos_sz : 0 < C.mcSize := by
    by_contra h0
    have hsz0 : C.mcSize = 0 := by omega
    have hqmc0 : HasDepth1QMC f2mm2 0 := by
      have hdeg2 : IsDeg2Program C.program := by
        intro i
        have hi : i.val < 8 := by omega
        have heq : i = Fin.castAdd C.mcSize ⟨i.val, hi⟩ := by ext; simp
        rw [heq]
        have hfun : (fun x : Vec 8 => C.program.allWires x (Fin.castAdd C.mcSize ⟨i.val, hi⟩)) =
            fun x => (0 : ZMod 2) + dotProduct (Pi.single ⟨i.val, hi⟩ 1) x := by
          ext x; rw [C.program.allWires_castAdd]; simp
        rw [hfun]; exact isQuad_of_isAffine ⟨0, Pi.single ⟨i.val, hi⟩ 1, fun _ => rfl⟩
      have := mc_deg2_eq_qmc f2mm2_isQuad C hC hdeg2
      rwa [hsz0] at this
    rw [hasDepth1QMC_iff_polarMat_span f2mm2_isQuad] at hqmc0
    rcases hqmc0 with ⟨u0, v0, hspan⟩
    have h0' := hspan 0
    have hpm_zero : polarMat (f2mm2 0) = 0 := by
      have : Submodule.span (ZMod 2) (Set.range fun t : Fin 0 => wedgeMat (u0 t) (v0 t)) = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨t, _⟩; exact Fin.elim0 t
      rw [this] at h0'; exact h0'
    have hrk : (∑ j : Fin 4, (![1, 0, 0, 0] : Fin 4 → ZMod 2) j • polarMat (f2mm2 j)).rank ≥ 4 :=
      hge4 ![1, 0, 0, 0] (by decide)
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, zero_smul, add_zero, hpm_zero, Matrix.rank_zero] at hrk
    omega
  -- Restrict C to a codim-1 hyperplane H = x₀ + ι(Vec 7) with size k ≤ 5!
  obtain ⟨k, hk_eq⟩ : ∃ k, C.mcSize = k + 1 := ⟨C.mcSize - 1, by omega⟩
  have hk_le5 : k ≤ 5 := by omega
  rcases circuit_restrict_hyperplane C hk_eq hC with ⟨x₀, ι, C', hinj, hC'sz, hC'comp⟩
  let F' : Fin 4 → BFun 7 := fun j y => f2mm2 j (x₀ + ι y)
  have hF'_q : ∀ j, IsQuad (F' j) := fun j => isQuad_comp_affine x₀ ι (f2mm2_isQuad j)
  -- Polar matrix of any linear combination ∑ c j • F' j is (linMat ι)ᵀ * (∑ c j • polarMat (f2mm2 j)) * linMat ι!
  have hF'_pm : ∀ c : Fin 4 → ZMod 2,
      polarMat (∑ j : Fin 4, c j • F' j) =
        (linMat ι)ᵀ * (∑ j : Fin 4, c j • polarMat (f2mm2 j)) * linMat ι := by
    intro c
    have hfun : (∑ j : Fin 4, c j • F' j) = fun y => (∑ j : Fin 4, c j • f2mm2 j) (x₀ + ι y) := by
      ext y; simp [F', Finset.sum_apply]
    have hq_sum : IsQuad (∑ j : Fin 4, c j • f2mm2 j) := by
      have : (∑ j : Fin 4, c j • f2mm2 j) ∈ quadSubmodule 8 :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (f2mm2_isQuad j)
      exact this
    rw [hfun, polarMat_comp_affine x₀ ι hq_sum]
    congr 2
    change polarMatLin 8 (∑ j : Fin 4, c j • f2mm2 j) = _
    rw [map_sum]; simp_rw [map_smul]; rfl
  -- Step 1: Every nonzero c has quadRank(F'_c) ≥ 2 (so polarMat ∘ F' is lin indep, outDim F' = 4!),
  -- and every invertible c (det2 c = 1) has quadRank(F'_c) ≥ 6!
  have hF'_ge2 : ∀ c : Fin 4 → ZMod 2, c ≠ 0 → 2 ≤ quadRank (∑ j : Fin 4, c j • F' j) := by
    intro c hc
    unfold quadRank; rw [hF'_pm c]
    have h1 := hge4 c hc
    have h2 := rank_comp_affine_ge ι hinj (∑ j : Fin 4, c j • polarMat (f2mm2 j))
    omega
  have hF'_inv6 : ∀ c : Fin 4 → ZMod 2, det2 c = 1 → 6 ≤ quadRank (∑ j : Fin 4, c j • F' j) := by
    intro c hdet
    unfold quadRank; rw [hF'_pm c]
    have h1 := hinv_rk8 c hdet
    have h2 := rank_comp_affine_ge ι hinj (∑ j : Fin 4, c j • polarMat (f2mm2 j))
    omega
  have hF'_li : LinearIndependent (ZMod 2) (fun j : Fin 4 => polarMat (F' j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hc_ne : c ≠ 0 := by intro h0; apply hne; intro j; rw [h0]; rfl
    have h2 := hF'_ge2 c hc_ne
    have h0 : quadRank (∑ j : Fin 4, c j • F' j) = 0 := by
      unfold quadRank
      have : polarMat (∑ j : Fin 4, c j • F' j) = 0 := by
        change polarMatLin 7 (∑ j : Fin 4, c j • F' j) = 0
        rw [map_sum]; simp_rw [map_smul]; exact hc
      rw [this, Matrix.rank_zero]
    omega
  have hd' : outDim F' = 4 := by
    unfold outDim; rw [finrank_span_eq_card hF'_li, Fintype.card_fin]
  -- Step 2: Apply Universal Slack-1 Rigidity (d = 4 ≤ 4, size k ≤ 5) → HasDepth1QMC F' 5!
  have hqmc5 : HasDepth1QMC F' 5 := by
    have := slack1_rigidity_d_le_4 hF'_q (by omega) C' hC'comp (by omega)
    rwa [hd'] at this
  -- Step 3: Apply Parity-Check Code Lemma in 𝔽₂⁵!
  rcases exists_parity_check_of_hasDepth1QMC hF'_q hF'_li hqmc5 with
    ⟨u, v, L, p, hp_ne, hL_inj, hL_sum, hL_range, hL_rk⟩
  -- Every invertible c (det2 c = 1) maps to a codeword of weight ≥ 3!
  have hinv_wt3 : ∀ c : Fin 4 → ZMod 2, det2 c = 1 →
      3 ≤ (Finset.univ.filter fun t : Fin 5 => L c t = 1).card := by
    intro c hdet
    have h6 := hF'_inv6 c hdet
    have hle : quadRank (∑ j : Fin 4, c j • F' j) ≤
        2 * (Finset.univ.filter fun t : Fin 5 => L c t = 1).card := hL_rk c
    omega
  -- Check weight of parity vector p ∈ (Fin 5 → ZMod 2) \ {0}!
  let wtP : ℕ := (Finset.univ.filter fun t : Fin 5 => p t = 1).card
  have hwtP_pos : 1 ≤ wtP := by
    have hex : ∃ t : Fin 5, p t = 1 := by
      by_contra h; push Not at h; apply hp_ne; ext t
      rcases zmod2_eq_zero_or_one (p t) with h0 | h1; exact h0; exact (h t h1).elim
    rcases hex with ⟨t, ht⟩
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hwtP_le5 : wtP ≤ 5 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  -- Case 1 & 5: wtP = 1 or wtP = 5 → at most 5 codewords of weight ≥ 3 < 6 invertible matrices!
  by_cases h15 : wtP = 1 ∨ wtP = 5
  · let S_in : Finset (Fin 4 → ZMod 2) := Finset.univ.filter fun c => det2 c = 1
    let S_out : Finset (Fin 5 → ZMod 2) := Finset.univ.filter fun x =>
      dotProduct p x = 0 ∧ 3 ≤ (Finset.univ.filter fun t : Fin 5 => x t = 1).card
    have hsub : S_in.image L ⊆ S_out := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL_range (L c)).mp ⟨c, rfl⟩,
        hinv_wt3 c (Finset.mem_filter.mp hc).2⟩
    have hcard_in : S_in.card = 6 := by decide
    have hcard_out : S_out.card ≤ 5 := by
      have hdec : ∀ q : Fin 5 → ZMod 2,
          ((Finset.univ.filter fun t : Fin 5 => q t = 1).card = 1 ∨
           (Finset.univ.filter fun t : Fin 5 => q t = 1).card = 5) →
          (Finset.univ.filter fun x : Fin 5 → ZMod 2 =>
            dotProduct q x = 0 ∧ 3 ≤ (Finset.univ.filter fun t : Fin 5 => x t = 1).card).card ≤ 5 := by
        decide
      exact hdec p h15
    have himg : (S_in.image L).card = S_in.card := Finset.card_image_of_injective S_in hL_inj
    have hcard_le := Finset.card_le_card hsub
    omega
  -- Case 2 & 4: wtP = 2 or wtP = 4 → some hyperplane {x i₀ = 0} in C has ≤ 1 codeword of weight ≥ 3,
  -- whereas every hyperplane of M₂(𝔽₂) has ≥ 2 invertible matrices!
  by_cases h24 : wtP = 2 ∨ wtP = 4
  · have hex_i0 : ∃ i₀ : Fin 5,
        (∃ x : Fin 5 → ZMod 2, dotProduct p x = 0 ∧ x i₀ = 1) ∧
        (Finset.univ.filter fun x : Fin 5 → ZMod 2 =>
          dotProduct p x = 0 ∧ x i₀ = 0 ∧ 3 ≤ (Finset.univ.filter fun t : Fin 5 => x t = 1).card).card ≤ 1 := by
      have hdec : ∀ q : Fin 5 → ZMod 2,
          ((Finset.univ.filter fun t : Fin 5 => q t = 1).card = 2 ∨
           (Finset.univ.filter fun t : Fin 5 => q t = 1).card = 4) →
          ∃ i₀ : Fin 5,
            (∃ x : Fin 5 → ZMod 2, dotProduct q x = 0 ∧ x i₀ = 1) ∧
            (Finset.univ.filter fun x : Fin 5 → ZMod 2 =>
              dotProduct q x = 0 ∧ x i₀ = 0 ∧ 3 ≤ (Finset.univ.filter fun t : Fin 5 => x t = 1).card).card ≤ 1 := by
        decide
      exact hdec p h24
    rcases hex_i0 with ⟨i₀, ⟨x₁, hx₁p, hx₁i⟩, hcard1⟩
    -- Express the linear functional c ↦ L c i₀ as dotProduct q c (nonzero since L c₁ i₀ = 1)!
    let q : Fin 4 → ZMod 2 := fun j => L (Pi.single j 1) i₀
    have hLq : ∀ c : Fin 4 → ZMod 2, L c i₀ = dotProduct q c := by
      intro c
      have hc : c = ∑ j : Fin 4, c j • Pi.single j (1 : ZMod 2) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hc]
      rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, dotProduct, q]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hq_ne : q ≠ 0 := by
      rcases (hL_range x₁).mpr hx₁p with ⟨c₁, hc₁⟩
      intro h0
      have := hLq c₁; rw [hc₁, hx₁i, h0, zero_dotProduct] at this
      exact absurd this (by decide)
    let S_in : Finset (Fin 4 → ZMod 2) := Finset.univ.filter fun c => dotProduct q c = 0 ∧ det2 c = 1
    let S_out : Finset (Fin 5 → ZMod 2) := Finset.univ.filter fun x =>
      dotProduct p x = 0 ∧ x i₀ = 0 ∧ 3 ≤ (Finset.univ.filter fun t : Fin 5 => x t = 1).card
    have hsub : S_in.image L ⊆ S_out := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
      rcases (Finset.mem_filter.mp hc).2 with ⟨hqc, hdet⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL_range (L c)).mp ⟨c, rfl⟩,
        by rw [hLq c]; exact hqc, hinv_wt3 c hdet⟩
    have hcard_in : 2 ≤ S_in.card := by
      have hdec : ∀ r : Fin 4 → ZMod 2, r ≠ 0 →
          2 ≤ (Finset.univ.filter fun c : Fin 4 → ZMod 2 => dotProduct r c = 0 ∧ det2 c = 1).card := by
        decide
      exact hdec q hq_ne
    have hcard_out : S_out.card ≤ 1 := hcard1
    have himg : (S_in.image L).card = S_in.card := Finset.card_image_of_injective S_in hL_inj
    have hcard_le := Finset.card_le_card hsub
    omega
  -- Case 3 (THE SOLE SURVIVOR): wtP = 3!!
  have hwt3 : wtP = 3 := by omega
  have hex_idx : ∃ t₀ t₁ t₂ s₀ s₁ : Fin 5,
      t₀ ≠ t₁ ∧ t₁ ≠ t₂ ∧ t₀ ≠ t₂ ∧ s₀ ≠ s₁ ∧
      p t₀ = 1 ∧ p t₁ = 1 ∧ p t₂ = 1 ∧ p s₀ = 0 ∧ p s₁ = 0 := by
    let S1 : Finset (Fin 5) := Finset.univ.filter fun t => p t = 1
    let S0 : Finset (Fin 5) := Finset.univ.filter fun t => ¬ p t = 1
    have hS1_card : S1.card = 3 := hwt3
    have hS0_card : S0.card = 2 := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) (p := fun t => p t = 1)
      have h5 : (Finset.univ : Finset (Fin 5)).card = 5 := Fintype.card_fin 5
      change S1.card + S0.card = (Finset.univ : Finset (Fin 5)).card at htot
      omega
    rcases Finset.card_eq_three.mp hS1_card with ⟨t₀, t₁, t₂, ht01, ht02, ht12, hS1_eq⟩
    rcases Finset.card_eq_two.mp hS0_card with ⟨s₀, s₁, hs01, hS0_eq⟩
    have hp1 : ∀ t ∈ S1, p t = 1 := fun t ht => (Finset.mem_filter.mp ht).2
    have hp0 : ∀ s ∈ S0, p s = 0 := fun s hs => by
      have hne : p s ≠ 1 := (Finset.mem_filter.mp hs).2
      rcases zmod2_eq_zero_or_one (p s) with h0 | h1; exact h0; exact (hne h1).elim
    exact ⟨t₀, t₁, t₂, s₀, s₁, ht01, ht12, ht02, hs01,
      hp1 t₀ (by rw [hS1_eq]; simp), hp1 t₁ (by rw [hS1_eq]; simp), hp1 t₂ (by rw [hS1_eq]; simp),
      hp0 s₀ (by rw [hS0_eq]; simp), hp0 s₁ (by rw [hS0_eq]; simp)⟩
  rcases hex_idx with ⟨t₀, t₁, t₂, s₀, s₁, ht01, ht12, ht02, hs01, hpt0, hpt1, hpt2, hps0, hps1⟩
  -- Pull back e_{s₀}, e_{s₁}, e_{t₀}+e_{t₁}, e_{t₁}+e_{t₂} from range L!
  have he_s0 : dotProduct p (Pi.single s₀ 1) = 0 := by simp [dotProduct, Pi.single_apply, hps0]
  have he_s1 : dotProduct p (Pi.single s₁ 1) = 0 := by simp [dotProduct, Pi.single_apply, hps1]
  have he_t01 : dotProduct p (Pi.single t₀ 1 + Pi.single t₁ 1) = 0 := by
    rw [dotProduct_add]; simp [dotProduct, Pi.single_apply, hpt0, hpt1, zmod2_add_self]
  have he_t12 : dotProduct p (Pi.single t₁ 1 + Pi.single t₂ 1) = 0 := by
    rw [dotProduct_add]; simp [dotProduct, Pi.single_apply, hpt1, hpt2, zmod2_add_self]
  rcases (hL_range _).mpr he_s0 with ⟨ca, hca⟩
  rcases (hL_range _).mpr he_s1 with ⟨cb, hcb⟩
  rcases (hL_range _).mpr he_t01 with ⟨da, hda⟩
  rcases (hL_range _).mpr he_t12 with ⟨db, hdb⟩
  -- Verify weights ≤ 2 for ca, cb, ca+cb, da, db, da+db, and linear independence of {ca, cb, da, db}!
  have hwt_single : ∀ i : Fin 5, (Finset.univ.filter fun t : Fin 5 => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) t = 1).card = 1 := by
    intro i
    have hset : (Finset.univ.filter fun t : Fin 5 => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) t = 1) = {i} := by
      ext t; by_cases h : t = i <;> simp [Pi.single_apply, h]
    rw [hset, Finset.card_singleton]
  have hwt_pair : ∀ i j : Fin 5, i ≠ j →
      (Finset.univ.filter fun t : Fin 5 => (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) : Fin 5 → ZMod 2) t = 1).card = 2 := by
    intro i j hij
    have hset : (Finset.univ.filter fun t : Fin 5 => (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) : Fin 5 → ZMod 2) t = 1) = {i, j} := by
      ext t; by_cases h1 : t = i <;> by_cases h2 : t = j <;>
        simp [Pi.single_apply, h1, h2, hij, hij.symm]
    rw [hset, Finset.card_pair hij]
  have hca_rk2 : quadRank (∑ j : Fin 4, ca j • F' j) ≤ 2 := by
    have hle : quadRank (∑ j : Fin 4, ca j • F' j) ≤
        2 * (Finset.univ.filter fun t : Fin 5 => L ca t = 1).card := hL_rk ca
    rw [hca, hwt_single s₀] at hle; omega
  have hcb_rk2 : quadRank (∑ j : Fin 4, cb j • F' j) ≤ 2 := by
    have hle : quadRank (∑ j : Fin 4, cb j • F' j) ≤
        2 * (Finset.univ.filter fun t : Fin 5 => L cb t = 1).card := hL_rk cb
    rw [hcb, hwt_single s₁] at hle; omega
  have hdet0_of_wt_le2 : ∀ c : Fin 4 → ZMod 2,
      (Finset.univ.filter fun t : Fin 5 => L c t = 1).card ≤ 2 → det2 c = 0 := by
    intro c hwt
    rcases zmod2_eq_zero_or_one (det2 c) with h0 | h1
    · exact h0
    · have := hinv_wt3 c h1; omega
  have hca_det : det2 ca = 0 := hdet0_of_wt_le2 ca (by rw [hca, hwt_single s₀]; omega)
  have hcb_det : det2 cb = 0 := hdet0_of_wt_le2 cb (by rw [hcb, hwt_single s₁]; omega)
  have hcab_det : det2 (ca + cb) = 0 := hdet0_of_wt_le2 (ca + cb) (by rw [map_add, hca, hcb, hwt_pair s₀ s₁ hs01])
  have hda_det : det2 da = 0 := hdet0_of_wt_le2 da (by rw [hda, hwt_pair t₀ t₁ ht01])
  have hdb_det : det2 db = 0 := hdet0_of_wt_le2 db (by rw [hdb, hwt_pair t₁ t₂ ht12])
  have hdab_det : det2 (da + db) = 0 := by
    refine hdet0_of_wt_le2 (da + db) ?_
    have hsum : L (da + db) = Pi.single t₀ 1 + Pi.single t₂ 1 := by
      rw [map_add, hda, hdb]
      ext i
      simp only [Pi.add_apply]
      rw [add_assoc, ← add_assoc ((Pi.single t₁ (1 : ZMod 2) : Fin 5 → ZMod 2) i),
        zmod2_add_self, zero_add]
    rw [hsum, hwt_pair t₀ t₂ ht02]
  -- Disjointness of {ca, cb} and {da, db} (their images under L are supported on disjoint sets {s₀, s₁} vs {t₀, t₁, t₂}!)
  have hdisj_UV : ∀ (a₁ a₂ b₁ b₂ : ZMod 2),
      a₁ • ca + a₂ • cb = b₁ • da + b₂ • db → a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 0 := by
    intro a₁ a₂ b₁ b₂ heq
    have hL_eq := congr_arg L heq
    simp only [map_add, map_smul, hca, hcb, hda, hdb] at hL_eq
    have hst : ∀ s t : Fin 5, p s = 0 → p t = 1 → s ≠ t := fun s t hs ht h => by rw [h, ht] at hs; exact absurd hs (by decide)
    have hs0_t0 := hst s₀ t₀ hps0 hpt0; have hs0_t1 := hst s₀ t₁ hps0 hpt1; have hs0_t2 := hst s₀ t₂ hps0 hpt2
    have hs1_t0 := hst s₁ t₀ hps1 hpt0; have hs1_t1 := hst s₁ t₁ hps1 hpt1; have hs1_t2 := hst s₁ t₂ hps1 hpt2
    have ha1 : a₁ = 0 := by
      have := congr_fun hL_eq s₀
      simpa [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hs01, hs0_t0, hs0_t1, hs0_t2] using this
    have ha2 : a₂ = 0 := by
      have := congr_fun hL_eq s₁
      simpa [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hs01.symm, hs1_t0, hs1_t1, hs1_t2] using this
    have hb1 : b₁ = 0 := by
      have := congr_fun hL_eq t₀
      simpa [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hs0_t0.symm, hs1_t0.symm, ht01.symm, ht02.symm] using this.symm
    have hb2 : b₂ = 0 := by
      have := congr_fun hL_eq t₂
      simpa [Pi.add_apply, Pi.smul_apply, Pi.single_apply, hs0_t2.symm, hs1_t2.symm, ht02, ht12] using this.symm
    exact ⟨ha1, ha2, hb1, hb2⟩
  -- Factor all four nonzero singular matrices ca, cb, da, db as outer products!
  have hca_ne : ca ≠ 0 := fun h0 => by have := hdisj_UV 1 0 0 0 (by simp [h0]); exact absurd this.1 (by decide)
  have hcb_ne : cb ≠ 0 := fun h0 => by have := hdisj_UV 0 1 0 0 (by simp [h0]); exact absurd this.2.1 (by decide)
  have hda_ne : da ≠ 0 := fun h0 => by have := hdisj_UV 0 0 1 0 (by simp [h0]); exact absurd this.2.2.1 (by decide)
  have hdb_ne : db ≠ 0 := fun h0 => by have := hdisj_UV 0 0 0 1 (by simp [h0]); exact absurd this.2.2.2 (by decide)
  rcases hsing_outer ca hca_ne hca_det with ⟨ra, sa, hra, hsa, rfl⟩
  rcases hsing_outer cb hcb_ne hcb_det with ⟨rb, sb, hrb, hsb, rfl⟩
  rcases hsing_outer da hda_ne hda_det with ⟨pa, qa, hpa, hqa, rfl⟩
  rcases hsing_outer db hdb_ne hdb_det with ⟨pb, qb, hpb, hqb, rfl⟩
  -- Key 2x2 Cauchy-Binet identity: det2 (outer2 r1 s1 + outer2 r2 s2) = det(r1, r2) * det(s1, s2)!
  have hdet2_zero_eq : ∀ x y : Fin 2 → ZMod 2, x ≠ 0 → y ≠ 0 → x 0 * y 1 + x 1 * y 0 = 0 → x = y := by
    intro x y hx hy hdet
    have hx0 := zmod2_eq_zero_or_one (x 0); have hx1 := zmod2_eq_zero_or_one (x 1)
    have hy0 := zmod2_eq_zero_or_one (y 0); have hy1 := zmod2_eq_zero_or_one (y 1)
    rcases hx0 with h1 | h1 <;> rcases hx1 with h2 | h2 <;> rcases hy0 with h3 | h3 <;> rcases hy1 with h4 | h4
    all_goals try (exfalso; apply hx; ext i; match i with | 0 => exact h1 | 1 => exact h2)
    all_goals try (exfalso; apply hy; ext i; match i with | 0 => exact h3 | 1 => exact h4)
    all_goals try (rw [h1, h2, h3, h4] at hdet; exact absurd hdet (by decide))
    all_goals (ext i; match i with | 0 => rw [h1, h3] | 1 => rw [h2, h4])
  have hsum_sing : ∀ r₁ s₁ r₂ s₂ : Fin 2 → ZMod 2,
      r₁ ≠ 0 → s₁ ≠ 0 → r₂ ≠ 0 → s₂ ≠ 0 →
      det2 (outer2 r₁ s₁ + outer2 r₂ s₂) = 0 → r₁ = r₂ ∨ s₁ = s₂ := by
    intro r₁ s₁ r₂ s₂ hr₁ hs₁ hr₂ hs₂ hdet
    have hcb_id : det2 (outer2 r₁ s₁ + outer2 r₂ s₂) =
        (r₁ 0 * r₂ 1 + r₁ 1 * r₂ 0) * (s₁ 0 * s₂ 1 + s₁ 1 * s₂ 0) := by
      simp only [det2, outer2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc (r₁ 0 * s₁ 0 + r₂ 0 * s₂ 0) * (r₁ 1 * s₁ 1 + r₂ 1 * s₂ 1) +
            (r₁ 0 * s₁ 1 + r₂ 0 * s₂ 1) * (r₁ 1 * s₁ 0 + r₂ 1 * s₂ 0)
          = (r₁ 0 * r₂ 1 + r₁ 1 * r₂ 0) * (s₁ 0 * s₂ 1 + s₁ 1 * s₂ 0) +
            2 * (r₁ 0 * r₁ 1 * s₁ 0 * s₁ 1 + r₂ 0 * r₂ 1 * s₂ 0 * s₂ 1) := by ring
        _ = (r₁ 0 * r₂ 1 + r₁ 1 * r₂ 0) * (s₁ 0 * s₂ 1 + s₁ 1 * s₂ 0) := by rw [h2, zero_mul, add_zero]
    rw [hcb_id, mul_eq_zero] at hdet
    rcases hdet with hr | hs
    · left; exact hdet2_zero_eq r₁ r₂ hr₁ hr₂ hr
    · right; exact hdet2_zero_eq s₁ s₂ hs₁ hs₂ hs
  have hU_type := hsum_sing ra sa rb sb hra hsa hrb hsb hcab_det
  have hV_type := hsum_sing pa qa pb qb hpa hqa hpb hqb hdab_det
  -- Also helper: in 𝔽₂², two distinct nonzero vectors span all of 𝔽₂², so every third nonzero vector is their sum!
  have hf2_third : ∀ x y z : Fin 2 → ZMod 2, x ≠ 0 → y ≠ 0 → x ≠ y → z ≠ 0 →
      z = x ∨ z = y ∨ z = x + y := by decide
  -- Get hyperplane normal vector w : Vec 8!
  rcases exists_normal_vec ι hinj with ⟨w, hw_ne, hw_ker, hw_range⟩
  -- Both outer2 ra sa and outer2 rb sb drop rank from 4 to ≤ 2 on H, so w lies in BOTH of their ranges!
  have hw_in_ca : w ∈ Submodule.span (ZMod 2) {aVec ra 0, aVec ra 1, bVec sa 0, bVec sa 1} := by
    by_contra hnot
    have hpm := hF'_pm (outer2 ra sa)
    rw [houter_eq ra sa] at hpm
    have hsym : (wedgeMat (aVec ra 0) (bVec sa 0) + wedgeMat (aVec ra 1) (bVec sa 1))ᵀ =
        wedgeMat (aVec ra 0) (bVec sa 0) + wedgeMat (aVec ra 1) (bVec sa 1) := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.add_apply, wedgeMat]; ring
    have hnot' : w ∉ LinearMap.range (wedgeMat (aVec ra 0) (bVec sa 0) + wedgeMat (aVec ra 1) (bVec sa 1)).mulVecLin := by
      rw [(houter_range ra sa hra hsa).1]; exact hnot
    have heq := rank_comp_affine_eq_of_not_mem_range ι hw_ker hw_range hsym hnot'
    rw [(houter_range ra sa hra hsa).2] at heq
    unfold quadRank at hca_rk2; rw [hpm] at hca_rk2; omega
  have hw_in_cb : w ∈ Submodule.span (ZMod 2) {aVec rb 0, aVec rb 1, bVec sb 0, bVec sb 1} := by
    by_contra hnot
    have hpm := hF'_pm (outer2 rb sb)
    rw [houter_eq rb sb] at hpm
    have hsym : (wedgeMat (aVec rb 0) (bVec sb 0) + wedgeMat (aVec rb 1) (bVec sb 1))ᵀ =
        wedgeMat (aVec rb 0) (bVec sb 0) + wedgeMat (aVec rb 1) (bVec sb 1) := by
      ext i j; simp only [Matrix.transpose_apply, Matrix.add_apply, wedgeMat]; ring
    have hnot' : w ∉ LinearMap.range (wedgeMat (aVec rb 0) (bVec sb 0) + wedgeMat (aVec rb 1) (bVec sb 1)).mulVecLin := by
      rw [(houter_range rb sb hrb hsb).1]; exact hnot
    have heq := rank_comp_affine_eq_of_not_mem_range ι hw_ker hw_range hsym hnot'
    rw [(houter_range rb sb hrb hsb).2] at heq
    unfold quadRank at hcb_rk2; rw [hpm] at hcb_rk2; omega
  -- Helper: outer2 is bilinear!
  have houter_add_r : ∀ r₁ r₂ s : Fin 2 → ZMod 2, outer2 (r₁ + r₂) s = outer2 r₁ s + outer2 r₂ s := by
    intro r₁ r₂ s; ext i; fin_cases i <;> simp [outer2, add_mul]
  have houter_add_s : ∀ r s₁ s₂ : Fin 2 → ZMod 2, outer2 r (s₁ + s₂) = outer2 r s₁ + outer2 r s₂ := by
    intro r s₁ s₂; ext i; fin_cases i <;> simp [outer2, mul_add]
  -- Helper: (linMat ι)ᵀ preserves linear independence of any 6 vectors whose span avoids w!
  have hBT_li : ∀ z : Fin 6 → Vec 8, LinearIndependent (ZMod 2) z →
      w ∉ Submodule.span (ZMod 2) (Set.range z) →
      LinearIndependent (ZMod 2) (fun i : Fin 6 => (linMat ι)ᵀ.mulVec (z i)) := by
    intro z hz hw_out
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hker_mem : (∑ i : Fin 6, c i • z i) ∈ LinearMap.ker (linMat ι)ᵀ.mulVecLin := by
      change (linMat ι)ᵀ.mulVec (∑ i : Fin 6, c i • z i) = 0
      rw [Matrix.mulVec_sum]
      simpa [Matrix.mulVec_smul] using hc
    rw [hw_ker, Submodule.mem_span_singleton] at hker_mem
    rcases hker_mem with ⟨α, hα⟩
    rcases zmod2_eq_zero_or_one α with rfl | rfl
    · rw [zero_smul] at hα
      exact Fintype.linearIndependent_iff.mp hz c hα.symm
    · rw [one_smul] at hα
      exfalso; apply hw_out; rw [hα]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Helper: decompose any vector in span{aVec r 0, aVec r 1, bVec s 0, bVec s 1}!
  have hspan4_mem : ∀ (r s : Fin 2 → ZMod 2) (v : Vec 8),
      v ∈ Submodule.span (ZMod 2) {aVec r 0, aVec r 1, bVec s 0, bVec s 1} →
      ∃ c0 c1 c2 c3 : ZMod 2, v = c0 • aVec r 0 + c1 • aVec r 1 + c2 • bVec s 0 + c3 • bVec s 1 := by
    intro r s v hv
    have hset : ({aVec r 0, aVec r 1, bVec s 0, bVec s 1} : Set (Vec 8)) =
        Set.range ![aVec r 0, aVec r 1, bVec s 0, bVec s 1] := by
      ext x; constructor
      · rintro (rfl | rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    rw [hset, Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    refine ⟨c 0, c 1, c 2, c 3, ?_⟩
    rw [Fin.sum_univ_four]; simp [add_assoc]
  -- Extract the two wedge equations on Vec 7 from hda, hdb:
  have hda_w : (linMat ι)ᵀ * (wedgeMat (aVec pa 0) (bVec qa 0) + wedgeMat (aVec pa 1) (bVec qa 1)) * linMat ι =
      wedgeMat (u t₀) (v t₀) + wedgeMat (u t₁) (v t₁) := by
    have h1 := hF'_pm (outer2 pa qa)
    rw [houter_eq pa qa] at h1
    rw [← h1]
    have h2 : polarMat (∑ j : Fin 4, outer2 pa qa j • F' j) = ∑ j : Fin 4, outer2 pa qa j • polarMat (F' j) := by
      change polarMatLin 7 (∑ j : Fin 4, outer2 pa qa j • F' j) = _
      rw [map_sum]; simp_rw [map_smul]; rfl
    rw [h2, hL_sum (outer2 pa qa), hda]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdb_w : (linMat ι)ᵀ * (wedgeMat (aVec pb 0) (bVec qb 0) + wedgeMat (aVec pb 1) (bVec qb 1)) * linMat ι =
      wedgeMat (u t₁) (v t₁) + wedgeMat (u t₂) (v t₂) := by
    have h1 := hF'_pm (outer2 pb qb)
    rw [houter_eq pb qb] at h1
    rw [← h1]
    have h2 : polarMat (∑ j : Fin 4, outer2 pb qb j • F' j) = ∑ j : Fin 4, outer2 pb qb j • polarMat (F' j) := by
      change polarMatLin 7 (∑ j : Fin 4, outer2 pb qb j • F' j) = _
      rw [map_sum]; simp_rw [map_smul]; rfl
    rw [h2, hL_sum (outer2 pb qb), hdb]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Now split on U = row-span (ra = rb) vs U = col-span (sa = sb)!
  rcases hU_type with hU_row | hU_col
  · -- U is a row-span: rb = ra, sa ≠ sb!
    subst hU_row
    have hsab : sa ≠ sb := fun h => by
      subst h; have := hdisj_UV 1 1 0 0 (by simp [vec_add_self]); exact absurd this.1 (by decide)
    -- V CANNOT be a col-span (otherwise outer2 ra qa ∈ U ∩ V, contradicting hdisj_UV)!
    have hV_row : pa = pb := by
      rcases hV_type with h | h
      · exact h
      · exfalso; subst h
        have hpab : pa ≠ pb := fun h' => by
          subst h'; have := hdisj_UV 0 0 1 1 (by simp [vec_add_self]); exact absurd this.2.2.1 (by decide)
        -- outer2 ra qa lies in U (since qa ∈ {sa, sb, sa+sb}) AND in V (since ra ∈ {pa, pb, pa+pb})!
        have h1 : ∃ a₁ a₂ : ZMod 2, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ a₁ • outer2 ra sa + a₂ • outer2 ra sb = outer2 ra qa := by
          rcases hf2_third sa sb qa hsa hsb hsab hqa with rfl | rfl | rfl
          · exact ⟨1, 0, Or.inl (by decide), by simp⟩
          · exact ⟨0, 1, Or.inr (by decide), by simp⟩
          · exact ⟨1, 1, Or.inl (by decide), by simp [houter_add_s]⟩
        have h2 : ∃ b₁ b₂ : ZMod 2, (b₁ ≠ 0 ∨ b₂ ≠ 0) ∧ b₁ • outer2 pa qa + b₂ • outer2 pb qa = outer2 ra qa := by
          rcases hf2_third pa pb ra hpa hpb hpab hra with rfl | rfl | rfl
          · exact ⟨1, 0, Or.inl (by decide), by simp⟩
          · exact ⟨0, 1, Or.inr (by decide), by simp⟩
          · exact ⟨1, 1, Or.inl (by decide), by simp [houter_add_r]⟩
        rcases h1 with ⟨a₁, a₂, ha_ne, ha_eq⟩
        rcases h2 with ⟨b₁, b₂, _, hb_eq⟩
        have := hdisj_UV a₁ a₂ b₁ b₂ (ha_eq.trans hb_eq.symm)
        rcases ha_ne with h' | h'
        · exact h' this.1
        · exact h' this.2.1
    subst hV_row
    have hqab : qa ≠ qb := fun h => by
      subst h; have := hdisj_UV 0 0 1 1 (by simp [vec_add_self]); exact absurd this.2.2.1 (by decide)
    have hrap : ra ≠ pa := by
      intro h; subst h
      -- Then U = V (same row-span!), so outer2 ra qa ∈ U ∩ V!
      rcases hf2_third sa sb qa hsa hsb hsab hqa with rfl | rfl | rfl
      · have := hdisj_UV 1 0 1 0 (by simp); exact absurd this.1 (by decide)
      · have := hdisj_UV 0 1 1 0 (by simp); exact absurd this.2.1 (by decide)
      · have := hdisj_UV 1 1 1 0 (by simp [houter_add_s]); exact absurd this.1 (by decide)
    -- Show w ∈ span{aVec ra 0, aVec ra 1}!
    rcases hspan4_mem ra sa w hw_in_ca with ⟨α0, α1, β0, β1, hw1⟩
    rcases hspan4_mem ra sb w hw_in_cb with ⟨γ0, γ1, δ0, δ1, hw2⟩
    have hβ0 : β0 = 0 := by
      have h4 := congr_fun (hw1.symm.trans hw2) 4
      have h5 := congr_fun (hw1.symm.trans hw2) 5
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aVec, bVec, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val, mul_zero, add_zero, zero_add] at h4 h5
      have hdec : ∀ s₁ s₂ : Fin 2 → ZMod 2, s₁ ≠ 0 → s₂ ≠ 0 → s₁ ≠ s₂ →
          ∀ b d : ZMod 2, b * s₁ 0 = d * s₂ 0 → b * s₁ 1 = d * s₂ 1 → b = 0 := by decide
      exact hdec sa sb hsa hsb hsab β0 δ0 h4 h5
    have hβ1 : β1 = 0 := by
      have h6 := congr_fun (hw1.symm.trans hw2) 6
      have h7 := congr_fun (hw1.symm.trans hw2) 7
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aVec, bVec, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val, mul_zero, add_zero, zero_add] at h6 h7
      have hdec : ∀ s₁ s₂ : Fin 2 → ZMod 2, s₁ ≠ 0 → s₂ ≠ 0 → s₁ ≠ s₂ →
          ∀ b d : ZMod 2, b * s₁ 0 = d * s₂ 0 → b * s₁ 1 = d * s₂ 1 → b = 0 := by decide
      exact hdec sa sb hsa hsb hsab β1 δ1 h6 h7
    rw [hβ0, hβ1, zero_smul, zero_smul, add_zero, add_zero] at hw1
    -- Define the 6 vectors z = ![aVec pa 0, aVec pa 1, bVec qa 0, bVec qa 1, bVec qb 0, bVec qb 1]!
    let z : Fin 6 → Vec 8 := ![aVec pa 0, aVec pa 1, bVec qa 0, bVec qa 1, bVec qb 0, bVec qb 1]
    have hz_li : LinearIndependent (ZMod 2) z := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hpair : ∀ x y : Fin 2 → ZMod 2, x ≠ 0 → y ≠ 0 → x ≠ y →
          ∀ a b : ZMod 2, a * x 0 + b * y 0 = 0 → a * x 1 + b * y 1 = 0 → a = 0 ∧ b = 0 := by decide
      have hsingle : ∀ x : Fin 2 → ZMod 2, x ≠ 0 → ∀ a : ZMod 2, a * x 0 = 0 → a * x 1 = 0 → a = 0 := by decide
      have e0 := congr_fun hc 0; have e2 := congr_fun hc 2
      have e1 := congr_fun hc 1; have e3 := congr_fun hc 3
      have e4 := congr_fun hc 4; have e5 := congr_fun hc 5
      have e6 := congr_fun hc 6; have e7 := congr_fun hc 7
      simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        z, aVec, bVec, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add] at e0 e1 e2 e3 e4 e5 e6 e7
      have hc0 := hsingle pa hpa (c 0) e0 e2
      have hc1 := hsingle pa hpa (c 1) e1 e3
      rcases hpair qa qb hqa hqb hqab (c 2) (c 4) e4 e5 with ⟨hc2, hc4⟩
      rcases hpair qa qb hqa hqb hqab (c 3) (c 5) e6 e7 with ⟨hc3, hc5⟩
      intro i; fin_cases i <;> assumption
    have hw_not_z : w ∉ Submodule.span (ZMod 2) (Set.range z) := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      rintro ⟨c, hc⟩
      have hpair : ∀ x y : Fin 2 → ZMod 2, x ≠ 0 → y ≠ 0 → x ≠ y →
          ∀ a b : ZMod 2, a * x 0 = b * y 0 → a * x 1 = b * y 1 → a = 0 := by decide
      have e0 := congr_fun (hc.trans hw1) 0; have e2 := congr_fun (hc.trans hw1) 2
      have e1 := congr_fun (hc.trans hw1) 1; have e3 := congr_fun (hc.trans hw1) 3
      simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        z, aVec, bVec, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add] at e0 e1 e2 e3
      have hα0 := hpair ra pa hra hpa hrap α0 (c 0) e0.symm e2.symm
      have hα1 := hpair ra pa hra hpa hrap α1 (c 1) e1.symm e3.symm
      rw [hα0, hα1, zero_smul, zero_smul, add_zero] at hw1
      exact hw_ne hw1
    -- Restrict the 6 vectors z to Vec 7 via (linMat ι)ᵀ and apply no_three_wedges_span_two_pairings!
    have hy_li := hBT_li z hz_li hw_not_z
    have hM1 : wedgeMat ((linMat ι)ᵀ.mulVec (z 0)) ((linMat ι)ᵀ.mulVec (z 2)) +
        wedgeMat ((linMat ι)ᵀ.mulVec (z 1)) ((linMat ι)ᵀ.mulVec (z 3)) =
        wedgeMat (u t₀) (v t₀) + wedgeMat (u t₁) (v t₁) := by
      rw [← hda_w, Matrix.mul_add, Matrix.add_mul, wedgeMat_comp_affine, wedgeMat_comp_affine]; rfl
    have hM2 : wedgeMat ((linMat ι)ᵀ.mulVec (z 0)) ((linMat ι)ᵀ.mulVec (z 4)) +
        wedgeMat ((linMat ι)ᵀ.mulVec (z 1)) ((linMat ι)ᵀ.mulVec (z 5)) =
        wedgeMat (u t₁) (v t₁) + wedgeMat (u t₂) (v t₂) := by
      rw [← hdb_w, Matrix.mul_add, Matrix.add_mul, wedgeMat_comp_affine, wedgeMat_comp_affine]; rfl
    exact no_three_wedges_span_two_pairings hy_li (u t₀) (v t₀) (u t₁) (v t₁) (u t₂) (v t₂) hM1 hM2
  · -- U is a col-span: sb = sa, ra ≠ rb! Symmetric proof!
    subst hU_col
    have hrab : ra ≠ rb := fun h => by
      subst h; have := hdisj_UV 1 1 0 0 (by simp [vec_add_self]); exact absurd this.1 (by decide)
    have hV_col : qa = qb := by
      rcases hV_type with h | h
      · exfalso; subst h
        have hqab : qa ≠ qb := fun h' => by
          subst h'; have := hdisj_UV 0 0 1 1 (by simp [vec_add_self]); exact absurd this.2.2.1 (by decide)
        have h1 : ∃ a₁ a₂ : ZMod 2, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ a₁ • outer2 ra sa + a₂ • outer2 rb sa = outer2 pa sa := by
          rcases hf2_third ra rb pa hra hrb hrab hpa with rfl | rfl | rfl
          · exact ⟨1, 0, Or.inl (by decide), by simp⟩
          · exact ⟨0, 1, Or.inr (by decide), by simp⟩
          · exact ⟨1, 1, Or.inl (by decide), by simp [houter_add_r]⟩
        have h2 : ∃ b₁ b₂ : ZMod 2, (b₁ ≠ 0 ∨ b₂ ≠ 0) ∧ b₁ • outer2 pa qa + b₂ • outer2 pa qb = outer2 pa sa := by
          rcases hf2_third qa qb sa hqa hqb hqab hsa with rfl | rfl | rfl
          · exact ⟨1, 0, Or.inl (by decide), by simp⟩
          · exact ⟨0, 1, Or.inr (by decide), by simp⟩
          · exact ⟨1, 1, Or.inl (by decide), by simp [houter_add_s]⟩
        rcases h1 with ⟨a₁, a₂, ha_ne, ha_eq⟩
        rcases h2 with ⟨b₁, b₂, _, hb_eq⟩
        have := hdisj_UV a₁ a₂ b₁ b₂ (ha_eq.trans hb_eq.symm)
        rcases ha_ne with h' | h'
        · exact h' this.1
        · exact h' this.2.1
      · exact h
    subst hV_col
    have hpab : pa ≠ pb := fun h => by
      subst h; have := hdisj_UV 0 0 1 1 (by simp [vec_add_self]); exact absurd this.2.2.1 (by decide)
    have hsaq : sa ≠ qa := by
      intro h; subst h
      rcases hf2_third ra rb pa hra hrb hrab hpa with rfl | rfl | rfl
      · have := hdisj_UV 1 0 1 0 (by simp); exact absurd this.1 (by decide)
      · have := hdisj_UV 0 1 1 0 (by simp); exact absurd this.2.1 (by decide)
      · have := hdisj_UV 1 1 1 0 (by simp [houter_add_r]); exact absurd this.1 (by decide)
    -- Show w ∈ span{bVec sa 0, bVec sa 1}!
    rcases hspan4_mem ra sa w hw_in_ca with ⟨α0, α1, β0, β1, hw1⟩
    rcases hspan4_mem rb sa w hw_in_cb with ⟨γ0, γ1, δ0, δ1, hw2⟩
    have hα0 : α0 = 0 := by
      have h0 := congr_fun (hw1.symm.trans hw2) 0
      have h2 := congr_fun (hw1.symm.trans hw2) 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aVec, bVec, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val, mul_zero, add_zero] at h0 h2
      have hdec : ∀ r₁ r₂ : Fin 2 → ZMod 2, r₁ ≠ 0 → r₂ ≠ 0 → r₁ ≠ r₂ →
          ∀ a c : ZMod 2, a * r₁ 0 = c * r₂ 0 → a * r₁ 1 = c * r₂ 1 → a = 0 := by decide
      exact hdec ra rb hra hrb hrab α0 γ0 h0 h2
    have hα1 : α1 = 0 := by
      have h1 := congr_fun (hw1.symm.trans hw2) 1
      have h3 := congr_fun (hw1.symm.trans hw2) 3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aVec, bVec, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
        add_zero, zero_add] at h1 h3
      have hdec : ∀ r₁ r₂ : Fin 2 → ZMod 2, r₁ ≠ 0 → r₂ ≠ 0 → r₁ ≠ r₂ →
          ∀ a c : ZMod 2, a * r₁ 0 = c * r₂ 0 → a * r₁ 1 = c * r₂ 1 → a = 0 := by decide
      exact hdec ra rb hra hrb hrab α1 γ1 h1 h3
    rw [hα0, hα1, zero_smul, zero_smul, zero_add, zero_add] at hw1
    -- Define the 6 vectors z = ![bVec qa 0, bVec qa 1, aVec pa 0, aVec pa 1, aVec pb 0, aVec pb 1]!
    let z : Fin 6 → Vec 8 := ![bVec qa 0, bVec qa 1, aVec pa 0, aVec pa 1, aVec pb 0, aVec pb 1]
    have hz_li : LinearIndependent (ZMod 2) z := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hpair : ∀ x y : Fin 2 → ZMod 2, x ≠ 0 → y ≠ 0 → x ≠ y →
          ∀ a b : ZMod 2, a * x 0 + b * y 0 = 0 → a * x 1 + b * y 1 = 0 → a = 0 ∧ b = 0 := by decide
      have hsingle : ∀ x : Fin 2 → ZMod 2, x ≠ 0 → ∀ a : ZMod 2, a * x 0 = 0 → a * x 1 = 0 → a = 0 := by decide
      have e0 := congr_fun hc 0; have e2 := congr_fun hc 2
      have e1 := congr_fun hc 1; have e3 := congr_fun hc 3
      have e4 := congr_fun hc 4; have e5 := congr_fun hc 5
      have e6 := congr_fun hc 6; have e7 := congr_fun hc 7
      simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        z, aVec, bVec, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add] at e0 e1 e2 e3 e4 e5 e6 e7
      have hc0 := hsingle qa hqa (c 0) e4 e5
      have hc1 := hsingle qa hqa (c 1) e6 e7
      rcases hpair pa pb hpa hpb hpab (c 2) (c 4) e0 e2 with ⟨hc2, hc4⟩
      rcases hpair pa pb hpa hpb hpab (c 3) (c 5) e1 e3 with ⟨hc3, hc5⟩
      intro i; fin_cases i <;> assumption
    have hw_not_z : w ∉ Submodule.span (ZMod 2) (Set.range z) := by
      rw [Submodule.mem_span_range_iff_exists_fun]
      rintro ⟨c, hc⟩
      have hpair : ∀ x y : Fin 2 → ZMod 2, x ≠ 0 → y ≠ 0 → x ≠ y →
          ∀ a b : ZMod 2, a * x 0 = b * y 0 → a * x 1 = b * y 1 → a = 0 := by decide
      have e4 := congr_fun (hc.trans hw1) 4; have e5 := congr_fun (hc.trans hw1) 5
      have e6 := congr_fun (hc.trans hw1) 6; have e7 := congr_fun (hc.trans hw1) 7
      simp only [Fin.sum_univ_six, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        z, aVec, bVec, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add] at e4 e5 e6 e7
      have hβ0 := hpair sa qa hsa hqa hsaq β0 (c 0) e4.symm e5.symm
      have hβ1 := hpair sa qa hsa hqa hsaq β1 (c 1) e6.symm e7.symm
      rw [hβ0, hβ1, zero_smul, zero_smul, add_zero] at hw1
      exact hw_ne hw1
    have hy_li := hBT_li z hz_li hw_not_z
    have hwedge_symm : ∀ a b : Vec 7, wedgeMat a b = wedgeMat b a := fun a b => by
      ext i j; simp [wedgeMat, add_comm]
    have hM1 : wedgeMat ((linMat ι)ᵀ.mulVec (z 0)) ((linMat ι)ᵀ.mulVec (z 2)) +
        wedgeMat ((linMat ι)ᵀ.mulVec (z 1)) ((linMat ι)ᵀ.mulVec (z 3)) =
        wedgeMat (u t₀) (v t₀) + wedgeMat (u t₁) (v t₁) := by
      rw [← hda_w, Matrix.mul_add, Matrix.add_mul, wedgeMat_comp_affine, wedgeMat_comp_affine]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hwedge_symm ((linMat ι)ᵀ.mulVec (bVec qa 0)), hwedge_symm ((linMat ι)ᵀ.mulVec (bVec qa 1))]
    have hM2 : wedgeMat ((linMat ι)ᵀ.mulVec (z 0)) ((linMat ι)ᵀ.mulVec (z 4)) +
        wedgeMat ((linMat ι)ᵀ.mulVec (z 1)) ((linMat ι)ᵀ.mulVec (z 5)) =
        wedgeMat (u t₁) (v t₁) + wedgeMat (u t₂) (v t₂) := by
      rw [← hdb_w, Matrix.mul_add, Matrix.add_mul, wedgeMat_comp_affine, wedgeMat_comp_affine]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hwedge_symm ((linMat ι)ᵀ.mulVec (bVec qa 0)), hwedge_symm ((linMat ι)ᵀ.mulVec (bVec qa 1))]
    exact no_three_wedges_span_two_pairings hy_li (u t₀) (v t₀) (u t₁) (v t₁) (u t₂) (v t₂) hM1 hM2

/-! ### Theorem 9: Explicit 8-Gate Depth-1 Upper Bounds for `TruncMul₄` and `CycMul₄` (`𝔽₂[x]/(x⁴ + 1)`) -/

/-- Multiplication in `𝔽₂[t]/(t⁴)`. -/
def truncMul4 : Fin 4 → BFun 8
  | 0 => fun x => x 0 * x 4
  | 1 => fun x => x 0 * x 5 + x 1 * x 4
  | 2 => fun x => x 0 * x 6 + x 1 * x 5 + x 2 * x 4
  | 3 => fun x => x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4

/-- Cyclic convolution in `𝔽₂[x]/(x⁴ + 1)` (`≅ 𝔽₂[t]/(t⁴)` via `t = x + 1`). -/
def cycMul4 : Fin 4 → BFun 8
  | 0 => fun x => x 0 * x 4 + x 1 * x 7 + x 2 * x 6 + x 3 * x 5
  | 1 => fun x => x 0 * x 5 + x 1 * x 4 + x 2 * x 7 + x 3 * x 6
  | 2 => fun x => x 0 * x 6 + x 1 * x 5 + x 2 * x 4 + x 3 * x 7
  | 3 => fun x => x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4

/-- **Theorem 9A (`HasDepth1QMC truncMul4 8`, hence `MC(TruncMul₄) ≤ qMC(TruncMul₄) ≤ 8`):**
Proves `HasDepth1QMC truncMul4 8` via an explicit 8-gate witness whose operands `u, v` are separated
bilinear forms (matching the bilinear rank `R(TruncMul₄) = 8`, cf. Wang 2026 `arXiv:2603.07280`,
and strictly below `MC(GF(16)) = 9` and `MC(Mul₄) = 9`). -/
theorem mc_truncMul4_le_8 : HasDepth1QMC truncMul4 8 := by
  let u : Fin 8 → Vec 8 := ![
    ![1, 0, 0, 0, 0, 0, 0, 0], -- a0
    ![0, 0, 1, 0, 0, 0, 0, 0], -- a2
    ![0, 0, 0, 1, 0, 0, 0, 0], -- a3
    ![1, 0, 0, 0, 0, 0, 0, 0], -- a0
    ![1, 1, 0, 0, 0, 0, 0, 0], -- a0 + a1
    ![0, 1, 0, 0, 0, 0, 0, 0], -- a1
    ![0, 1, 1, 0, 0, 0, 0, 0], -- a1 + a2
    ![1, 1, 1, 0, 0, 0, 0, 0]] -- a0 + a1 + a2
  let v : Fin 8 → Vec 8 := ![
    ![0, 0, 0, 0, 1, 0, 0, 0], -- b0
    ![0, 0, 0, 0, 1, 0, 0, 0], -- b0
    ![0, 0, 0, 0, 1, 0, 0, 0], -- b0
    ![0, 0, 0, 0, 0, 0, 0, 1], -- b3
    ![0, 0, 0, 0, 0, 0, 1, 0], -- b2
    ![0, 0, 0, 0, 0, 1, 1, 0], -- b1 + b2
    ![0, 0, 0, 0, 0, 1, 0, 0], -- b1
    ![0, 0, 0, 0, 1, 1, 0, 0]] -- b0 + b1
  let coeff : Fin 4 → Fin 8 → ZMod 2 := ![
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, 1, 1],
    ![0, 1, 0, 0, 1, 1, 0, 0],
    ![0, 0, 1, 1, 0, 1, 1, 0]]
  refine hasDepth1QMC_of_bilinear truncMul4 u v coeff fun x j => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  match j with
  | 0 => simp [truncMul4, u, v, coeff, Fin.sum_univ_eight, dotProduct]
  | 1 =>
    simp only [truncMul4, u, v, coeff, Fin.sum_univ_eight, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc x 0 * x 4 + x 2 * x 4 + (x 1 + x 2) * x 5 + (x 0 + x 1 + x 2) * (x 4 + x 5)
        = x 0 * x 5 + x 1 * x 4 + 2 * (x 0 * x 4 + x 1 * x 5 + x 2 * x 4 + x 2 * x 5) := by ring
      _ = x 0 * x 5 + x 1 * x 4 := by rw [h2, zero_mul, add_zero]
  | 2 =>
    simp only [truncMul4, u, v, coeff, Fin.sum_univ_eight, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc x 2 * x 4 + (x 0 + x 1) * x 6 + x 1 * (x 5 + x 6)
        = x 0 * x 6 + x 1 * x 5 + x 2 * x 4 + 2 * (x 1 * x 6) := by ring
      _ = x 0 * x 6 + x 1 * x 5 + x 2 * x 4 := by rw [h2, zero_mul, add_zero]
  | 3 =>
    simp only [truncMul4, u, v, coeff, Fin.sum_univ_eight, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc x 3 * x 4 + x 0 * x 7 + x 1 * (x 5 + x 6) + (x 1 + x 2) * x 5
        = x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4 + 2 * (x 1 * x 5) := by ring
      _ = x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4 := by rw [h2, zero_mul, add_zero]

/-- **Theorem 9B (`HasDepth1QMC cycMul4 8`, hence `MC(CycMul₄) ≤ qMC(CycMul₄) ≤ 8`):**
Proves `HasDepth1QMC cycMul4 8` via an explicit 8-gate witness with separated bilinear operands for
cyclic convolution `𝔽₂[x]/(x⁴ + 1)` (cf. bilinear rank `8` in Wang 2026 `arXiv:2603.07280`). -/
theorem mc_cycMul4_le_8 : HasDepth1QMC cycMul4 8 := by
  let u : Fin 8 → Vec 8 := ![
    ![1, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0],
    ![1, 1, 1, 1, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0, 0, 0]]
  let v : Fin 8 → Vec 8 := ![
    ![0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 1, 0, 1, 0]]
  let coeff : Fin 4 → Fin 8 → ZMod 2 := ![
    ![0, 0, 1, 1, 1, 0, 0, 1],
    ![1, 1, 1, 1, 0, 1, 0, 1],
    ![0, 1, 1, 1, 1, 0, 1, 0],
    ![0, 0, 1, 1, 0, 1, 1, 0]]
  refine hasDepth1QMC_of_bilinear cycMul4 u v coeff fun x j => ?_
  have h2 : (2 : ZMod 2) = 0 := rfl
  match j with
  | 0 =>
    simp only [cycMul4, u, v, coeff, Fin.sum_univ_eight, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc x 3 * (x 4 + x 5 + x 6 + x 7) + (x 0 + x 1 + x 2 + x 3) * x 7 +
          (x 0 + x 2) * (x 6 + x 7) + (x 0 + x 3) * (x 4 + x 6)
        = x 0 * x 4 + x 1 * x 7 + x 2 * x 6 + x 3 * x 5 +
          2 * (x 0 * x 6 + x 0 * x 7 + x 2 * x 7 + x 3 * x 4 + x 3 * x 6 + x 3 * x 7) := by ring
      _ = x 0 * x 4 + x 1 * x 7 + x 2 * x 6 + x 3 * x 5 := by rw [h2, zero_mul, add_zero]
  | 1 =>
    simp only [cycMul4, u, v, coeff, Fin.sum_univ_eight, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc (x 0 + x 1 + x 2 + x 3) * (x 4 + x 5 + x 6 + x 7) + (x 2 + x 3) * (x 4 + x 5 + x 6 + x 7) +
          x 3 * (x 4 + x 5 + x 6 + x 7) + (x 0 + x 1 + x 2 + x 3) * x 7 +
          (x 1 + x 3) * (x 5 + x 6) + (x 0 + x 3) * (x 4 + x 6)
        = x 0 * x 5 + x 1 * x 4 + x 2 * x 7 + x 3 * x 6 +
          2 * (x 0 * x 4 + x 0 * x 6 + x 0 * x 7 + x 1 * x 5 + x 1 * x 6 + x 1 * x 7 +
               x 2 * x 4 + x 2 * x 5 + x 2 * x 6 + x 2 * x 7 +
               2 * x 3 * x 4 + 2 * x 3 * x 5 + 2 * x 3 * x 6 + 2 * x 3 * x 7) := by ring
      _ = x 0 * x 5 + x 1 * x 4 + x 2 * x 7 + x 3 * x 6 := by rw [h2, zero_mul, add_zero]
  | 2 =>
    simp only [cycMul4, u, v, coeff, Fin.sum_univ_eight, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc (x 2 + x 3) * (x 4 + x 5 + x 6 + x 7) + x 3 * (x 4 + x 5 + x 6 + x 7) +
          (x 0 + x 1 + x 2 + x 3) * x 7 + (x 0 + x 2) * (x 6 + x 7) + (x 1 + x 2) * (x 5 + x 7)
        = x 0 * x 6 + x 1 * x 5 + x 2 * x 4 + x 3 * x 7 +
          2 * (x 0 * x 7 + x 1 * x 7 + x 2 * x 5 + x 2 * x 6 + 2 * x 2 * x 7 +
               x 3 * x 4 + x 3 * x 5 + x 3 * x 6 + x 3 * x 7) := by ring
      _ = x 0 * x 6 + x 1 * x 5 + x 2 * x 4 + x 3 * x 7 := by rw [h2, zero_mul, add_zero]
  | 3 =>
    simp only [cycMul4, u, v, coeff, Fin.sum_univ_eight, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
    calc x 3 * (x 4 + x 5 + x 6 + x 7) + (x 0 + x 1 + x 2 + x 3) * x 7 +
          (x 1 + x 3) * (x 5 + x 6) + (x 1 + x 2) * (x 5 + x 7)
        = x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4 +
          2 * (x 1 * x 5 + x 1 * x 7 + x 2 * x 7 + x 3 * x 5 + x 3 * x 6 + x 3 * x 7) := by ring
      _ = x 0 * x 7 + x 1 * x 6 + x 2 * x 5 + x 3 * x 4 := by rw [h2, zero_mul, add_zero]

end RhoFloor.Frontier.SpaDay

