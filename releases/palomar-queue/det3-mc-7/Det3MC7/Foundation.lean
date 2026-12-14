module

public import Det3MC7.CircuitModel
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

/-!
# Foundation, Target A Upper Bounds, `GL₃(𝔽₂) × GL₃(𝔽₂)` Symmetry, and Target B (`TruncMul₅` / `TruncMulₙ`)

Self-contained pure-Mathlib4 foundation for `det3-mc-7`:
- Boolean derivatives, quadratic forms, alternating polar matrices, and Weyl-squaring bias.
- Four universal Fourier-collapse theorems and strict `> 1/2` quadratic bias.
- Exact depth-1 collapse (`mc_deg2_eq_qmc`), zero-slack rigidity (`zero_slack_rigidity`),
  and slack-1 rigidity for `outDim F ≤ 4` (`slack1_rigidity_d_le_4`).
- Redundant gate elimination (`circuit_elim_redundant_gate`), 2D dual-span increment
  (`circuit_collapse_outside_span2`), multi-variable nonlinear subspace elimination
  (`circuit_elim_subspace`), and 4×4 Pfaffian rank-4 certification (`pf4_eq_one_imp_rank_ge_4`).
- Explicit Target A upper bounds (`mc_det3_le_8`, `mc_det3_rk1_a0_le_6`, `mc_det3_rk1_a1_le_6`,
  `mc_det3_rk2_a0_le_7`, `mc_det3_rk2_a1_le_7`, `mc_det3_rk3_tr0_le_7`) and constructive
  `GL₃(𝔽₂) × GL₃(𝔽₂)` 3-orbit normalization (`gl3RowReduce_spec`).
- Target B (`TruncMul₅` & infinite family `TruncMulₙ`): explicit 11-gate depth-1 bilinear circuit
  (`mc_truncMul5_le_11`), unrestricted inductive `+2` step (`mc_truncMul_step`), standalone
  `MC(TruncMul₃) ≥ 5`, `MC(TruncMul_n) ≥ 2n - 1` (`n ≥ 3`), `MC(TruncMul₅) ≥ 9`, and conditional
  lifts from `MC(TruncMul₄) ≥ 8` (`mc_truncMul5_ge_10_of_truncMul4`,
  `mc_truncMul_ge_two_mul_of_truncMul4`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Det3MC7

open scoped BigOperators Matrix

/-! ## Part 0: Self-Contained Fourier-Collapse, Rigidity & Subspace-Elimination Foundation (self-contained pure-Mathlib4 foundation) -/

/-! ## Section 1: Boolean Functions, Derivatives, Quadratic Forms, Polar Matrix & Weyl-Squaring Bias -/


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


/-- Every wire of an `MCProgram` has semantic degree `≤ 2`. -/
def IsDeg2Program {n g : ℕ} (P : MCProgram n g) : Prop :=
  ∀ i : Fin (n + g), IsQuad (fun x => P.allWires x i)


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
*(Implied by Yu Yoshimuta's 5-AND transfer theorem (`my-name-is-yu/math/.../small-budget/STRUCTURE.md`);
sharp in `d` via Yuki Obuchi's `d = 5` slack-1 separation (`ObuchiYuki/quadratic-mc-gap`)
and sharp in slack via Yu Yoshimuta's `d = 4` slack-2 separation (`my-name-is-yu/math/.../four-output-gap`).)* -/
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

/-! ## Section 1: General Circuit Tools — Redundant Gate Elimination, Gate-1/2 Collapse, and Linear-Subspace Substitution -/

/-- Drop gate `t₀` from an `MCAffine (n + (g + 1))` by replacing wire `n + t₀` with `r : MCAffine (n + t₀.val)`
(an affine combination of inputs and strictly earlier gates `< t₀`). -/
def MCAffine.elimGateAt {n g : ℕ} (a : MCAffine (n + (g + 1))) (t₀ : Fin (g + 1))
    (r : MCAffine (n + t₀.val)) : MCAffine (n + g) where
  const := a.const + a.mask (Fin.natAdd n t₀) * r.const
  mask idx :=
    let c := a.mask (Fin.natAdd n t₀)
    Fin.addCases
      (fun i : Fin n =>
        a.mask (Fin.castAdd (g + 1) i) + c * r.mask (Fin.castAdd t₀.val i))
      (fun u : Fin g =>
        a.mask (Fin.natAdd n (t₀.succAbove u)) +
        if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0)
      idx

lemma MCAffine.elimGateAt_eval {n g : ℕ} (a : MCAffine (n + (g + 1))) (t₀ : Fin (g + 1))
    (r : MCAffine (n + t₀.val))
    (w : Fin (n + (g + 1)) → ZMod 2) (w' : Fin (n + g) → ZMod 2)
    (hin : ∀ i : Fin n, w' (Fin.castAdd g i) = w (Fin.castAdd (g + 1) i))
    (hgate : ∀ u : Fin g, w' (Fin.natAdd n u) = w (Fin.natAdd n (t₀.succAbove u)))
    (hr : w (Fin.natAdd n t₀) =
      r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * w (Fin.castAdd (g + 1) i)) +
        ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) * w (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩)) :
    (a.elimGateAt t₀ r).eval w' = a.eval w := by
  simp only [MCAffine.eval, MCAffine.elimGateAt]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  set c := a.mask (Fin.natAdd n t₀)
  have hsum_in :
      (∑ i : Fin n, (a.mask (Fin.castAdd (g + 1) i) + c * r.mask (Fin.castAdd t₀.val i)) *
        w' (Fin.castAdd g i)) =
      (∑ i : Fin n, a.mask (Fin.castAdd (g + 1) i) * w (Fin.castAdd (g + 1) i)) +
      c * ∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * w (Fin.castAdd (g + 1) i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hin i]; ring
  have hsum_g1 :
      (∑ u : Fin g, (a.mask (Fin.natAdd n (t₀.succAbove u)) +
        if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
        w' (Fin.natAdd n u)) =
      (∑ u : Fin g, a.mask (Fin.natAdd n (t₀.succAbove u)) * w (Fin.natAdd n (t₀.succAbove u))) +
      c * ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
        w (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
    have hsplit :
        (∑ u : Fin g, (a.mask (Fin.natAdd n (t₀.succAbove u)) +
          if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u)) =
        (∑ u : Fin g, a.mask (Fin.natAdd n (t₀.succAbove u)) * w' (Fin.natAdd n u)) +
        ∑ u : Fin g, (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by rw [hgate u]
    · rw [Finset.mul_sum]
      have h1 : (∑ u : Fin g, (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u)) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin g => u.val < t₀.val),
            (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
              w' (Fin.natAdd n u) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [h1]
      refine Finset.sum_bij
        (fun u hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin t₀.val))
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ _ u₂ _ h => Fin.ext (congr_arg (@Fin.val t₀.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩)
        (fun u hu => ?_)
      have hu' : u.val < t₀.val := (Finset.mem_filter.mp hu).2
      have hlt : u.castSucc < t₀ := hu'
      have hsa : t₀.succAbove u = ⟨u.val, Nat.lt_trans hu' t₀.isLt⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; ext; rfl
      simp only [hu', ↓reduceDIte, hgate, hsa]; ring
  have hsum_full :
      (∑ u : Fin (g + 1), a.mask (Fin.natAdd n u) * w (Fin.natAdd n u)) =
      c * w (Fin.natAdd n t₀) +
      ∑ u : Fin g, a.mask (Fin.natAdd n (t₀.succAbove u)) * w (Fin.natAdd n (t₀.succAbove u)) := by
    rw [Fin.sum_univ_succAbove _ t₀]
  rw [hsum_in, hsum_g1, hsum_full, hr]
  ring

/-- Eliminate gate `t₀` from `P : MCProgram n (g + 1)` given its affine expression `r : MCAffine (n + t₀.val)`. -/
def MCProgram.elimGateAt {n : ℕ} :
    ∀ {g : ℕ} (t₀ : Fin (g + 1)), MCAffine (n + t₀.val) → MCProgram n (g + 1) → MCProgram n g
  | 0, _, _, .gate _ _ => .empty
  | _ + 1, t₀, r, .gate prev line =>
      Fin.lastCases
        (fun _ => prev)
        (fun u (r' : MCAffine (n + u.castSucc.val)) =>
          .gate (prev.elimGateAt u r') ⟨line.lhs.elimGateAt u r', line.rhs.elimGateAt u r'⟩)
        t₀ r

lemma MCProgram.elimGateAt_allWires {n : ℕ} :
    ∀ {g : ℕ} (t₀ : Fin (g + 1)) (r : MCAffine (n + t₀.val)) (P : MCProgram n (g + 1)) (x : Vec n),
      (P.allWires x (Fin.natAdd n t₀) =
        r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
          ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
            P.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩)) →
      ∀ u : Fin g,
        (P.elimGateAt t₀ r).allWires x (Fin.natAdd n u) = P.allWires x (Fin.natAdd n (t₀.succAbove u))
  | 0, _, _, .gate _ _, _, _, u => Fin.elim0 u
  | g + 1, t₀, r, .gate prev line, x, hr, u => by
      refine Fin.lastCases (motive := fun t₀ => ∀ (r : MCAffine (n + t₀.val)),
        (MCProgram.gate prev line).allWires x (Fin.natAdd n t₀) =
          r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
            ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
              (MCProgram.gate prev line).allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) →
        ∀ u : Fin (g + 1),
          ((MCProgram.gate prev line).elimGateAt t₀ r).allWires x (Fin.natAdd n u) =
            (MCProgram.gate prev line).allWires x (Fin.natAdd n (t₀.succAbove u))) ?_ ?_ t₀ r hr u
      · intro r _ u
        simp only [MCProgram.elimGateAt, Fin.lastCases_last, Fin.succAbove_last]
        have hc : Fin.natAdd n u.castSucc = (Fin.natAdd n u).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]
      · intro t' r hr u
        simp only [MCProgram.elimGateAt, Fin.lastCases_castSucc]
        have hr_prev : prev.allWires x (Fin.natAdd n t') =
            r.const + (∑ i : Fin n, r.mask (Fin.castAdd t'.val i) * x i) +
              ∑ j : Fin t'.val, r.mask (Fin.natAdd n j) *
                prev.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩) := by
          have hc1 : Fin.natAdd n t'.castSucc = (Fin.natAdd n t').castSucc := by ext; simp
          rw [hc1, MCProgram.allWires_castSucc] at hr
          refine hr.trans ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hc2 : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt t'.castSucc.isLt⟩ : Fin (g + 2)) =
              (Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩ : Fin (g + 1))).castSucc := by
            ext; simp
          rw [hc2, MCProgram.allWires_castSucc]
        have ih := prev.elimGateAt_allWires t' r x hr_prev
        refine Fin.lastCases ?_ ?_ u
        · have h1 : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by ext; simp
          have h2 : Fin.natAdd n (t'.castSucc.succAbove (Fin.last g)) = Fin.last (n + (g + 1)) := by
            have hsa : t'.castSucc.succAbove (Fin.last g) = Fin.last (g + 1) := by
              rw [Fin.succAbove_of_le_castSucc]
              · ext; simp
              · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last t')
            rw [hsa]; ext; simp
          simp only [MCProgram.allWires]
          rw [h1, h2]
          refine (Fin.snoc_last _ _).trans ?_
          symm
          refine (Fin.snoc_last (α := fun _ => ZMod 2) _ _).trans ?_
          symm
          have hr_eval : prev.allWires x (Fin.natAdd n t') =
              r.const + (∑ i : Fin n, r.mask (Fin.castAdd t'.val i) * prev.allWires x (Fin.castAdd (g + 1) i)) +
                ∑ j : Fin t'.val, r.mask (Fin.natAdd n j) *
                  prev.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩) := by
            refine hr_prev.trans ?_
            congr 1; congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd]
          have hL := line.lhs.elimGateAt_eval t' r (prev.allWires x) ((prev.elimGateAt t' r).allWires x)
            (fun i => by rw [prev.allWires_castAdd, (prev.elimGateAt t' r).allWires_castAdd])
            ih hr_eval
          have hR := line.rhs.elimGateAt_eval t' r (prev.allWires x) ((prev.elimGateAt t' r).allWires x)
            (fun i => by rw [prev.allWires_castAdd, (prev.elimGateAt t' r).allWires_castAdd])
            ih hr_eval
          rw [hL, hR]
        · intro v
          have hc1 : Fin.natAdd n v.castSucc = (Fin.natAdd n v).castSucc := by ext; simp
          have hsa : t'.castSucc.succAbove v.castSucc = (t'.succAbove v).castSucc := by
            by_cases h : v.castSucc < t'
            · rw [Fin.succAbove_of_castSucc_lt _ _ h,
                Fin.succAbove_of_castSucc_lt _ _ (show v.castSucc.castSucc < t'.castSucc from h)]
            · push Not at h
              rw [Fin.succAbove_of_le_castSucc _ _ h,
                Fin.succAbove_of_le_castSucc _ _ (show t'.castSucc ≤ v.castSucc.castSucc from h)]
              rfl
          have hc2 : Fin.natAdd n (t'.castSucc.succAbove v.castSucc) =
              (Fin.natAdd n (t'.succAbove v)).castSucc := by rw [hsa]; ext; simp
          rw [hc1, hc2, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc]
          exact ih v

/-- If gate `t₀` of an `MCCircuit` lies in `wireSpan C.program t₀.val`, it can be eliminated to produce
an equivalent circuit with `mcSize - 1` gates! -/
theorem circuit_elim_redundant_gate {n m k : ℕ} {F : Fin m → BFun n}
    (C : MCCircuit n m) (hsz : C.mcSize = k + 1) (hC : C.computes F)
    (t₀ : Fin (k + 1)) (hred : (hsz ▸ C.program).gateFun t₀ ∈ wireSpan (hsz ▸ C.program) t₀.val) :
    ∃ C' : MCCircuit n m, C'.mcSize = k ∧ C'.computes F := by
  rcases C with ⟨g, P, out⟩
  dsimp only at hsz hC hred
  subst hsz
  rw [wireSpan, Submodule.mem_sup] at hred
  rcases hred with ⟨f_aff, hf_aff, f_g, hf_g, hsum⟩
  rcases hf_aff with ⟨c₀, u₀, hu₀⟩
  have hset_eq : {f : BFun n | ∃ i : Fin (k + 1), i.val < t₀.val ∧ f = P.gateFun i} =
      Set.range (fun j : Fin t₀.val => P.gateFun ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
    ext f; constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩, j.isLt, rfl⟩
  rw [hset_eq, Submodule.mem_span_range_iff_exists_fun] at hf_g
  rcases hf_g with ⟨coeff, hcoeff⟩
  let r : MCAffine (n + t₀.val) := ⟨c₀, Fin.addCases u₀ coeff⟩
  have hr : ∀ x : Vec n, P.allWires x (Fin.natAdd n t₀) =
      r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
        ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
          P.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
    intro x
    have hx := congr_fun hsum x
    simp only [Pi.add_apply, hu₀ x, ← hcoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, MCProgram.gateFun] at hx
    simpa [r, Fin.addCases_left, Fin.addCases_right, add_assoc] using hx.symm
  refine ⟨⟨k, P.elimGateAt t₀ r, fun j => (out j).elimGateAt t₀ r⟩, rfl, fun x j => ?_⟩
  rw [← hC x j]
  refine (out j).elimGateAt_eval t₀ r (P.allWires x) ((P.elimGateAt t₀ r).allWires x)
    (fun i => by rw [P.allWires_castAdd, (P.elimGateAt t₀ r).allWires_castAdd])
    (P.elimGateAt_allWires t₀ r x (hr x)) ?_
  refine (hr x).trans ?_
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd]

/-- Helper: given any nonzero `w : Vec (n + 1)` and `d : ZMod 2`, construct an affine hyperplane embedding
`x₀ + ι(Vec n)` whose image is `{x | d + w ⬝ᵥ x = 0}` with `Function.Injective ι`. -/
lemma exists_hyperplane_embedding {n : ℕ} (d : ZMod 2) {w : Vec (n + 1)} (hw : w ≠ 0) :
    ∃ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)),
      Function.Injective ι ∧
      (∀ y : Vec n, dotProduct w (ι y) = 0) ∧
      (∀ y : Vec n, d + dotProduct w (x₀ + ι y) = 0) := by
  have hex_i : ∃ i₀ : Fin (n + 1), w i₀ = 1 := by
    by_contra h; push Not at h; apply hw; ext i
    rcases zmod2_eq_zero_or_one (w i) with h0 | h1
    · exact h0
    · exact (h i h1).elim
  rcases hex_i with ⟨i₀, hi₀⟩
  let x₀ : Vec (n + 1) := d • Pi.single i₀ 1
  let ι : Vec n →ₗ[ZMod 2] Vec (n + 1) :=
    { toFun := fun y => i₀.insertNth (∑ j : Fin n, w (i₀.succAbove j) * y j) y
      map_add' := fun y₁ y₂ => by
        ext i; refine Fin.succAboveCases i₀ ?_ ?_ i
        · simp only [Fin.insertNth_apply_same, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        · intro j; simp [Fin.insertNth_apply_succAbove]
      map_smul' := fun c y => by
        ext i; refine Fin.succAboveCases i₀ ?_ ?_ i
        · simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · intro j; simp [Fin.insertNth_apply_succAbove] }
  have hinj : Function.Injective ι := fun y₁ y₂ h => by
    ext j; have hj := congr_fun h (i₀.succAbove j); simpa [ι, Fin.insertNth_apply_succAbove] using hj
  have hι : ∀ y : Vec n, dotProduct w (ι y) = 0 := fun y => by
    unfold dotProduct
    rw [Fin.sum_univ_succAbove _ i₀]
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, hi₀, one_mul]
    exact zmod2_add_self _
  refine ⟨x₀, ι, hinj, hι, fun y => ?_⟩
  rw [dotProduct_add, hι y, add_zero]
  have hx0 : dotProduct w x₀ = d := by simp [dotProduct, x₀, Pi.single_apply, hi₀]
  rw [hx0, zmod2_add_self]

lemma isAffine_comp_affine {n n' : ℕ} (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    {f : BFun n'} (hf : IsAffine f) : IsAffine (fun y => f (x₀ + ι y)) := by
  rcases hf with ⟨c, u, hu⟩
  refine ⟨c + dotProduct u x₀, fun j => dotProduct u (ι (Pi.single j 1)), fun y => ?_⟩
  dsimp only
  rw [hu (x₀ + ι y), dotProduct_add, ← add_assoc]
  congr 1
  conv_lhs => rw [vec_eq_sum_single y]
  rw [map_sum]
  simp_rw [map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Algebraic helper in `𝔽₂`: for any two vectors `u, v`, any `w₁, w₂ ∈ span {u, v}` satisfy
`(w₁ · x)(w₂ · x) = γ (u · x)(v · x) + affine`. -/
lemma span2_mul_eq_uv {n : ℕ} (u v w₁ w₂ : Vec n)
    (hw₁ : w₁ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec n)))
    (hw₂ : w₂ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec n))) :
    ∃ (γ : ZMod 2) (m : BFun n), IsAffine m ∧
      ∀ x : Vec n, dotProduct w₁ x * dotProduct w₂ x = γ * (dotProduct u x * dotProduct v x) + m x := by
  rw [Submodule.mem_span_pair] at hw₁ hw₂
  rcases hw₁ with ⟨a₁, b₁, rfl⟩
  rcases hw₂ with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * b₂ + b₁ * a₂, fun x => (a₁ * a₂) * dotProduct u x + (b₁ * b₂) * dotProduct v x, ?_, fun x => ?_⟩
  · refine ⟨0, (a₁ * a₂) • u + (b₁ * b₂) • v, fun x => ?_⟩
    simp only [zero_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hsq : ∀ z : ZMod 2, z * z = z := zmod2_mul_self
    calc (a₁ * (u ⬝ᵥ x) + b₁ * (v ⬝ᵥ x)) * (a₂ * (u ⬝ᵥ x) + b₂ * (v ⬝ᵥ x))
        = (a₁ * b₂ + b₁ * a₂) * (u ⬝ᵥ x * v ⬝ᵥ x) +
          (a₁ * a₂) * (u ⬝ᵥ x * u ⬝ᵥ x) + (b₁ * b₂) * (v ⬝ᵥ x * v ⬝ᵥ x) := by ring
      _ = (a₁ * b₂ + b₁ * a₂) * (u ⬝ᵥ x * v ⬝ᵥ x) +
          ((a₁ * a₂) * (u ⬝ᵥ x) + (b₁ * b₂) * (v ⬝ᵥ x)) := by rw [hsq, hsq]; ring

/-- Algebraic helper in `𝔽₂`: for any `w ∈ span {u, v}`, `(u · x)(v · x)(w · x) = γ (u · x)(v · x)`. -/
lemma span2_uv_mul_eq {n : ℕ} (u v w : Vec n)
    (hw : w ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec n))) :
    ∃ γ : ZMod 2, ∀ x : Vec n, (dotProduct u x * dotProduct v x) * dotProduct w x =
      γ * (dotProduct u x * dotProduct v x) := by
  rw [Submodule.mem_span_pair] at hw
  rcases hw with ⟨a, b, rfl⟩
  refine ⟨a + b, fun x => ?_⟩
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hsq : ∀ z : ZMod 2, z * z = z := zmod2_mul_self
  calc (u ⬝ᵥ x * v ⬝ᵥ x) * (a * (u ⬝ᵥ x) + b * (v ⬝ᵥ x))
      = a * ((u ⬝ᵥ x * u ⬝ᵥ x) * v ⬝ᵥ x) + b * (u ⬝ᵥ x * (v ⬝ᵥ x * v ⬝ᵥ x)) := by ring
    _ = (a + b) * (u ⬝ᵥ x * v ⬝ᵥ x) := by rw [hsq, hsq]; ring

/-- **Universal Gate-1 + Gate-2 Collapse Theorem (`circuit_collapse_outside_span2`):**
Let `u, v : Vec (n + 1)` and `k ≥ 2`. Suppose:
1. Every circuit computing `F` has `mcSize ≥ k`, AND
2. For EVERY nonzero `w ∉ span {u, v}` and every injective affine hyperplane embedding `(x₀, ι)`
   orthogonal to `w`, every circuit computing `F ∘ (x₀ + ι ·)` has `mcSize ≥ k`.
Then EVERY circuit computing `F` has `mcSize ≥ k + 1`! -/
theorem circuit_collapse_outside_span2 {n m k : ℕ} {F : Fin m → BFun (n + 1)}
    (hk : 2 ≤ k) (u v : Vec (n + 1))
    (hfull : ∀ C : MCCircuit (n + 1) m, C.computes F → k ≤ C.mcSize)
    (hH : ∀ (w : Vec (n + 1)), w ≠ 0 → w ∉ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) →
      ∀ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)),
        Function.Injective ι → (∀ y, dotProduct w (ι y) = 0) →
        ∀ C' : MCCircuit n m, C'.computes (fun j y => F j (x₀ + ι y)) → k ≤ C'.mcSize)
    (C : MCCircuit (n + 1) m) (hC : C.computes F) : k + 1 ≤ C.mcSize := by
  by_contra hlt
  have hge := hfull C hC
  have hsz : C.mcSize = k := by omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rcases C with ⟨g, P, out⟩
  dsimp only at hsz hC
  subst hsz
  -- Helper 1: No gate t₀ can be redundant on all of Vec (n + 1)!
  have no_red_full : ∀ t₀ : Fin (k' + 2), P.gateFun t₀ ∉ wireSpan P t₀.val := by
    intro t₀ hred
    rcases circuit_elim_redundant_gate ⟨k' + 2, P, out⟩ rfl hC t₀ hred with ⟨C', hC'sz, hC'comp⟩
    have := hfull C' hC'comp; omega
  -- Helper 2: If d + w · x = 0 forces gate t₀ into wireSpan (P.substAffine x₀ ι) t₀.val, then w ∈ span {u, v}!
  have must_in_span2 : ∀ (d : ZMod 2) (w : Vec (n + 1)) (t₀ : Fin (k' + 2)),
      (∀ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)),
        (∀ y, d + dotProduct w (x₀ + ι y) = 0) →
        (P.substAffine x₀ ι).gateFun t₀ ∈ wireSpan (P.substAffine x₀ ι) t₀.val) →
      w ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
    intro d w t₀ hkill
    by_contra hnot
    have hw_ne : w ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    rcases exists_hyperplane_embedding d hw_ne with ⟨x₀, ι, hinj, hι, hzero⟩
    let C₁ : MCCircuit n m := (⟨k' + 2, P, out⟩ : MCCircuit (n + 1) m).substAffine x₀ ι
    have hC₁comp := MCCircuit.substAffine_computes x₀ ι ⟨k' + 2, P, out⟩ hC
    rcases circuit_elim_redundant_gate C₁ rfl hC₁comp t₀ (hkill x₀ ι hzero) with ⟨C', hC'sz, hC'comp⟩
    have := hH w hw_ne hnot x₀ ι hinj hι C' hC'comp
    omega
  -- Helper 3: Restricting a gateFun via substAffine!
  have hgate_subst : ∀ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)) (t : Fin (k' + 2)) (y : Vec n),
      (P.substAffine x₀ ι).gateFun t y = P.gateFun t (x₀ + ι y) := fun x₀ ι t y => by
    exact P.substAffine_allWires_gate x₀ ι y t
  -- Helper 4: wireSpan 0 = affineSubmodule!
  have hws0 : wireSpan P 0 = affineSubmodule (n + 1) := by
    dsimp only [wireSpan]
    have hemp : {f : BFun (n + 1) | ∃ i : Fin (k' + 2), i.val < 0 ∧ f = P.gateFun i} = ∅ := by ext f; simp
    rw [hemp, Submodule.span_empty, sup_bot_eq]
  have hws0' : ∀ (x₀ : Vec (n + 1)) (ι : Vec n →ₗ[ZMod 2] Vec (n + 1)),
      wireSpan (P.substAffine x₀ ι) 0 = affineSubmodule n := fun x₀ ι => by
    dsimp only [wireSpan]
    have hemp : {f : BFun n | ∃ i : Fin (k' + 2), i.val < 0 ∧ f = (P.substAffine x₀ ι).gateFun i} = ∅ := by
      ext f; simp
    rw [hemp, Submodule.span_empty, sup_bot_eq]
  -- Helper 5: wireSpan 1 = D ⊔ span {gateFun 0}!
  have hmem_ws1 : ∀ {k'' : ℕ} (Q : MCProgram k'' (k' + 2)) (γ : ZMod 2) (m : BFun k''),
      IsAffine m → (γ • Q.gateFun 0 + m) ∈ wireSpan Q 1 := by
    intro k'' Q γ m hm
    rw [add_comm (γ • Q.gateFun 0) m]
    refine Submodule.add_mem _ (Submodule.mem_sup_left hm)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)))
  -- GATE 0: g₀ = L₀ * R₀!
  have hL0 : IsAffine (P.gateLhs 0) := by
    have hm := gateLhs_mem_wireSpan P 0; change P.gateLhs 0 ∈ wireSpan P 0 at hm; rwa [hws0] at hm
  have hR0 : IsAffine (P.gateRhs 0) := by
    have hm := gateRhs_mem_wireSpan P 0; change P.gateRhs 0 ∈ wireSpan P 0 at hm; rwa [hws0] at hm
  rcases hL0 with ⟨d₁, w₁, hw₁⟩
  rcases hR0 with ⟨d₂, w₂, hw₂⟩
  have hw₁_mem : w₁ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
    refine must_in_span2 d₁ w₁ 0 fun x₀ ι hzero => ?_
    change (P.substAffine x₀ ι).gateFun 0 ∈ wireSpan (P.substAffine x₀ ι) 0
    rw [hws0']
    have h0 : (P.substAffine x₀ ι).gateFun 0 = 0 := by
      ext y; rw [hgate_subst, P.gateFun_eq_mul, Pi.mul_apply, hw₁, hzero y, zero_mul]; rfl
    rw [h0]; exact isAffine_const 0
  have hw₂_mem : w₂ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
    refine must_in_span2 d₂ w₂ 0 fun x₀ ι hzero => ?_
    change (P.substAffine x₀ ι).gateFun 0 ∈ wireSpan (P.substAffine x₀ ι) 0
    rw [hws0']
    have h0 : (P.substAffine x₀ ι).gateFun 0 = 0 := by
      ext y; rw [hgate_subst, P.gateFun_eq_mul, Pi.mul_apply, hw₂, hzero y, mul_zero]; rfl
    rw [h0]; exact isAffine_const 0
  -- Hence g₀ = (u · x)(v · x) + m₀ for some affine m₀!
  rcases span2_mul_eq_uv u v w₁ w₂ hw₁_mem hw₂_mem with ⟨γ₀, m₀', hm₀', hmul0⟩
  have hg0_eq : ∃ m₀ : BFun (n + 1), IsAffine m₀ ∧
      ∀ x : Vec (n + 1), P.gateFun 0 x = γ₀ * (dotProduct u x * dotProduct v x) + m₀ x := by
    let m₀ : BFun (n + 1) := fun x => m₀' x + (d₁ * d₂ + d₁ * dotProduct w₂ x + d₂ * dotProduct w₁ x)
    have hm₀ : IsAffine m₀ := by
      refine isAffine_add hm₀' ⟨d₁ * d₂, d₁ • w₂ + d₂ • w₁, fun x => ?_⟩
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    refine ⟨m₀, hm₀, fun x => ?_⟩
    rw [P.gateFun_eq_mul, Pi.mul_apply, hw₁, hw₂]
    have hm := hmul0 x
    dsimp only [m₀]
    calc (d₁ + w₁ ⬝ᵥ x) * (d₂ + w₂ ⬝ᵥ x)
        = (w₁ ⬝ᵥ x * w₂ ⬝ᵥ x) + (d₁ * d₂ + d₁ * (w₂ ⬝ᵥ x) + d₂ * (w₁ ⬝ᵥ x)) := by ring
      _ = γ₀ * (u ⬝ᵥ x * v ⬝ᵥ x) + (m₀' x + (d₁ * d₂ + d₁ * (w₂ ⬝ᵥ x) + d₂ * (w₁ ⬝ᵥ x))) := by
          rw [hm]; ring
  rcases hg0_eq with ⟨m₀, hm₀, hg0⟩
  have hγ₀_one : γ₀ = 1 := by
    rcases zmod2_eq_zero_or_one γ₀ with rfl | rfl
    · exfalso; apply no_red_full 0; change P.gateFun 0 ∈ wireSpan P 0; rw [hws0]
      have : P.gateFun 0 = m₀ := funext fun x => by simp [hg0 x]
      rwa [this]
    · rfl
  subst hγ₀_one
  simp only [one_mul] at hg0
  -- GATE 1: P₁, Q₁ ∈ wireSpan P 1 = D ⊔ span {g₀}!
  have hws1_decomp : ∀ f : BFun (n + 1), f ∈ wireSpan P 1 →
      ∃ (α : ZMod 2) (L : BFun (n + 1)), IsAffine L ∧ f = α • P.gateFun 0 + L := by
    intro f hf
    rw [wireSpan, Submodule.mem_sup] at hf
    rcases hf with ⟨L, hL, g', hg', rfl⟩
    have hset : {f : BFun (n + 1) | ∃ i : Fin (k' + 2), i.val < 1 ∧ f = P.gateFun i} = {P.gateFun 0} := by
      ext h; constructor
      · rintro ⟨i, hi, rfl⟩
        have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
        simp [hi0]
      · rintro rfl; exact ⟨0, by simp, rfl⟩
    rw [hset, Submodule.mem_span_singleton] at hg'
    rcases hg' with ⟨α, rfl⟩
    exact ⟨α, L, hL, add_comm _ _⟩
  have hP1_mem : P.gateLhs 1 ∈ wireSpan P 1 := gateLhs_mem_wireSpan P 1
  have hQ1_mem : P.gateRhs 1 ∈ wireSpan P 1 := gateRhs_mem_wireSpan P 1
  rcases hws1_decomp _ hP1_mem with ⟨α, L₁, hL₁, hP1⟩
  rcases hws1_decomp _ hQ1_mem with ⟨β, R₁, hR₁, hQ1⟩
  -- Helper: given affine A, B such that g₁ = A * B + γ • g₀ + m_aff (with IsAffine m_aff), contradiction!
  have kill_aff_prod : ∀ (A B m_aff : BFun (n + 1)) (γ : ZMod 2),
      IsAffine A → IsAffine B → IsAffine m_aff →
      (∀ x, P.gateFun 1 x = γ * P.gateFun 0 x + m_aff x + A x * B x) → False := by
    intro A B m_aff γ hA hB hm_aff hform
    rcases hA with ⟨cA, wA, hwA⟩
    rcases hB with ⟨cB, wB, hwB⟩
    have hwA_mem : wA ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
      refine must_in_span2 cA wA 1 fun x₀ ι hzero => ?_
      have heq : (P.substAffine x₀ ι).gateFun 1 =
          γ • (P.substAffine x₀ ι).gateFun 0 + (fun y => m_aff (x₀ + ι y)) := by
        ext y
        rw [hgate_subst, hform, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgate_subst, hwA, hzero y, zero_mul, add_zero]
      rw [heq]
      exact hmem_ws1 (P.substAffine x₀ ι) γ _ (isAffine_comp_affine x₀ ι hm_aff)
    have hwB_mem : wB ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
      refine must_in_span2 cB wB 1 fun x₀ ι hzero => ?_
      have heq : (P.substAffine x₀ ι).gateFun 1 =
          γ • (P.substAffine x₀ ι).gateFun 0 + (fun y => m_aff (x₀ + ι y)) := by
        ext y
        rw [hgate_subst, hform, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgate_subst, hwB, hzero y, mul_zero, add_zero]
      rw [heq]
      exact hmem_ws1 (P.substAffine x₀ ι) γ _ (isAffine_comp_affine x₀ ι hm_aff)
    -- Both wA, wB ∈ span {u, v} ⇒ A * B ∈ D ⊔ span {g₀} ⇒ g₁ ∈ wireSpan P 1, contradiction!
    rcases span2_mul_eq_uv u v wA wB hwA_mem hwB_mem with ⟨δ, mAB', hmAB', hAB⟩
    apply no_red_full 1
    let m_tot : BFun (n + 1) := fun x =>
      m_aff x + δ * m₀ x + mAB' x + (cA * cB + cA * dotProduct wB x + cB * dotProduct wA x)
    have hm_tot : IsAffine m_tot := by
      refine isAffine_add (isAffine_add (isAffine_add hm_aff (isAffine_smul δ hm₀)) hmAB')
        ⟨cA * cB, cA • wB + cB • wA, fun x => ?_⟩
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    have heq : P.gateFun 1 = (γ + δ) • P.gateFun 0 + m_tot := by
      ext x
      rw [hform x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hwA x, hwB x]
      have h1 := hAB x
      have h2 := hg0 x
      have h2m : P.gateFun 0 x + m₀ x = dotProduct u x * dotProduct v x := by
        rw [h2, add_assoc, zmod2_add_self, add_zero]
      dsimp only [m_tot]
      calc γ * P.gateFun 0 x + m_aff x + (cA + wA ⬝ᵥ x) * (cB + wB ⬝ᵥ x)
          = γ * P.gateFun 0 x + m_aff x + (wA ⬝ᵥ x * wB ⬝ᵥ x) +
            (cA * cB + cA * (wB ⬝ᵥ x) + cB * (wA ⬝ᵥ x)) := by ring
        _ = γ * P.gateFun 0 x + m_aff x + (δ * (u ⬝ᵥ x * v ⬝ᵥ x) + mAB' x) +
            (cA * cB + cA * (wB ⬝ᵥ x) + cB * (wA ⬝ᵥ x)) := by rw [h1]
        _ = γ * P.gateFun 0 x + m_aff x + (δ * (P.gateFun 0 x + m₀ x) + mAB' x) +
            (cA * cB + cA * (wB ⬝ᵥ x) + cB * (wA ⬝ᵥ x)) := by rw [← h2m]
        _ = (γ + δ) * P.gateFun 0 x +
            (m_aff x + δ * m₀ x + mAB' x + (cA * cB + cA * (wB ⬝ᵥ x) + cB * (wA ⬝ᵥ x))) := by ring
    rw [heq]
    exact hmem_ws1 P (γ + δ) m_tot hm_tot
  -- Helper: given affine P_aff, Q_aff such that g₁ = (g₀ + P_aff) * Q_aff, contradiction!
  have kill_g0_prod : ∀ (P_aff Q_aff : BFun (n + 1)), IsAffine P_aff → IsAffine Q_aff →
      (∀ x, P.gateFun 1 x = (P.gateFun 0 x + P_aff x) * Q_aff x) → False := by
    intro P_aff Q_aff hPa hQa hform
    rcases hQa with ⟨cQ, wQ, hwQ⟩
    have hwQ_mem : wQ ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec (n + 1))) := by
      refine must_in_span2 cQ wQ 1 fun x₀ ι hzero => ?_
      have h0 : (P.substAffine x₀ ι).gateFun 1 = (0 : ZMod 2) • (P.substAffine x₀ ι).gateFun 0 + 0 := by
        ext y
        rw [hgate_subst, hform, hwQ, hzero y, mul_zero]; simp
      rw [h0]
      exact hmem_ws1 (P.substAffine x₀ ι) 0 0 (isAffine_const 0)
    rcases span2_uv_mul_eq u v wQ hwQ_mem with ⟨δ, hδ⟩
    let γ : ZMod 2 := cQ + δ
    refine kill_aff_prod (m₀ + P_aff) Q_aff (γ • m₀) γ
      (isAffine_add hm₀ hPa) ⟨cQ, wQ, hwQ⟩ (isAffine_smul γ hm₀) fun x => ?_
    rw [hform x, hg0 x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmulQ : (u ⬝ᵥ x * v ⬝ᵥ x) * Q_aff x = γ * (u ⬝ᵥ x * v ⬝ᵥ x) := by
      rw [hwQ x]
      calc (u ⬝ᵥ x * v ⬝ᵥ x) * (cQ + wQ ⬝ᵥ x)
          = cQ * (u ⬝ᵥ x * v ⬝ᵥ x) + (u ⬝ᵥ x * v ⬝ᵥ x) * (wQ ⬝ᵥ x) := by ring
        _ = (cQ + δ) * (u ⬝ᵥ x * v ⬝ᵥ x) := by rw [hδ x]; ring
    calc (u ⬝ᵥ x * v ⬝ᵥ x + m₀ x + P_aff x) * Q_aff x
        = (u ⬝ᵥ x * v ⬝ᵥ x) * Q_aff x + (m₀ x + P_aff x) * Q_aff x := by ring
      _ = γ * (u ⬝ᵥ x * v ⬝ᵥ x) + (m₀ x + P_aff x) * Q_aff x := by rw [hmulQ]
      _ = γ * (u ⬝ᵥ x * v ⬝ᵥ x + m₀ x) + γ * m₀ x + (m₀ x + P_aff x) * Q_aff x := by
          have hz : γ * m₀ x + γ * m₀ x = 0 := zmod2_add_self _
          calc γ * (u ⬝ᵥ x * v ⬝ᵥ x) + (m₀ x + P_aff x) * Q_aff x
              = γ * (u ⬝ᵥ x * v ⬝ᵥ x) + (γ * m₀ x + γ * m₀ x) + (m₀ x + P_aff x) * Q_aff x := by
                rw [hz, add_zero]
            _ = _ := by ring
  -- Now split on (α, β) ∈ (ZMod 2)²!
  rcases zmod2_eq_zero_or_one α with rfl | rfl <;> rcases zmod2_eq_zero_or_one β with rfl | rfl
  · refine kill_aff_prod L₁ R₁ 0 0 hL₁ hR₁ (isAffine_const 0) fun x => ?_
    rw [P.gateFun_eq_mul, Pi.mul_apply, hP1, hQ1]; simp
  · refine kill_g0_prod R₁ L₁ hR₁ hL₁ fun x => ?_
    rw [P.gateFun_eq_mul, Pi.mul_apply, hP1, hQ1]; simp [mul_comm]
  · refine kill_g0_prod L₁ R₁ hL₁ hR₁ fun x => ?_
    rw [P.gateFun_eq_mul, Pi.mul_apply, hP1, hQ1]; simp
  · refine kill_g0_prod L₁ (fun x => 1 + L₁ x + R₁ x) hL₁
      (isAffine_add (isAffine_add (isAffine_const 1) hL₁) hR₁) fun x => ?_
    rw [P.gateFun_eq_mul, Pi.mul_apply, hP1, hQ1]
    simp only [Pi.add_apply, one_smul]
    have key : ∀ a b c : ZMod 2, (a + b) * (a + c) = (a + b) * (1 + b + c) := by decide
    exact key (P.gateFun 0 x) (L₁ x) (R₁ x)

/-! ### General Nonlinear Gate-Elimination Substitution Theorem (`circuit_elim_one_var` & `circuit_elim_subspace`) -/

/-- Substitute the last input wire `Fin.last n` with `0` in an `MCAffine ((n + 1) + g)` (used for gates `< t₀`). -/
def MCAffine.killLastInput {n g : ℕ} (a : MCAffine ((n + 1) + g)) : MCAffine (n + g) where
  const := a.const
  mask idx := Fin.addCases
    (fun i : Fin n => a.mask (Fin.castAdd g i.castSucc))
    (fun u : Fin g => a.mask (Fin.natAdd (n + 1) u))
    idx

lemma MCAffine.killLastInput_eval {n g : ℕ} (a : MCAffine ((n + 1) + g))
    (w : Fin ((n + 1) + g) → ZMod 2) (w' : Fin (n + g) → ZMod 2)
    (hin : ∀ i : Fin n, w' (Fin.castAdd g i) = w (Fin.castAdd g i.castSucc))
    (hlast : w (Fin.castAdd g (Fin.last n)) = 0)
    (hgate : ∀ u : Fin g, w' (Fin.natAdd n u) = w (Fin.natAdd (n + 1) u)) :
    a.killLastInput.eval w' = a.eval w := by
  simp only [MCAffine.eval, MCAffine.killLastInput]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_castSucc (n := n)]
  simp only [Fin.addCases_left, Fin.addCases_right, hlast, mul_zero, add_zero]
  congr 1; congr 1
  · refine Finset.sum_congr rfl fun i _ => by rw [hin i]
  · refine Finset.sum_congr rfl fun u _ => by rw [hgate u]

/-- Simultaneously substitute the last input wire `Fin.last n` by `r : MCAffine (n + t₀.val)` AND drop gate `t₀`
(which evaluates to `0` under this substitution)! -/
def MCAffine.substLastAndDrop {n g : ℕ} (a : MCAffine ((n + 1) + (g + 1))) (t₀ : Fin (g + 1))
    (r : MCAffine (n + t₀.val)) : MCAffine (n + g) where
  const := a.const + a.mask (Fin.castAdd (g + 1) (Fin.last n)) * r.const
  mask idx :=
    let c := a.mask (Fin.castAdd (g + 1) (Fin.last n))
    Fin.addCases
      (fun i : Fin n =>
        a.mask (Fin.castAdd (g + 1) i.castSucc) + c * r.mask (Fin.castAdd t₀.val i))
      (fun u : Fin g =>
        a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) +
        if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0)
      idx

lemma MCAffine.substLastAndDrop_eval {n g : ℕ} (a : MCAffine ((n + 1) + (g + 1))) (t₀ : Fin (g + 1))
    (r : MCAffine (n + t₀.val))
    (w : Fin ((n + 1) + (g + 1)) → ZMod 2) (w' : Fin (n + g) → ZMod 2)
    (hin : ∀ i : Fin n, w' (Fin.castAdd g i) = w (Fin.castAdd (g + 1) i.castSucc))
    (hgate : ∀ u : Fin g, w' (Fin.natAdd n u) = w (Fin.natAdd (n + 1) (t₀.succAbove u)))
    (hgt0 : w (Fin.natAdd (n + 1) t₀) = 0)
    (hlast : w (Fin.castAdd (g + 1) (Fin.last n)) =
      r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * w (Fin.castAdd (g + 1) i.castSucc)) +
        ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
          w (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩)) :
    (a.substLastAndDrop t₀ r).eval w' = a.eval w := by
  simp only [MCAffine.eval, MCAffine.substLastAndDrop]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_castSucc (n := n)]
  simp only [Fin.addCases_left, Fin.addCases_right]
  set c := a.mask (Fin.castAdd (g + 1) (Fin.last n))
  have hsum_in :
      (∑ i : Fin n, (a.mask (Fin.castAdd (g + 1) i.castSucc) + c * r.mask (Fin.castAdd t₀.val i)) *
        w' (Fin.castAdd g i)) =
      (∑ i : Fin n, a.mask (Fin.castAdd (g + 1) i.castSucc) * w (Fin.castAdd (g + 1) i.castSucc)) +
      c * ∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * w (Fin.castAdd (g + 1) i.castSucc) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [hin i]; ring
  have hsum_g1 :
      (∑ u : Fin g, (a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) +
        if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
        w' (Fin.natAdd n u)) =
      (∑ u : Fin g, a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) * w (Fin.natAdd (n + 1) (t₀.succAbove u))) +
      c * ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
        w (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
    have hsplit :
        (∑ u : Fin g, (a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) +
          if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u)) =
        (∑ u : Fin g, a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) * w' (Fin.natAdd n u)) +
        ∑ u : Fin g, (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => by rw [hgate u]
    · rw [Finset.mul_sum]
      have h1 : (∑ u : Fin g, (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
          w' (Fin.natAdd n u)) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin g => u.val < t₀.val),
            (if h : u.val < t₀.val then c * r.mask (Fin.natAdd n ⟨u.val, h⟩) else 0) *
              w' (Fin.natAdd n u) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [h1]
      refine Finset.sum_bij
        (fun u hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin t₀.val))
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ _ u₂ _ h => Fin.ext (congr_arg (@Fin.val t₀.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, by ext; rfl⟩)
        (fun u hu => ?_)
      have hu' : u.val < t₀.val := (Finset.mem_filter.mp hu).2
      have hlt : u.castSucc < t₀ := hu'
      have hsa : t₀.succAbove u = ⟨u.val, Nat.lt_trans hu' t₀.isLt⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; ext; rfl
      simp only [hu', ↓reduceDIte, hgate, hsa]; ring
  have hsum_full :
      (∑ u : Fin (g + 1), a.mask (Fin.natAdd (n + 1) u) * w (Fin.natAdd (n + 1) u)) =
      ∑ u : Fin g, a.mask (Fin.natAdd (n + 1) (t₀.succAbove u)) * w (Fin.natAdd (n + 1) (t₀.succAbove u)) := by
    rw [Fin.sum_univ_succAbove _ t₀, hgt0, mul_zero, zero_add]
  rw [hsum_in, hsum_g1, hsum_full, hlast]
  ring

/-- Set the last input wire `Fin.last n` to `0` across an entire `MCProgram (n + 1) g`. -/
def MCProgram.killLastInput {n : ℕ} : ∀ {g : ℕ}, MCProgram (n + 1) g → MCProgram n g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate prev.killLastInput ⟨line.lhs.killLastInput, line.rhs.killLastInput⟩

lemma MCProgram.killLastInput_allWires {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram (n + 1) g) (x : Vec n) (u : Fin g),
      P.killLastInput.allWires x (Fin.natAdd n u) = P.allWires (Fin.snoc x 0) (Fin.natAdd (n + 1) u)
  | 0, .empty, _, u => Fin.elim0 u
  | g + 1, .gate prev line, x, u => by
      refine Fin.lastCases ?_ ?_ u
      · simp only [MCProgram.killLastInput, MCProgram.allWires]
        have h1 : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by ext; simp
        have h2 : Fin.natAdd (n + 1) (Fin.last g) = Fin.last ((n + 1) + g) := by ext; simp
        rw [h1, h2]
        refine (Fin.snoc_last _ _).trans ?_
        symm
        refine (Fin.snoc_last (α := fun _ => ZMod 2) _ _).trans ?_
        symm
        have hin : ∀ i : Fin n, prev.killLastInput.allWires x (Fin.castAdd g i) =
            prev.allWires (Fin.snoc x 0) (Fin.castAdd g i.castSucc) := fun i => by
          rw [prev.killLastInput.allWires_castAdd, prev.allWires_castAdd, Fin.snoc_castSucc]
        have hlast : prev.allWires (Fin.snoc x 0) (Fin.castAdd g (Fin.last n)) = 0 := by
          rw [prev.allWires_castAdd, Fin.snoc_last]
        have hL := line.lhs.killLastInput_eval (prev.allWires (Fin.snoc x 0)) (prev.killLastInput.allWires x)
          hin hlast (prev.killLastInput_allWires x)
        have hR := line.rhs.killLastInput_eval (prev.allWires (Fin.snoc x 0)) (prev.killLastInput.allWires x)
          hin hlast (prev.killLastInput_allWires x)
        rw [hL, hR]
      · intro v
        have hc1 : Fin.natAdd n v.castSucc = (Fin.natAdd n v).castSucc := by ext; simp
        have hc2 : Fin.natAdd (n + 1) v.castSucc = (Fin.natAdd (n + 1) v).castSucc := by ext; simp
        simp only [MCProgram.killLastInput]
        rw [hc1, hc2, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc]
        exact prev.killLastInput_allWires x v

/-- Simultaneously eliminate gate `t₀` and substitute `Fin.last n := r` on all gates `> t₀`. -/
def MCProgram.substLastAndDrop {n : ℕ} :
    ∀ {g : ℕ} (t₀ : Fin (g + 1)), MCAffine (n + t₀.val) → MCProgram (n + 1) (g + 1) → MCProgram n g
  | 0, _, _, .gate _ _ => .empty
  | _ + 1, t₀, r, .gate prev line =>
      Fin.lastCases
        (fun _ => prev.killLastInput)
        (fun u (r' : MCAffine (n + u.castSucc.val)) =>
          .gate (prev.substLastAndDrop u r') ⟨line.lhs.substLastAndDrop u r', line.rhs.substLastAndDrop u r'⟩)
        t₀ r

lemma MCProgram.substLastAndDrop_allWires {n : ℕ} :
    ∀ {g : ℕ} (t₀ : Fin (g + 1)) (r : MCAffine (n + t₀.val)) (P : MCProgram (n + 1) (g + 1))
      (x : Vec n) (z : ZMod 2),
      (∀ s : Fin (g + 1), s.val < t₀.val →
        P.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) s) =
        P.allWires (Fin.snoc x 0) (Fin.natAdd (n + 1) s)) →
      P.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) t₀) = 0 →
      z = r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
          ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
            P.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) →
      ∀ u : Fin g,
        (P.substLastAndDrop t₀ r).allWires x (Fin.natAdd n u) =
        P.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) (t₀.succAbove u))
  | 0, _, _, .gate _ _, _, _, _, _, _, u => Fin.elim0 u
  | g + 1, t₀, r, .gate prev line, x, z, hindep, hgt0, hz, u => by
      refine Fin.lastCases (motive := fun t₀ => ∀ (r : MCAffine (n + t₀.val)),
        (∀ s : Fin (g + 2), s.val < t₀.val →
          (MCProgram.gate prev line).allWires (Fin.snoc x z) (Fin.natAdd (n + 1) s) =
          (MCProgram.gate prev line).allWires (Fin.snoc x 0) (Fin.natAdd (n + 1) s)) →
        (MCProgram.gate prev line).allWires (Fin.snoc x z) (Fin.natAdd (n + 1) t₀) = 0 →
        z = r.const + (∑ i : Fin n, r.mask (Fin.castAdd t₀.val i) * x i) +
            ∑ j : Fin t₀.val, r.mask (Fin.natAdd n j) *
              (MCProgram.gate prev line).allWires (Fin.snoc x z)
                (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) →
        ∀ u : Fin (g + 1),
          ((MCProgram.gate prev line).substLastAndDrop t₀ r).allWires x (Fin.natAdd n u) =
          (MCProgram.gate prev line).allWires (Fin.snoc x z) (Fin.natAdd (n + 1) (t₀.succAbove u)))
        ?_ ?_ t₀ r hindep hgt0 hz u
      · intro r hindep _ _ u
        simp only [MCProgram.substLastAndDrop, Fin.lastCases_last, Fin.succAbove_last]
        rw [prev.killLastInput_allWires x u]
        have hc : Fin.natAdd (n + 1) u.castSucc = (Fin.natAdd (n + 1) u).castSucc := by ext; simp
        have hs := hindep u.castSucc u.isLt
        rw [hc, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc] at hs
        rw [hc, MCProgram.allWires_castSucc, hs]
      · intro t' r hindep hgt0 hz u
        simp only [MCProgram.substLastAndDrop, Fin.lastCases_castSucc]
        have hindep_prev : ∀ s : Fin (g + 1), s.val < t'.val →
            prev.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) s) =
            prev.allWires (Fin.snoc x 0) (Fin.natAdd (n + 1) s) := by
          intro s hs
          have h := hindep s.castSucc hs
          have hc : Fin.natAdd (n + 1) s.castSucc = (Fin.natAdd (n + 1) s).castSucc := by ext; simp
          rwa [hc, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc] at h
        have hgt0_prev : prev.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) t') = 0 := by
          have hc : Fin.natAdd (n + 1) t'.castSucc = (Fin.natAdd (n + 1) t').castSucc := by ext; simp
          rwa [hc, MCProgram.allWires_castSucc] at hgt0
        have hz_prev : z = r.const + (∑ i : Fin n, r.mask (Fin.castAdd t'.val i) * x i) +
            ∑ j : Fin t'.val, r.mask (Fin.natAdd n j) *
              prev.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩) := by
          refine hz.trans ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have hc : Fin.natAdd (n + 1) (⟨j.val, Nat.lt_trans j.isLt t'.castSucc.isLt⟩ : Fin (g + 2)) =
              (Fin.natAdd (n + 1) (⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩ : Fin (g + 1))).castSucc := by
            ext; simp
          rw [hc, MCProgram.allWires_castSucc]
        have ih := prev.substLastAndDrop_allWires t' r x z hindep_prev hgt0_prev hz_prev
        refine Fin.lastCases ?_ ?_ u
        · have h1 : Fin.natAdd n (Fin.last g) = Fin.last (n + g) := by ext; simp
          have h2 : Fin.natAdd (n + 1) (t'.castSucc.succAbove (Fin.last g)) = Fin.last ((n + 1) + (g + 1)) := by
            have hsa : t'.castSucc.succAbove (Fin.last g) = Fin.last (g + 1) := by
              rw [Fin.succAbove_of_le_castSucc]; · ext; simp
              · exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last t')
            rw [hsa]; ext; simp
          simp only [MCProgram.allWires]
          rw [h1, h2]
          refine (Fin.snoc_last _ _).trans ?_
          symm
          refine (Fin.snoc_last (α := fun _ => ZMod 2) _ _).trans ?_
          symm
          have hin : ∀ i : Fin n, (prev.substLastAndDrop t' r).allWires x (Fin.castAdd g i) =
              prev.allWires (Fin.snoc x z) (Fin.castAdd (g + 1) i.castSucc) := fun i => by
            rw [(prev.substLastAndDrop t' r).allWires_castAdd, prev.allWires_castAdd, Fin.snoc_castSucc]
          have hlast : prev.allWires (Fin.snoc x z) (Fin.castAdd (g + 1) (Fin.last n)) =
              r.const + (∑ i : Fin n, r.mask (Fin.castAdd t'.val i) *
                prev.allWires (Fin.snoc x z) (Fin.castAdd (g + 1) i.castSucc)) +
              ∑ j : Fin t'.val, r.mask (Fin.natAdd n j) *
                prev.allWires (Fin.snoc x z) (Fin.natAdd (n + 1) ⟨j.val, Nat.lt_trans j.isLt t'.isLt⟩) := by
            rw [prev.allWires_castAdd, Fin.snoc_last]
            refine hz_prev.trans ?_
            congr 1; congr 1
            refine Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd, Fin.snoc_castSucc]
          have hL := line.lhs.substLastAndDrop_eval t' r (prev.allWires (Fin.snoc x z))
            ((prev.substLastAndDrop t' r).allWires x) hin ih hgt0_prev hlast
          have hR := line.rhs.substLastAndDrop_eval t' r (prev.allWires (Fin.snoc x z))
            ((prev.substLastAndDrop t' r).allWires x) hin ih hgt0_prev hlast
          rw [hL, hR]
        · intro v
          have hc1 : Fin.natAdd n v.castSucc = (Fin.natAdd n v).castSucc := by ext; simp
          have hsa : t'.castSucc.succAbove v.castSucc = (t'.succAbove v).castSucc := by
            by_cases h : v.castSucc < t'
            · rw [Fin.succAbove_of_castSucc_lt _ _ h,
                Fin.succAbove_of_castSucc_lt _ _ (show v.castSucc.castSucc < t'.castSucc from h)]
            · push Not at h
              rw [Fin.succAbove_of_le_castSucc _ _ h,
                Fin.succAbove_of_le_castSucc _ _ (show t'.castSucc ≤ v.castSucc.castSucc from h)]
              rfl
          have hc2 : Fin.natAdd (n + 1) (t'.castSucc.succAbove v.castSucc) =
              (Fin.natAdd (n + 1) (t'.succAbove v)).castSucc := by rw [hsa]; ext; simp
          rw [hc1, hc2, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc]
          exact ih v

/-- Extract the exact `MCAffine ((n + 1) + t.val)` defining gate `t`'s left or right input! -/
def MCProgram.gateLhsAff {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (t : Fin g) → MCAffine (n + t.val)
  | 0, .empty, t => Fin.elim0 t
  | _ + 1, .gate prev line, t =>
      Fin.lastCases line.lhs (fun u => prev.gateLhsAff u) t

def MCProgram.gateRhsAff {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (t : Fin g) → MCAffine (n + t.val)
  | 0, .empty, t => Fin.elim0 t
  | _ + 1, .gate prev line, t =>
      Fin.lastCases line.rhs (fun u => prev.gateRhsAff u) t

lemma MCProgram.gateLhs_eq_aff {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g) (x : Vec n),
      P.gateLhs t x =
        (P.gateLhsAff t).const +
        (∑ i : Fin n, (P.gateLhsAff t).mask (Fin.castAdd t.val i) * x i) +
        ∑ j : Fin t.val, (P.gateLhsAff t).mask (Fin.natAdd n j) *
          P.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩)
  | 0, .empty, t, _ => Fin.elim0 t
  | g + 1, .gate prev line, t, x => by
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.gateLhs, MCProgram.gateLhsAff, Fin.lastCases_last, Fin.val_last,
          MCAffine.eval, Fin.sum_univ_add, add_assoc]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hc : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt (Fin.last g).isLt⟩ : Fin (g + 1)) =
              (Fin.natAdd n j).castSucc := by ext; simp
          rw [hc, MCProgram.allWires_castSucc]
      · intro u
        have ih := prev.gateLhs_eq_aff u x
        simp only [MCProgram.gateLhs, MCProgram.gateLhsAff, Fin.lastCases_castSucc, Fin.val_castSucc]
        refine ih.trans ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt u.castSucc.isLt⟩ : Fin (g + 1)) =
            (Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt u.isLt⟩ : Fin g)).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]

lemma MCProgram.gateRhs_eq_aff {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram n g) (t : Fin g) (x : Vec n),
      P.gateRhs t x =
        (P.gateRhsAff t).const +
        (∑ i : Fin n, (P.gateRhsAff t).mask (Fin.castAdd t.val i) * x i) +
        ∑ j : Fin t.val, (P.gateRhsAff t).mask (Fin.natAdd n j) *
          P.allWires x (Fin.natAdd n ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩)
  | 0, .empty, t, _ => Fin.elim0 t
  | g + 1, .gate prev line, t, x => by
      refine Fin.lastCases ?_ ?_ t
      · simp only [MCProgram.gateRhs, MCProgram.gateRhsAff, Fin.lastCases_last, Fin.val_last,
          MCAffine.eval, Fin.sum_univ_add, add_assoc]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ => by rw [prev.allWires_castAdd]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hc : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt (Fin.last g).isLt⟩ : Fin (g + 1)) =
              (Fin.natAdd n j).castSucc := by ext; simp
          rw [hc, MCProgram.allWires_castSucc]
      · intro u
        have ih := prev.gateRhs_eq_aff u x
        simp only [MCProgram.gateRhs, MCProgram.gateRhsAff, Fin.lastCases_castSucc, Fin.val_castSucc]
        refine ih.trans ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc : Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt u.castSucc.isLt⟩ : Fin (g + 1)) =
            (Fin.natAdd n (⟨j.val, Nat.lt_trans j.isLt u.isLt⟩ : Fin g)).castSucc := by ext; simp
        rw [hc, MCProgram.allWires_castSucc]

/-- Substitute a linear map on `Vec (n + (r + 1))` that fixes the first `n` coordinates `x` and applies
`z ↦ s₀.insertNth (z_last + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z'` on the last `r + 1` coordinates. -/
def zShearLin (n r : ℕ) (s₀ : Fin (r + 1)) (l : Vec (r + 1)) :
    Vec ((n + r) + 1) →ₗ[ZMod 2] Vec (n + (r + 1)) where
  toFun v :=
    let x : Vec n := fun i => v (Fin.castAdd r i).castSucc
    let z' : Vec r := fun u => v (Fin.natAdd n u).castSucc
    let zl : ZMod 2 := v (Fin.last (n + r))
    Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (zl + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z')
  map_add' v₁ v₂ := by
    ext i
    refine Fin.addCases (m := n) (n := r + 1) ?_ ?_ i
    · intro a; simp [Fin.append_left]
    · intro b
      simp only [Fin.append_right, Pi.add_apply]
      refine Fin.succAboveCases s₀ ?_ ?_ b
      · simp only [Fin.insertNth_apply_same, mul_add, Finset.sum_add_distrib]; ring
      · intro u; simp [Fin.insertNth_apply_succAbove]
  map_smul' c v := by
    ext i
    refine Fin.addCases (m := n) (n := r + 1) ?_ ?_ i
    · intro a; simp [Fin.append_left]
    · intro b
      simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      refine Fin.succAboveCases s₀ ?_ ?_ b
      · simp only [Fin.insertNth_apply_same]
        rw [mul_add, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun u _ => by ring
      · intro u; simp [Fin.insertNth_apply_succAbove]

/-- Helper: compose an `MCCircuit n m` with any linear map `A : Vec n' →ₗ Vec n` (zero shift!). -/
def MCCircuit.compLinear {n n' m : ℕ} (A : Vec n' →ₗ[ZMod 2] Vec n) (C : MCCircuit n m) : MCCircuit n' m :=
  C.substAffine 0 A

lemma MCCircuit.compLinear_computes {n n' m : ℕ} (A : Vec n' →ₗ[ZMod 2] Vec n)
    (C : MCCircuit n m) {F : Fin m → BFun n} (hC : C.computes F) :
    (C.compLinear A).computes (fun j y => F j (A y)) := by
  simpa [MCCircuit.compLinear] using C.substAffine_computes 0 A hC

/-- **Multi-Variable Linear-Subspace Gate-Elimination Theorem (`circuit_elim_subspace`):**
Suppose `F : Fin m → BFun (n + r)` is linear in the last `r` variables `z : Vec r`:
`F j (Fin.append x z) = F₀ j x + ∑ t : Fin r, z t * T j t x`,
and for every nonzero `v : Vec r`, some output `j₀` has non-constant directional derivative
`x ↦ ∑ t, v t * T j₀ t x`.
Then EVERY unrestricted circuit `C` computing `F` satisfies `r ≤ C.mcSize`, and there exist
`f : Vec n → Vec r` and an unrestricted circuit `C'` of size `C.mcSize - r` computing
`x ↦ F j (Fin.append x (f x))` (a possibly nonlinear graph restriction).
*(Generalizes the nonlinear variable-substitution step in Lemma 1 of Yuki Obuchi's `F2MM₂ = 7` proof
to multi-variable subspace elimination while retaining the substituted outputs.)* -/
theorem circuit_elim_subspace {n m : ℕ} :
    ∀ (r : ℕ) {F : Fin m → BFun (n + r)} (F₀ : Fin m → BFun n) (T : Fin m → Fin r → BFun n),
      (∀ (j : Fin m) (x : Vec n) (z : Vec r),
        F j (Fin.append x z) = F₀ j x + ∑ t : Fin r, z t * T j t x) →
      (∀ v : Vec r, v ≠ 0 → ∃ (j₀ : Fin m) (x₁ x₂ : Vec n),
        (∑ t : Fin r, v t * T j₀ t x₁) ≠ (∑ t : Fin r, v t * T j₀ t x₂)) →
      ∀ (C : MCCircuit (n + r) m), C.computes F →
        r ≤ C.mcSize ∧ ∃ (f : Vec n → Vec r) (C' : MCCircuit n m),
          C'.mcSize = C.mcSize - r ∧ C'.computes (fun j x => F j (Fin.append x (f x)))
  | 0, F, F₀, T, _, _, C, hC => by
      refine ⟨Nat.zero_le _, fun _ => Fin.elim0, C, by simp, fun x j => ?_⟩
      have happ : Fin.append x (Fin.elim0 : Vec 0) = x := by
        ext i
        have hi : i.val < n := i.isLt
        simp only [Fin.append, Fin.addCases, hi, ↓reduceDIte]
        congr 1
      dsimp only
      rw [happ]; exact hC x j
  | r + 1, F, F₀, T, hlin, hinj, C, hC => by
      classical
      rcases C with ⟨k, P, out⟩
      dsimp only at hC ⊢
      -- `dep t`: gate `t` depends on the last `r + 1` variables `z`!
      let dep : Fin k → Prop := fun t => ∃ (x : Vec n) (z : Vec (r + 1)),
        P.gateFun t (Fin.append x z) ≠ P.gateFun t (Fin.append x 0)
      have hex_dep : ∃ t : Fin k, dep t := by
        by_contra hall
        have hall' : ∀ (t : Fin k) (x : Vec n) (z : Vec (r + 1)),
            P.gateFun t (Fin.append x z) = P.gateFun t (Fin.append x 0) := by
          intro t x z; by_contra hne; exact hall ⟨t, x, z, hne⟩
        let e0 : Vec (r + 1) := Pi.single (0 : Fin (r + 1)) (1 : ZMod 2)
        have hv : e0 ≠ 0 := by
          intro h; have := congr_fun h 0; simp [e0] at this
        rcases hinj e0 hv with ⟨j₀, x₁, x₂, hne⟩
        apply hne
        have hdiff : ∀ x : Vec n,
            (∑ t : Fin (r + 1), e0 t * T j₀ t x) =
            (out j₀).mask (Fin.castAdd k (Fin.natAdd n 0)) := by
          intro x
          have h1 := hlin j₀ x e0
          have h0 := hlin j₀ x 0
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
          have hFdiff : F j₀ (Fin.append x e0) + F j₀ (Fin.append x 0) =
              ∑ t : Fin (r + 1), e0 t * T j₀ t x := by
            rw [h1, h0]
            calc F₀ j₀ x + (∑ t, e0 t * T j₀ t x) + F₀ j₀ x
                = (F₀ j₀ x + F₀ j₀ x) + ∑ t, e0 t * T j₀ t x := by ring
              _ = _ := by rw [zmod2_add_self, zero_add]
          rw [← hFdiff, ← hC (Fin.append x e0) j₀, ← hC (Fin.append x 0) j₀]
          simp only [MCCircuit.eval, MCAffine.eval]
          rw [Fin.sum_univ_add (a := n + (r + 1)) (b := k), Fin.sum_univ_add (a := n + (r + 1)) (b := k)]
          have hxin : ∀ (z : Vec (r + 1)),
              (∑ i : Fin (n + (r + 1)), (out j₀).mask (Fin.castAdd k i) *
                P.allWires (Fin.append x z) (Fin.castAdd k i)) =
              (∑ i : Fin n, (out j₀).mask (Fin.castAdd k (Fin.castAdd (r + 1) i)) * x i) +
              (∑ u : Fin (r + 1), (out j₀).mask (Fin.castAdd k (Fin.natAdd n u)) * z u) := by
            intro z
            rw [Fin.sum_univ_add (a := n) (b := r + 1)]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd, Fin.append_left]
            · refine Finset.sum_congr rfl fun u _ => by rw [P.allWires_castAdd, Fin.append_right]
          have hgeq : ∀ t : Fin k, P.allWires (Fin.append x e0) (Fin.natAdd (n + (r + 1)) t) =
              P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) t) := fun t => hall' t x e0
          have hze0 : (∑ u : Fin (r + 1), (out j₀).mask (Fin.castAdd k (Fin.natAdd n u)) * e0 u) =
              (out j₀).mask (Fin.castAdd k (Fin.natAdd n 0)) := by
            rw [Fin.sum_univ_succ]
            have h0 : e0 0 = 1 := by simp [e0]
            have hs : ∀ u : Fin r, e0 u.succ = 0 := fun u => by simp [e0]
            simp only [h0, hs, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
          have hz0 : (∑ u : Fin (r + 1), (out j₀).mask (Fin.castAdd k (Fin.natAdd n u)) * (0 : Vec (r + 1)) u) = 0 := by
            simp
          rw [hxin e0, hxin 0, hze0, hz0, add_zero]
          simp_rw [hgeq]
          have hz : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
          set S1 := ∑ i : Fin n, (out j₀).mask (Fin.castAdd k (Fin.castAdd (r + 1) i)) * x i
          set S2 := ∑ t : Fin k, (out j₀).mask (Fin.natAdd (n + (r + 1)) t) *
            P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) t)
          set c := (out j₀).const
          set d := (out j₀).mask (Fin.castAdd k (Fin.natAdd n 0))
          calc c + (S1 + d + S2) + (c + (S1 + S2)) = (c + c) + (S1 + S1) + (S2 + S2) + d := by ring
            _ = d := by rw [hz c, hz S1, hz S2]; ring
        rw [hdiff x₁, hdiff x₂]
      rcases hex_dep with ⟨t_any, ht_any⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := t_any.isLt; omega⟩
      -- Pick the LEAST gate t₀ depending on z!
      let P_nat : ℕ → Prop := fun idx => ∃ h : idx < k' + 1, dep ⟨idx, h⟩
      have hex_nat : ∃ idx, P_nat idx := ⟨t_any.val, t_any.isLt, ht_any⟩
      let idx₀ := Nat.find hex_nat
      have hspec := Nat.find_spec hex_nat
      let t₀ : Fin (k' + 1) := ⟨idx₀, hspec.1⟩
      have ht₀_dep : dep t₀ := hspec.2
      have hbefore : ∀ s : Fin (k' + 1), s.val < t₀.val →
          ∀ (x : Vec n) (z : Vec (r + 1)),
            P.allWires (Fin.append x z) (Fin.natAdd (n + (r + 1)) s) =
            P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) s) := by
        intro s hs x z
        by_contra hne
        exact Nat.find_min hex_nat hs ⟨s.isLt, x, z, hne⟩
      -- Some z-coordinate has mask = 1 in gateLhsAff t₀ or gateRhsAff t₀!
      have hmask_ex : ∃ (s₀ : Fin (r + 1)),
          (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s₀)) = 1 ∨
          (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s₀)) = 1 := by
        by_contra hall
        push Not at hall
        have hL0 : ∀ s : Fin (r + 1), (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s)) = 0 := by
          intro s; rcases zmod2_eq_zero_or_one _ with h | h; exact h; exact ((hall s).1 h).elim
        have hR0 : ∀ s : Fin (r + 1), (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s)) = 0 := by
          intro s; rcases zmod2_eq_zero_or_one _ with h | h; exact h; exact ((hall s).2 h).elim
        rcases ht₀_dep with ⟨x, z, hne⟩
        apply hne
        rw [P.gateFun_eq_mul, Pi.mul_apply, Pi.mul_apply,
          P.gateLhs_eq_aff t₀, P.gateLhs_eq_aff t₀, P.gateRhs_eq_aff t₀, P.gateRhs_eq_aff t₀]
        have hsumL : (∑ i : Fin (n + (r + 1)), (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x z i) =
            ∑ i : Fin (n + (r + 1)), (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x 0 i := by
          rw [Fin.sum_univ_add (a := n) (b := r + 1), Fin.sum_univ_add (a := n) (b := r + 1)]
          simp only [Fin.append_left, Fin.append_right, hL0, zero_mul, Finset.sum_const_zero, add_zero]
        have hsumR : (∑ i : Fin (n + (r + 1)), (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x z i) =
            ∑ i : Fin (n + (r + 1)), (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x 0 i := by
          rw [Fin.sum_univ_add (a := n) (b := r + 1), Fin.sum_univ_add (a := n) (b := r + 1)]
          simp only [Fin.append_left, Fin.append_right, hR0, zero_mul, Finset.sum_const_zero, add_zero]
        have hgeq : ∀ j : Fin t₀.val,
            P.allWires (Fin.append x z) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) =
            P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) :=
          fun j => hbefore ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩ j.isLt x z
        simp_rw [hsumL, hsumR, hgeq]
      rcases hmask_ex with ⟨s₀, hs₀⟩
      -- Extract the active affine wire `a` of gate `t₀`!
      obtain ⟨a, ha_s₀, ha_kill⟩ :
          ∃ a : MCAffine ((n + (r + 1)) + t₀.val),
            a.mask (Fin.castAdd t₀.val (Fin.natAdd n s₀)) = 1 ∧
            ∀ (x : Vec n) (z : Vec (r + 1)),
              (a.const + (∑ i : Fin (n + (r + 1)), a.mask (Fin.castAdd t₀.val i) * Fin.append x z i) +
                ∑ j : Fin t₀.val, a.mask (Fin.natAdd (n + (r + 1)) j) *
                  P.allWires (Fin.append x z) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) = 0) →
              P.allWires (Fin.append x z) (Fin.natAdd (n + (r + 1)) t₀) = 0 := by
        rcases hs₀ with hL | hR
        · refine ⟨P.gateLhsAff t₀, hL, fun x z hz => ?_⟩
          change P.gateFun t₀ (Fin.append x z) = 0
          rw [P.gateFun_eq_mul, Pi.mul_apply, P.gateLhs_eq_aff t₀, hz, zero_mul]
        · refine ⟨P.gateRhsAff t₀, hR, fun x z hz => ?_⟩
          change P.gateFun t₀ (Fin.append x z) = 0
          rw [P.gateFun_eq_mul, Pi.mul_apply, P.gateRhs_eq_aff t₀, hz, mul_zero]
      -- Let `l : Vec (r + 1)` be the z-coefficients of `a`, and shear by `A = zShearLin n r s₀ l`!
      let l : Vec (r + 1) := fun s => a.mask (Fin.castAdd t₀.val (Fin.natAdd n s))
      let A : Vec ((n + r) + 1) →ₗ[ZMod 2] Vec (n + (r + 1)) := zShearLin n r s₀ l
      let PA : MCProgram ((n + r) + 1) (k' + 1) := P.substAffine 0 A
      let outA : Fin m → MCAffine (((n + r) + 1) + (k' + 1)) := fun j => (out j).substAffine 0 A
      have hCA_comp : (⟨k' + 1, PA, outA⟩ : MCCircuit ((n + r) + 1) m).computes (fun j v => F j (A v)) := by
        simpa [PA, outA, MCCircuit.substAffine, zero_add] using MCCircuit.substAffine_computes 0 A ⟨k' + 1, P, out⟩ hC
      -- Key fact: A (snoc (append x z') zl) = append x (s₀.insertNth (zl + ∑ u, l (s₀.succAbove u) * z' u) z')!
      have hA_snoc : ∀ (x : Vec n) (z' : Vec r) (zl : ZMod 2),
          A (Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl) =
          Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (zl + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z') := by
        intro x z' zl
        dsimp only [A, zShearLin, LinearMap.coe_mk, AddHom.coe_mk]
        have hx : (fun i : Fin n => Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl (Fin.castAdd r i).castSucc) = x := by
          ext i; rw [Fin.snoc_castSucc, Fin.append_left]
        have hz' : (fun u : Fin r => Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl (Fin.natAdd n u).castSucc) = z' := by
          ext u; rw [Fin.snoc_castSucc, Fin.append_right]
        have hzl : Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl (Fin.last (n + r)) = zl := Fin.snoc_last _ _
        rw [hx, hz', hzl]
        simp_rw [Fin.snoc_castSucc, Fin.append_right]
      -- Build `r_aff : MCAffine ((n + r) + t₀.val)` that ONLY uses `x` and earlier gates `< t₀` (ZERO z' terms!)!
      let r_aff : MCAffine ((n + r) + t₀.val) :=
        ⟨a.const, Fin.addCases
          (Fin.addCases (fun i : Fin n => a.mask (Fin.castAdd t₀.val (Fin.castAdd (r + 1) i)))
            (fun _ : Fin r => (0 : ZMod 2)))
          (fun j : Fin t₀.val => a.mask (Fin.natAdd (n + (r + 1)) j))⟩
      -- Define `p₁ : BFun n` (ONLY depends on `x`!!):
      let p₁ : BFun n := fun x =>
        a.const + (∑ i : Fin n, a.mask (Fin.castAdd t₀.val (Fin.castAdd (r + 1) i)) * x i) +
        ∑ j : Fin t₀.val, a.mask (Fin.natAdd (n + (r + 1)) j) *
          P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩)
      -- Verify the 3 hypotheses of `PA.substLastAndDrop_allWires` at `y = Fin.append x z'`, `zl = p₁ x`!
      have hPA_gate : ∀ (v : Vec ((n + r) + 1)) (s : Fin (k' + 1)),
          PA.allWires v (Fin.natAdd ((n + r) + 1) s) = P.allWires (A v) (Fin.natAdd (n + (r + 1)) s) := by
        intro v s
        simpa [PA] using P.substAffine_allWires_gate 0 A v s
      have hPA_before : ∀ (x : Vec n) (z' : Vec r) (zl : ZMod 2) (s : Fin (k' + 1)), s.val < t₀.val →
          PA.allWires (Fin.snoc (Fin.append x z') zl) (Fin.natAdd ((n + r) + 1) s) =
          P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) s) := by
        intro x z' zl s hs
        rw [hPA_gate, hA_snoc, hbefore s hs x]
      have hPA_indep : ∀ (x : Vec n) (z' : Vec r) (s : Fin (k' + 1)), s.val < t₀.val →
          PA.allWires (Fin.snoc (Fin.append x z') (p₁ x)) (Fin.natAdd ((n + r) + 1) s) =
          PA.allWires (Fin.snoc (Fin.append x z') 0) (Fin.natAdd ((n + r) + 1) s) := by
        intro x z' s hs
        rw [hPA_before x z' (p₁ x) s hs, hPA_before x z' 0 s hs]
      have hPA_hz : ∀ (x : Vec n) (z' : Vec r),
          p₁ x = r_aff.const + (∑ i : Fin (n + r), r_aff.mask (Fin.castAdd t₀.val i) * Fin.append x z' i) +
            ∑ j : Fin t₀.val, r_aff.mask (Fin.natAdd (n + r) j) *
              PA.allWires (Fin.snoc (Fin.append x z') (p₁ x))
                (Fin.natAdd ((n + r) + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
        intro x z'
        simp only [r_aff, p₁, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
          Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hPA_before x z' (p₁ x) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩ j.isLt]
      have hPA_gt0 : ∀ (x : Vec n) (z' : Vec r),
          PA.allWires (Fin.snoc (Fin.append x z') (p₁ x)) (Fin.natAdd ((n + r) + 1) t₀) = 0 := by
        intro x z'
        rw [hPA_gate, hA_snoc]
        refine ha_kill x (s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z') ?_
        rw [Fin.sum_univ_add (a := n) (b := r + 1)]
        simp only [Fin.append_left, Fin.append_right]
        have hzsum : (∑ s : Fin (r + 1), a.mask (Fin.castAdd t₀.val (Fin.natAdd n s)) *
            s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z' s) = p₁ x := by
          rw [Fin.sum_univ_succAbove _ s₀]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ha_s₀, one_mul]
          change (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) +
            ∑ u : Fin r, l (s₀.succAbove u) * z' u = p₁ x
          rw [add_assoc, zmod2_add_self, add_zero]
        rw [hzsum]
        have hg_eq : ∀ j : Fin t₀.val,
            P.allWires (Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z'))
              (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) =
            P.allWires (Fin.append x 0)
              (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) :=
          fun j => hbefore ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩ j.isLt x _
        simp_rw [hg_eq]
        calc a.const + ((∑ i : Fin n, a.mask (Fin.castAdd t₀.val (Fin.castAdd (r + 1) i)) * x i) + p₁ x) +
              (∑ j : Fin t₀.val, a.mask (Fin.natAdd (n + (r + 1)) j) *
                P.allWires (Fin.append x 0) (Fin.natAdd (n + (r + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩))
            = p₁ x + p₁ x := by dsimp only [p₁]; ring
          _ = 0 := zmod2_add_self _
      -- Build the `k'`-gate circuit `C₁ : MCCircuit (n + r) m`!
      let C₁ : MCCircuit (n + r) m :=
        ⟨k', PA.substLastAndDrop t₀ r_aff, fun j => (outA j).substLastAndDrop t₀ r_aff⟩
      let F₁ : Fin m → BFun (n + r) := fun j y =>
        let x : Vec n := fun i => y (Fin.castAdd r i)
        let z' : Vec r := fun u => y (Fin.natAdd n u)
        F j (Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z'))
      have hC₁_comp : C₁.computes F₁ := by
        intro y j
        let x : Vec n := fun i => y (Fin.castAdd r i)
        let z' : Vec r := fun u => y (Fin.natAdd n u)
        have hy : y = Fin.append x z' := by
          ext i; refine Fin.addCases (m := n) (n := r) ?_ ?_ i
          · intro a; simp [x, Fin.append_left]
          · intro b; simp [z', Fin.append_right]
        change C₁.eval y j = F j (Fin.append x (s₀.insertNth (α := fun _ => ZMod 2)
          (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u) z'))
        have hCA_pt := hCA_comp (Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') (p₁ x)) j
        dsimp only at hCA_pt
        rw [← hA_snoc x z' (p₁ x), ← hCA_pt]
        dsimp only [C₁, MCCircuit.eval]
        rw [hy]
        refine (outA j).substLastAndDrop_eval t₀ r_aff
          (PA.allWires (Fin.snoc (Fin.append x z') (p₁ x)))
          ((PA.substLastAndDrop t₀ r_aff).allWires (Fin.append x z'))
          (fun i => by rw [(PA.substLastAndDrop t₀ r_aff).allWires_castAdd, PA.allWires_castAdd, Fin.snoc_castSucc])
          (PA.substLastAndDrop_allWires t₀ r_aff (Fin.append x z') (p₁ x)
            (hPA_indep x z') (hPA_gt0 x z') (hPA_hz x z'))
          (hPA_gt0 x z') ?_
        rw [PA.allWires_castAdd, Fin.snoc_last]
        refine (hPA_hz x z').trans ?_
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [PA.allWires_castAdd, Fin.snoc_castSucc]
      -- Verify `F₁` is STILL linear in `z' : Vec r` with injective non-constant derivative map `T₁`!
      let F₀' : Fin m → BFun n := fun j x => F₀ j x + p₁ x * T j s₀ x
      let T' : Fin m → Fin r → BFun n := fun j u x =>
        T j (s₀.succAbove u) x + l (s₀.succAbove u) * T j s₀ x
      have hlin' : ∀ (j : Fin m) (x : Vec n) (z' : Vec r),
          F₁ j (Fin.append x z') = F₀' j x + ∑ u : Fin r, z' u * T' j u x := by
        intro j x z'
        dsimp only [F₁, F₀', T']
        simp_rw [Fin.append_left, Fin.append_right]
        rw [hlin, Fin.sum_univ_succAbove _ s₀]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [add_mul, Finset.sum_mul]
        have hcomb : (∑ u : Fin r, l (s₀.succAbove u) * z' u * T j s₀ x) +
            (∑ u : Fin r, z' u * T j (s₀.succAbove u) x) =
            ∑ u : Fin r, z' u * (T j (s₀.succAbove u) x + l (s₀.succAbove u) * T j s₀ x) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => by ring
        calc F₀ j x + ((p₁ x * T j s₀ x + ∑ u : Fin r, l (s₀.succAbove u) * z' u * T j s₀ x) +
              ∑ u : Fin r, z' u * T j (s₀.succAbove u) x)
            = (F₀ j x + p₁ x * T j s₀ x) +
              ((∑ u : Fin r, l (s₀.succAbove u) * z' u * T j s₀ x) +
               ∑ u : Fin r, z' u * T j (s₀.succAbove u) x) := by ring
          _ = _ := by rw [hcomb]
      have hinj' : ∀ v' : Vec r, v' ≠ 0 → ∃ (j₀ : Fin m) (x₁ x₂ : Vec n),
          (∑ u : Fin r, v' u * T' j₀ u x₁) ≠ (∑ u : Fin r, v' u * T' j₀ u x₂) := by
        intro v' hv'
        let v : Vec (r + 1) := s₀.insertNth (∑ u : Fin r, l (s₀.succAbove u) * v' u) v'
        have hv : v ≠ 0 := by
          intro h0; apply hv'; ext u
          have := congr_fun h0 (s₀.succAbove u)
          simpa [v, Fin.insertNth_apply_succAbove] using this
        rcases hinj v hv with ⟨j₀, x₁, x₂, hne⟩
        refine ⟨j₀, x₁, x₂, ?_⟩
        have hrew : ∀ x : Vec n, (∑ u : Fin r, v' u * T' j₀ u x) = ∑ t : Fin (r + 1), v t * T j₀ t x := by
          intro x
          rw [Fin.sum_univ_succAbove _ s₀]
          simp only [v, T', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.sum_mul,
            mul_add, Finset.sum_add_distrib]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun u _ => by ring
        rwa [hrew x₁, hrew x₂]
      -- Apply induction hypothesis to `C₁` (size `k'`)!
      rcases circuit_elim_subspace r F₀' T' hlin' hinj' C₁ hC₁_comp with ⟨hr_le, f', C', hC'sz, hC'comp⟩
      dsimp only [C₁] at hr_le hC'sz
      refine ⟨by omega,
        fun x => s₀.insertNth (p₁ x + ∑ u : Fin r, l (s₀.succAbove u) * f' x u) (f' x),
        C', by omega, fun x j => ?_⟩
      have hcomp := hC'comp x j
      dsimp only [F₁] at hcomp
      have hx : (fun i : Fin n => Fin.append x (f' x) (Fin.castAdd r i)) = x := by ext i; simp [Fin.append_left]
      have hz' : (fun u : Fin r => Fin.append x (f' x) (Fin.natAdd n u)) = f' x := by ext u; simp [Fin.append_right]
      simpa [hx, hz'] using hcomp

/-! ## Section 2: Translation/Basis Invariance of `MC` for Quadratic Maps, Output-Independence Bound, and All `a₁`-Orbits (`MC ≥ 7`) + `a₁ ∩ a₃` Subspaces (`MC ≥ 6`) -/

/-- Add an affine function `c + u · x` to an `MCAffine (n + g)` output wire. -/
def MCAffine.addInputAff {n g : ℕ} (a : MCAffine (n + g)) (c : ZMod 2) (u : Vec n) : MCAffine (n + g) where
  const := a.const + c
  mask idx := Fin.addCases
    (fun i : Fin n => a.mask (Fin.castAdd g i) + u i)
    (fun t : Fin g => a.mask (Fin.natAdd n t))
    idx

lemma MCAffine.addInputAff_eval {n g : ℕ} (a : MCAffine (n + g)) (c : ZMod 2) (u : Vec n)
    (P : MCProgram n g) (x : Vec n) :
    (a.addInputAff c u).eval (P.allWires x) = a.eval (P.allWires x) + (c + dotProduct u x) := by
  simp only [MCAffine.eval, MCAffine.addInputAff, dotProduct]
  rw [Fin.sum_univ_add (a := n) (b := g), Fin.sum_univ_add (a := n) (b := g)]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have h1 : (∑ i : Fin n, (a.mask (Fin.castAdd g i) + u i) * P.allWires x (Fin.castAdd g i)) =
      (∑ i : Fin n, a.mask (Fin.castAdd g i) * P.allWires x (Fin.castAdd g i)) +
      ∑ i : Fin n, u i * x i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd]; ring
  rw [h1]; ring

/-- Adding affine functions to the outputs of a circuit preserves `mcSize`! -/
lemma circuit_add_affine_outputs {n m : ℕ} {F G : Fin m → BFun n}
    (hG : ∀ j, IsAffine (G j)) (C : MCCircuit n m) (hC : C.computes F) :
    ∃ C' : MCCircuit n m, C'.mcSize = C.mcSize ∧ C'.computes (fun j x => F j x + G j x) := by
  classical
  choose c u hcu using hG
  refine ⟨⟨C.mcSize, C.program, fun j => (C.outputs j).addInputAff (c j) (u j)⟩, rfl, fun x j => ?_⟩
  change ((C.outputs j).addInputAff (c j) (u j)).eval (C.program.allWires x) = F j x + G j x
  rw [MCAffine.addInputAff_eval, ← hcu j x, ← hC x j]; rfl

/-- **Translation Invariance of Unrestricted `MC` for Quadratic Maps:**
For any quadratic map `F`, any shift `x₀`, and any linear map `ι`, a circuit computing `F(x₀ + ι y)`
yields a circuit of the EXACT SAME `mcSize` computing `F(ι y)`! -/
lemma circuit_drop_shift_of_isQuad {n n' m : ℕ} {F : Fin m → BFun n'}
    (hF : ∀ j, IsQuad (F j)) (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n')
    (C : MCCircuit n m) (hC : C.computes (fun j y => F j (x₀ + ι y))) :
    ∃ C' : MCCircuit n m, C'.mcSize = C.mcSize ∧ C'.computes (fun j y => F j (ι y)) := by
  let G : Fin m → BFun n := fun j y => F j x₀ + F j 0 + polarForm (F j) x₀ (ι y)
  have hG : ∀ j, IsAffine (G j) := by
    intro j
    refine ⟨F j x₀ + F j 0, fun i => dotProduct ((polarMat (F j)).mulVec x₀) (ι (Pi.single i 1)), fun y => ?_⟩
    dsimp only [G]
    rw [polarForm_symm, polarForm_eq_dotProduct_polarMat (hF j), dotProduct_comm]
    congr 1
    conv_lhs => rw [vec_eq_sum_single y]
    rw [map_sum]
    simp_rw [map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => by ring
  rcases circuit_add_affine_outputs hG C hC with ⟨C', hsz, hcomp⟩
  refine ⟨C', hsz, fun y j => ?_⟩
  rw [hcomp y j]
  dsimp only [G, polarForm]
  have hz : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
  calc F j (x₀ + ι y) + (F j x₀ + F j 0 + (F j (x₀ + ι y) + F j x₀ + F j (ι y) + F j 0))
      = (F j (x₀ + ι y) + F j (x₀ + ι y)) + (F j x₀ + F j x₀) + (F j 0 + F j 0) + F j (ι y) := by ring
    _ = F j (ι y) := by rw [hz (F j (x₀ + ι y)), hz (F j x₀), hz (F j 0)]; ring

/-- If `range ι₂ ≤ range ι₁`, we can pull back any circuit for `F ∘ ι₁` to one of the SAME size for `F ∘ ι₂`. -/
lemma circuit_change_embedding {n₁ n₂ n' m : ℕ} {F : Fin m → BFun n'}
    (ι₁ : Vec n₁ →ₗ[ZMod 2] Vec n') (ι₂ : Vec n₂ →ₗ[ZMod 2] Vec n')
    (hle : LinearMap.range ι₂ ≤ LinearMap.range ι₁)
    (C : MCCircuit n₁ m) (hC : C.computes (fun j y => F j (ι₁ y))) :
    ∃ C' : MCCircuit n₂ m, C'.mcSize = C.mcSize ∧ C'.computes (fun j y => F j (ι₂ y)) := by
  classical
  have hpre : ∀ i : Fin n₂, ∃ v : Vec n₁, ι₁ v = ι₂ (Pi.single i 1) := fun i =>
    hle ⟨Pi.single i 1, rfl⟩
  choose v hv using hpre
  let A : Vec n₂ →ₗ[ZMod 2] Vec n₁ :=
    { toFun := fun y => ∑ i : Fin n₂, y i • v i
      map_add' := fun y₁ y₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hιA : ∀ y : Vec n₂, ι₁ (A y) = ι₂ y := by
    intro y
    conv_rhs => rw [vec_eq_sum_single y]
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hv]
  refine ⟨C.compLinear A, rfl, fun y j => ?_⟩
  rw [C.compLinear_computes A hC y j]
  dsimp only
  rw [hιA y]

/-- Any two injective linear maps `Vec n →ₗ Vec (n + 1)` orthogonal to the same nonzero `w` have equal range! -/
lemma range_eq_of_injective_orth {n : ℕ} {w : Vec (n + 1)} (hw : w ≠ 0)
    (ι₁ ι₂ : Vec n →ₗ[ZMod 2] Vec (n + 1))
    (h1 : Function.Injective ι₁) (h2 : Function.Injective ι₂)
    (ho1 : ∀ y, dotProduct w (ι₁ y) = 0) (ho2 : ∀ y, dotProduct w (ι₂ y) = 0) :
    LinearMap.range ι₁ = LinearMap.range ι₂ := by
  let φ : Vec (n + 1) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => dotProduct w x
      map_add' := dotProduct_add w
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hsurj : Function.Surjective φ := by
    have hex : ∃ i₀ : Fin (n + 1), w i₀ = 1 := by
      by_contra h; push Not at h; apply hw; ext i
      rcases zmod2_eq_zero_or_one (w i) with h0 | h1; exact h0; exact (h i h1).elim
    rcases hex with ⟨i₀, hi₀⟩
    intro c; refine ⟨c • Pi.single i₀ 1, ?_⟩
    simp [φ, dotProduct_single, hi₀]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = n := by
    have h1' := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi (ZMod 2), Fintype.card_fin] at h1'
    omega
  have hle1 : LinearMap.range ι₁ ≤ LinearMap.ker φ := by rintro _ ⟨y, rfl⟩; exact ho1 y
  have hle2 : LinearMap.range ι₂ ≤ LinearMap.ker φ := by rintro _ ⟨y, rfl⟩; exact ho2 y
  have hr1 : Module.finrank (ZMod 2) (LinearMap.range ι₁) = n := by
    rw [LinearMap.finrank_range_of_inj h1, Module.finrank_pi (ZMod 2), Fintype.card_fin]
  have hr2 : Module.finrank (ZMod 2) (LinearMap.range ι₂) = n := by
    rw [LinearMap.finrank_range_of_inj h2, Module.finrank_pi (ZMod 2), Fintype.card_fin]
  have heq1 : LinearMap.range ι₁ = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle1 (by omega)
  have heq2 : LinearMap.range ι₂ = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle2 (by omega)
  rw [heq1, heq2]

/-- **Output Independence Lower Bound (`mcSize_ge_of_indep_mod_affine`):**
If the `m` outputs of `F : Fin m → BFun n` are linearly independent modulo affine functions
(`IsAffine (∑ j, c j • F j) → c = 0`), then EVERY unrestricted circuit computing `F` has `m ≤ C.mcSize`! -/
theorem mcSize_ge_of_indep_mod_affine {n m : ℕ} {F : Fin m → BFun n}
    (hindep : ∀ c : Fin m → ZMod 2, IsAffine (∑ j : Fin m, c j • F j) → c = 0)
    (C : MCCircuit n m) (hC : C.computes F) : m ≤ C.mcSize := by
  classical
  let π := (affineSubmodule n).mkQ
  have hli : LinearIndependent (ZMod 2) (fun j : Fin m => π (F j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : π (∑ j : Fin m, c j • F j) = 0 := by
      rw [map_sum]; simp_rw [map_smul]; exact hc
    have hmem : (∑ j : Fin m, c j • F j) ∈ affineSubmodule n := (Submodule.Quotient.mk_eq_zero _).mp hc'
    have hc0 := hindep c hmem
    intro j; exact congr_fun hc0 j
  have hsub : Submodule.span (ZMod 2) (Set.range fun j : Fin m => π (F j)) ≤
      Submodule.span (ZMod 2) (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hFj : F j ∈ wireSpan C.program C.mcSize := by
      have heq : F j = fun x => (C.outputs j).eval (C.program.allWires x) := funext fun x => (hC x j).symm
      rw [heq]; exact affine_eval_mem_wireSpan C.program (C.outputs j)
    rw [wireSpan, Submodule.mem_sup] at hFj
    rcases hFj with ⟨f_aff, hf_aff, f_g, hf_g, hsum⟩
    have hf0 : π f_aff = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hf_aff
    dsimp only
    rw [← hsum, map_add, hf0, zero_add]
    have hset : {f : BFun n | ∃ i : Fin C.mcSize, i.val < C.mcSize ∧ f = C.program.gateFun i} =
        Set.range (fun t : Fin C.mcSize => C.program.gateFun t) := by
      ext f; simp [eq_comm]
    rw [hset] at hf_g
    have hmap : π f_g ∈ Submodule.map π (Submodule.span (ZMod 2) (Set.range C.program.gateFun)) :=
      Submodule.mem_map_of_mem hf_g
    rwa [Submodule.map_span, ← Set.range_comp] at hmap
  have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun j : Fin m => π (F j))) = m := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h2 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t))) ≤ C.mcSize := by
    calc Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t)))
        ≤ (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t)).toFinset.card :=
          finrank_span_le_card _
      _ = Fintype.card (Set.range fun t : Fin C.mcSize => π (C.program.gateFun t)) :=
          Set.toFinset_card _
      _ ≤ Fintype.card (Fin C.mcSize) := Fintype.card_range_le _
      _ = C.mcSize := Fintype.card_fin _
  have h3 := Submodule.finrank_mono hsub
  omega

/-! ## Pfaffian Rank-4 Certifier & Rank-2 Helpers -/

/-- 4×4 Pfaffian of an alternating matrix `M` over `𝔽₂` on indices `(i₀, i₁, i₂, i₃)`. -/
def pf4 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (i₀ i₁ i₂ i₃ : Fin n) : ZMod 2 :=
  M i₀ i₁ * M i₂ i₃ + M i₀ i₂ * M i₁ i₃ + M i₀ i₃ * M i₁ i₂

lemma pf4_mat_inv (s01 s02 s03 s12 s13 s23 : ZMod 2)
    (hpf : s01 * s23 + s02 * s13 + s03 * s12 = 1) :
    Matrix.of ![![0, s23, s13, s12], ![s23, 0, s03, s02], ![s13, s03, 0, s01], ![s12, s02, s01, 0]] *
    Matrix.of ![![0, s01, s02, s03], ![s01, 0, s12, s13], ![s02, s12, 0, s23], ![s03, s13, s23, 0]] =
    (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  revert s01 s02 s03 s12 s13 s23 hpf; decide

/-- **Pfaffian Rank-4 Certifier (`pf4_eq_one_imp_rank_ge_4`):**
For ANY alternating matrix `M` over `𝔽₂` (`M i i = 0`, `M i j = M j i`), if some 4×4
principal Pfaffian equals `1`, then `4 ≤ M.rank`! -/
theorem pf4_eq_one_imp_rank_ge_4 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdiag : ∀ i, M i i = 0) (hsym : ∀ i j, M i j = M j i)
    (i₀ i₁ i₂ i₃ : Fin n) (hpf : pf4 M i₀ i₁ i₂ i₃ = 1) : 4 ≤ M.rank := by
  let idx : Fin 4 → Fin n := ![i₀, i₁, i₂, i₃]
  let S : Matrix (Fin 4) (Fin 4) (ZMod 2) := fun r c => M (idx r) (idx c)
  let T : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    Matrix.of ![![0, S 2 3, S 1 3, S 1 2], ![S 2 3, 0, S 0 3, S 0 2],
      ![S 1 3, S 0 3, 0, S 0 1], ![S 1 2, S 0 2, S 0 1, 0]]
  have hSeq : S = Matrix.of ![![0, S 0 1, S 0 2, S 0 3], ![S 0 1, 0, S 1 2, S 1 3],
      ![S 0 2, S 1 2, 0, S 2 3], ![S 0 3, S 1 3, S 2 3, 0]] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      first | exact hdiag _ | rfl | exact hsym _ _
  have hTS : T * S = 1 := by
    rw [hSeq]; exact pf4_mat_inv (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) hpf
  have hli : LinearIndependent (ZMod 2)
      (fun k : Fin 4 => (⟨M.mulVec (Pi.single (idx k) 1),
        LinearMap.mem_range_self M.mulVecLin _⟩ : LinearMap.range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvec : (∑ k : Fin 4, c k • M.mulVec (Pi.single (idx k) 1)) = 0 := by
      have h := congr_arg Subtype.val hc
      simpa using h
    have hSc : S.mulVec c = 0 := by
      ext r
      have hr := congr_fun hvec (idx r)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hr
      simpa [S, Matrix.mulVec, dotProduct, mul_comm] using hr
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)).mulVec c := (Matrix.one_mulVec c).symm
        _ = (T * S).mulVec c := by rw [hTS]
        _ = T.mulVec (S.mulVec c) := by rw [Matrix.mulVec_mulVec]
        _ = T.mulVec 0 := by rw [hSc]
        _ = 0 := Matrix.mulVec_zero T
    intro k; exact congr_fun hc0 k
  have hcard := hli.fintype_card_le_finrank
  simpa [Matrix.rank, Fintype.card_fin] using hcard

lemma wedgeMat_rank_le_two {n : ℕ} (u v : Vec n) : (wedgeMat u v).rank ≤ 2 := by
  have hle : LinearMap.range (wedgeMat u v).mulVecLin ≤ Submodule.span (ZMod 2) ({u, v} : Set (Vec n)) := by
    rintro _ ⟨x, rfl⟩
    have hmv : (wedgeMat u v).mulVec x = (dotProduct v x) • u + (dotProduct u x) • v := by
      ext a
      simp only [Matrix.mulVec, dotProduct, wedgeMat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_; ring
    change (wedgeMat u v).mulVec x ∈ Submodule.span (ZMod 2) {u, v}
    rw [hmv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert u {v})))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))))
  calc (wedgeMat u v).rank
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set (Vec n))) :=
        Submodule.finrank_mono hle
    _ ≤ ({u, v} : Finset (Vec n)).card := by
        simpa [Set.toFinset_insert, Set.toFinset_singleton] using
          finrank_span_le_card (R := ZMod 2) ({u, v} : Set (Vec n))
    _ ≤ 2 := Finset.card_le_two

lemma quadRank_aff_mul_le_two {n : ℕ} {f g : BFun n} (hf : IsAffine f) (hg : IsAffine g) :
    quadRank (f * g) ≤ 2 := by
  rcases hf with ⟨c₁, u₁, hf'⟩
  rcases hg with ⟨c₂, u₂, hg'⟩
  have hfg : f * g = fun x => (c₁ + u₁ ⬝ᵥ x) * (c₂ + u₂ ⬝ᵥ x) := by
    ext x; simp [Pi.mul_apply, hf' x, hg' x]
  rw [quadRank, hfg, polarMat_aff_mul]
  exact wedgeMat_rank_le_two u₁ u₂

lemma quadRank_add_affine {n : ℕ} (f d : BFun n) (hd : IsAffine d) :
    quadRank (f + d) = quadRank f := by
  have hd0 : polarMat d = 0 := ((isAffine_iff_isQuad_polarMat_zero d).mp hd).2
  simp [quadRank, polarMat_add, hd0]

/-! ## Section 1: Target A (`det₃` & Hyperplane Orbits) — Definitions, Upper Bounds & `GL₃(𝔽₂) × GL₃(𝔽₂)` Symmetry -/

/-- Rank-3 hyperplane slice `a + e + i = 1` (`i = a + e + 1`) on `Vec 8`
(`![a, b, c, d, e, f, g, h]`). -/
def det3_rk3_tr1 : BFun 8 := fun x =>
  x 0 * (x 4 * (x 0 + x 4 + 1) + x 5 * x 7) +
  x 1 * (x 3 * (x 0 + x 4 + 1) + x 5 * x 6) +
  x 2 * (x 3 * x 7 + x 4 * x 6)

/-- Helper to build an `MCAffine k` from a constant and list of wire indices. -/
def mkAff {k : ℕ} (c : ZMod 2) (l : List (Fin k)) : MCAffine k where
  const := c
  mask i := if i ∈ l then 1 else 0

lemma two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := by decide

/-- O(1) wire-sum helper: `mkAff` with a `Nodup` list evaluates to `c + ∑ i ∈ l, v i` (zero exponential blowup!). -/
lemma mkAff_eval_nodup {k : ℕ} (c : ZMod 2) (l : List (Fin k)) (hl : l.Nodup) (v : Fin k → ZMod 2) :
    (mkAff c l).eval v = c + (l.map v).sum := by
  simp only [MCAffine.eval, mkAff]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i ∈ l)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∉ l),
      (if i ∈ l then (1 : ZMod 2) else 0) * v i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter] at hi; simp [hi.2]
  rw [h0, add_zero]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∈ l),
      (if i ∈ l then (1 : ZMod 2) else 0) * v i =
      ∑ i ∈ l.toFinset, v i := by
    have hfilt : Finset.univ.filter (fun i : Fin k => i ∈ l) = l.toFinset := by ext i; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.mem_toFinset] at hi; simp [hi]
  rw [h1, List.sum_toFinset _ hl]

lemma allWires_gate_castSucc {n g : ℕ} (P : MCProgram n g) (line : MCGate n g) (x : Vec n)
    (i : Fin (n + g)) :
    (MCProgram.gate P line).allWires x i.castSucc = P.allWires x i := by
  simp [MCProgram.allWires, Fin.snoc_castSucc]

lemma allWires_gate_last {n g : ℕ} (P : MCProgram n g) (line : MCGate n g) (x : Vec n) :
    (MCProgram.gate P line).allWires x (Fin.last (n + g)) =
      line.lhs.eval (P.allWires x) * line.rhs.eval (P.allWires x) := by
  simp [MCProgram.allWires, Fin.snoc_last]

lemma allWires_gate_ofNat {n g : ℕ} (P : MCProgram n g) (line : MCGate n g) (x : Vec n)
    (m : ℕ) [NeZero (n + g + 1)] [NeZero (n + g)] (hm : m < n + g) :
    (MCProgram.gate P line).allWires x (OfNat.ofNat m) = P.allWires x (OfNat.ofNat m) := by
  have h1 : (OfNat.ofNat m : Fin (n + g + 1)) = (OfNat.ofNat m : Fin (n + g)).castSucc := by
    apply Fin.ext
    change m % (n + g + 1) = m % (n + g)
    rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : m < n + g + 1)]
  rw [h1, allWires_gate_castSucc]

namespace Internal

/-- **Upper Bound (`MC(det₃) ≤ 8`):** Explicit 8-AND circuit for `det₃` via 5-AND `Cross₃`
on rows 2–3 plus 3 cofactor multiplications. -/
theorem mc_det3_le_8 :
    ∃ C : MCCircuit 9 1, C.mcSize = 8 ∧ C.computes (fun _ => det3) := by
  let p0 : MCProgram 9 0 := .empty
  let p1 : MCProgram 9 1 := .gate p0 ⟨mkAff 0 [3], mkAff 0 [7]⟩
  let p2 : MCProgram 9 2 := .gate p1 ⟨mkAff 0 [4], mkAff 0 [6]⟩
  let p3 : MCProgram 9 3 := .gate p2 ⟨mkAff 0 [5], mkAff 0 [6, 7, 8]⟩
  let p4 : MCProgram 9 4 := .gate p3 ⟨mkAff 0 [3, 4, 5], mkAff 0 [8]⟩
  let p5 : MCProgram 9 5 := .gate p4 ⟨mkAff 0 [3, 5], mkAff 0 [7, 8]⟩
  let p6 : MCProgram 9 6 := .gate p5 ⟨mkAff 0 [0], mkAff 0 [9, 12, 13]⟩
  let p7 : MCProgram 9 7 := .gate p6 ⟨mkAff 0 [1], mkAff 0 [9, 11, 13]⟩
  let p8 : MCProgram 9 8 := .gate p7 ⟨mkAff 0 [2], mkAff 0 [9, 10]⟩
  refine ⟨⟨8, p8, fun _ => mkAff 0 [14, 15, 16]⟩, rfl, fun x j => ?_⟩
  fin_cases j
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  have hg0 : p1.allWires x 9 = x 3 * x 7 := by
    change p1.allWires x (Fin.last 9) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]; rfl
  have hg1 : p2.allWires x 10 = x 4 * x 6 := by
    change p2.allWires x (Fin.last 10) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    rfl
  have hg2 : p3.allWires x 11 = x 5 * (x 6 + x 7 + x 8) := by
    change p3.allWires x (Fin.last 11) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change x 5 * (x 6 + (x 7 + x 8)) = _; ring
  have hg3 : p4.allWires x 12 = (x 3 + x 4 + x 5) * x 8 := by
    change p4.allWires x (Fin.last 12) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change (x 3 + (x 4 + x 5)) * x 8 = _; ring
  have hg4 : p5.allWires x 13 = (x 3 + x 5) * (x 7 + x 8) := by
    change p5.allWires x (Fin.last 13) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    rfl
  have hg5 : p6.allWires x 14 = x 0 * (x 3 * x 7 + (x 3 + x 4 + x 5) * x 8 + (x 3 + x 5) * (x 7 + x 8)) := by
    change p6.allWires x (Fin.last 14) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w0 : p5.allWires x 0 = x 0 := by
      dsimp only [p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w9 : p5.allWires x 9 = x 3 * x 7 := by
      dsimp only [p5, p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w12 : p5.allWires x 12 = (x 3 + x 4 + x 5) * x 8 := by
      dsimp only [p5]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg3
    rw [w0, w9, w12, hg4]; ring
  have hg6 : p7.allWires x 15 = x 1 * (x 3 * x 7 + x 5 * (x 6 + x 7 + x 8) + (x 3 + x 5) * (x 7 + x 8)) := by
    change p7.allWires x (Fin.last 15) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w1 : p6.allWires x 1 = x 1 := by
      dsimp only [p6, p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w9 : p6.allWires x 9 = x 3 * x 7 := by
      dsimp only [p6, p5, p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w11 : p6.allWires x 11 = x 5 * (x 6 + x 7 + x 8) := by
      dsimp only [p6, p5, p4]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg2
    have w13 : p6.allWires x 13 = (x 3 + x 5) * (x 7 + x 8) := by
      dsimp only [p6]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg4
    rw [w1, w9, w11, w13]; ring
  have hg7 : p8.allWires x 16 = x 2 * (x 3 * x 7 + x 4 * x 6) := by
    change p8.allWires x (Fin.last 16) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w2 : p7.allWires x 2 = x 2 := by
      dsimp only [p7, p6, p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w9 : p7.allWires x 9 = x 3 * x 7 := by
      dsimp only [p7, p6, p5, p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w10 : p7.allWires x 10 = x 4 * x 6 := by
      dsimp only [p7, p6, p5, p4, p3]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg1
    rw [w2, w9, w10]
  change (mkAff 0 [14, 15, 16]).eval (p8.allWires x) = det3 x
  rw [mkAff_eval_nodup _ _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
  have w14 : p8.allWires x 14 = x 0 * (x 3 * x 7 + (x 3 + x 4 + x 5) * x 8 + (x 3 + x 5) * (x 7 + x 8)) := by
    dsimp only [p8, p7]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    exact hg5
  have w15 : p8.allWires x 15 = x 1 * (x 3 * x 7 + x 5 * (x 6 + x 7 + x 8) + (x 3 + x 5) * (x 7 + x 8)) := by
    dsimp only [p8]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg6
  rw [w14, w15, hg7, det3]
  calc x 0 * (x 3 * x 7 + (x 3 + x 4 + x 5) * x 8 + (x 3 + x 5) * (x 7 + x 8)) +
        (x 1 * (x 3 * x 7 + x 5 * (x 6 + x 7 + x 8) + (x 3 + x 5) * (x 7 + x 8)) +
        x 2 * (x 3 * x 7 + x 4 * x 6))
      = x 0 * (x 4 * x 8 + x 5 * x 7) + x 1 * (x 3 * x 8 + x 5 * x 6) +
        x 2 * (x 3 * x 7 + x 4 * x 6) +
        2 * (x 0 * (x 3 * x 7 + x 3 * x 8 + x 5 * x 8) +
             x 1 * (x 3 * x 7 + x 5 * x 7 + x 5 * x 8)) := by ring
    _ = _ := by rw [h2, zero_mul, add_zero]

/-- **Upper Bound (`MC(det₃|_{a=0}) ≤ 6`):** Explicit 6-AND circuit `d(bi+ch) + g(bf+ce)`. -/
theorem mc_det3_rk1_a0_le_6 :
    ∃ C : MCCircuit 8 1, C.mcSize = 6 ∧ C.computes (fun _ => det3_rk1_a0) := by
  let p0 : MCProgram 8 0 := .empty
  let p1 : MCProgram 8 1 := .gate p0 ⟨mkAff 0 [0], mkAff 0 [7]⟩
  let p2 : MCProgram 8 2 := .gate p1 ⟨mkAff 0 [1], mkAff 0 [6]⟩
  let p3 : MCProgram 8 3 := .gate p2 ⟨mkAff 0 [0], mkAff 0 [4]⟩
  let p4 : MCProgram 8 4 := .gate p3 ⟨mkAff 0 [1], mkAff 0 [3]⟩
  let p5 : MCProgram 8 5 := .gate p4 ⟨mkAff 0 [2], mkAff 0 [8, 9]⟩
  let p6 : MCProgram 8 6 := .gate p5 ⟨mkAff 0 [5], mkAff 0 [10, 11]⟩
  refine ⟨⟨6, p6, fun _ => mkAff 0 [12, 13]⟩, rfl, fun x j => ?_⟩
  fin_cases j
  have hg0 : p1.allWires x 8 = x 0 * x 7 := by
    change p1.allWires x (Fin.last 8) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]; rfl
  have hg1 : p2.allWires x 9 = x 1 * x 6 := by
    change p2.allWires x (Fin.last 9) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    rfl
  have hg2 : p3.allWires x 10 = x 0 * x 4 := by
    change p3.allWires x (Fin.last 10) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    rfl
  have hg3 : p4.allWires x 11 = x 1 * x 3 := by
    change p4.allWires x (Fin.last 11) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    rfl
  have hg4 : p5.allWires x 12 = x 2 * (x 0 * x 7 + x 1 * x 6) := by
    change p5.allWires x (Fin.last 12) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w2 : p4.allWires x 2 = x 2 := by
      dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p4.allWires x 8 = x 0 * x 7 := by
      dsimp only [p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w9 : p4.allWires x 9 = x 1 * x 6 := by
      dsimp only [p4, p3]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg1
    rw [w2, w8, w9]
  have hg5 : p6.allWires x 13 = x 5 * (x 0 * x 4 + x 1 * x 3) := by
    change p6.allWires x (Fin.last 13) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w5 : p5.allWires x 5 = x 5 := by
      dsimp only [p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w10 : p5.allWires x 10 = x 0 * x 4 := by
      dsimp only [p5, p4]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg2
    have w11 : p5.allWires x 11 = x 1 * x 3 := by
      dsimp only [p5]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg3
    rw [w5, w10, w11]
  change (mkAff 0 [12, 13]).eval (p6.allWires x) = det3_rk1_a0 x
  rw [mkAff_eval_nodup _ _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
  have w12 : p6.allWires x 12 = x 2 * (x 0 * x 7 + x 1 * x 6) := by
    dsimp only [p6]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg4
  rw [w12, hg5, det3_rk1_a0]; ring

/-- **Upper Bound (`MC(det₃|_{a=1}) ≤ 6`):** Explicit 6-AND `quad × quad` Schur-complement circuit
`(e + bd)(i + cg) + (f + cd)(h + bg)` (cancelling `bcdg` over `𝔽₂`). -/
theorem mc_det3_rk1_a1_le_6 :
    ∃ C : MCCircuit 8 1, C.mcSize = 6 ∧ C.computes (fun _ => det3_rk1_a1) := by
  let p0 : MCProgram 8 0 := .empty
  let p1 : MCProgram 8 1 := .gate p0 ⟨mkAff 0 [0], mkAff 0 [2]⟩
  let p2 : MCProgram 8 2 := .gate p1 ⟨mkAff 0 [1], mkAff 0 [5]⟩
  let p3 : MCProgram 8 3 := .gate p2 ⟨mkAff 0 [1], mkAff 0 [2]⟩
  let p4 : MCProgram 8 4 := .gate p3 ⟨mkAff 0 [0], mkAff 0 [5]⟩
  let p5 : MCProgram 8 5 := .gate p4 ⟨mkAff 0 [3, 8], mkAff 0 [7, 9]⟩
  let p6 : MCProgram 8 6 := .gate p5 ⟨mkAff 0 [4, 10], mkAff 0 [6, 11]⟩
  refine ⟨⟨6, p6, fun _ => mkAff 0 [12, 13]⟩, rfl, fun x j => ?_⟩
  fin_cases j
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  have hg0 : p1.allWires x 8 = x 0 * x 2 := by
    change p1.allWires x (Fin.last 8) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]; rfl
  have hg1 : p2.allWires x 9 = x 1 * x 5 := by
    change p2.allWires x (Fin.last 9) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    rfl
  have hg2 : p3.allWires x 10 = x 1 * x 2 := by
    change p3.allWires x (Fin.last 10) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    rfl
  have hg3 : p4.allWires x 11 = x 0 * x 5 := by
    change p4.allWires x (Fin.last 11) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    rfl
  have hg4 : p5.allWires x 12 = (x 3 + x 0 * x 2) * (x 7 + x 1 * x 5) := by
    change p5.allWires x (Fin.last 12) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w3 : p4.allWires x 3 = x 3 := by
      dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w7 : p4.allWires x 7 = x 7 := by
      dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p4.allWires x 8 = x 0 * x 2 := by
      dsimp only [p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w9 : p4.allWires x 9 = x 1 * x 5 := by
      dsimp only [p4, p3]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg1
    rw [w3, w7, w8, w9]
  have hg5 : p6.allWires x 13 = (x 4 + x 1 * x 2) * (x 6 + x 0 * x 5) := by
    change p6.allWires x (Fin.last 13) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w4 : p5.allWires x 4 = x 4 := by
      dsimp only [p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w6 : p5.allWires x 6 = x 6 := by
      dsimp only [p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w10 : p5.allWires x 10 = x 1 * x 2 := by
      dsimp only [p5, p4]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg2
    have w11 : p5.allWires x 11 = x 0 * x 5 := by
      dsimp only [p5]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg3
    rw [w4, w6, w10, w11]
  change (mkAff 0 [12, 13]).eval (p6.allWires x) = det3_rk1_a1 x
  rw [mkAff_eval_nodup _ _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
  have w12 : p6.allWires x 12 = (x 3 + x 0 * x 2) * (x 7 + x 1 * x 5) := by
    dsimp only [p6]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg4
  rw [w12, hg5, det3_rk1_a1]
  calc (x 3 + x 0 * x 2) * (x 7 + x 1 * x 5) + (x 4 + x 1 * x 2) * (x 6 + x 0 * x 5)
      = (x 3 * x 7 + x 4 * x 6) + x 0 * (x 2 * x 7 + x 4 * x 5) + x 1 * (x 2 * x 6 + x 3 * x 5) +
        2 * (x 0 * x 1 * x 2 * x 5) := by ring
    _ = _ := by rw [h2, zero_mul, add_zero]

/-- **Upper Bound (`MC(det₃|_{a+e=0}) ≤ 7`):** Explicit 7-AND circuit using a 4-AND non-bilinear
cofactor realization `(ac + bf, af + cd, bd)` plus 3 outer products. -/
theorem mc_det3_rk2_a0_le_7 :
    ∃ C : MCCircuit 8 1, C.mcSize = 7 ∧ C.computes (fun _ => det3_rk2_a0) := by
  let p0 : MCProgram 8 0 := .empty
  let p1 : MCProgram 8 1 := .gate p0 ⟨mkAff 0 [1], mkAff 0 [3]⟩
  let p2 : MCProgram 8 2 := .gate p1 ⟨mkAff 0 [0], mkAff 0 [1, 2, 3, 4]⟩
  let p3 : MCProgram 8 3 := .gate p2 ⟨mkAff 0 [0, 1], mkAff 0 [0, 3, 4]⟩
  let p4 : MCProgram 8 4 := .gate p3 ⟨mkAff 0 [0, 1, 2], mkAff 0 [0, 3]⟩
  let p5 : MCProgram 8 5 := .gate p4 ⟨mkAff 0 [5], mkAff 0 [0, 8, 9, 10]⟩
  let p6 : MCProgram 8 6 := .gate p5 ⟨mkAff 0 [6], mkAff 0 [0, 8, 9, 11]⟩
  let p7 : MCProgram 8 7 := .gate p6 ⟨mkAff 0 [7], mkAff 0 [0, 8]⟩
  refine ⟨⟨7, p7, fun _ => mkAff 0 [12, 13, 14]⟩, rfl, fun x j => ?_⟩
  fin_cases j
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  have h00 : x 0 * x 0 = x 0 := zmod2_mul_self (x 0)
  have hg0 : p1.allWires x 8 = x 1 * x 3 := by
    change p1.allWires x (Fin.last 8) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]; rfl
  have hg1 : p2.allWires x 9 = x 0 * (x 1 + x 2 + x 3 + x 4) := by
    change p2.allWires x (Fin.last 9) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change x 0 * (x 1 + (x 2 + (x 3 + x 4))) = _; ring
  have hg2 : p3.allWires x 10 = (x 0 + x 1) * (x 0 + x 3 + x 4) := by
    change p3.allWires x (Fin.last 10) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change (x 0 + x 1) * (x 0 + (x 3 + x 4)) = _; ring
  have hg3 : p4.allWires x 11 = (x 0 + x 1 + x 2) * (x 0 + x 3) := by
    change p4.allWires x (Fin.last 11) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change (x 0 + (x 1 + x 2)) * (x 0 + x 3) = _; ring
  have hg4 : p5.allWires x 12 = x 5 * (x 0 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
      (x 0 + x 1) * (x 0 + x 3 + x 4)) := by
    change p5.allWires x (Fin.last 12) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w0 : p4.allWires x 0 = x 0 := by
      dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w5 : p4.allWires x 5 = x 5 := by
      dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p4.allWires x 8 = x 1 * x 3 := by
      dsimp only [p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w9 : p4.allWires x 9 = x 0 * (x 1 + x 2 + x 3 + x 4) := by
      dsimp only [p4, p3]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg1
    have w10 : p4.allWires x 10 = (x 0 + x 1) * (x 0 + x 3 + x 4) := by
      dsimp only [p4]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg2
    rw [w0, w5, w8, w9, w10]; ring
  have hg5 : p6.allWires x 13 = x 6 * (x 0 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
      (x 0 + x 1 + x 2) * (x 0 + x 3)) := by
    change p6.allWires x (Fin.last 13) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w0 : p5.allWires x 0 = x 0 := by
      dsimp only [p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w6 : p5.allWires x 6 = x 6 := by
      dsimp only [p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p5.allWires x 8 = x 1 * x 3 := by
      dsimp only [p5, p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w9 : p5.allWires x 9 = x 0 * (x 1 + x 2 + x 3 + x 4) := by
      dsimp only [p5, p4, p3]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg1
    have w11 : p5.allWires x 11 = (x 0 + x 1 + x 2) * (x 0 + x 3) := by
      dsimp only [p5]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg3
    rw [w0, w6, w8, w9, w11]; ring
  have hg6 : p7.allWires x 14 = x 7 * (x 0 + x 1 * x 3) := by
    change p7.allWires x (Fin.last 14) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w0 : p6.allWires x 0 = x 0 := by
      dsimp only [p6, p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w7 : p6.allWires x 7 = x 7 := by
      dsimp only [p6, p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p6.allWires x 8 = x 1 * x 3 := by
      dsimp only [p6, p5, p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    rw [w0, w7, w8]
  change (mkAff 0 [12, 13, 14]).eval (p7.allWires x) = det3_rk2_a0 x
  rw [mkAff_eval_nodup _ _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
  have w12 : p7.allWires x 12 = x 5 * (x 0 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
      (x 0 + x 1) * (x 0 + x 3 + x 4)) := by
    dsimp only [p7, p6]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    exact hg4
  have w13 : p7.allWires x 13 = x 6 * (x 0 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
      (x 0 + x 1 + x 2) * (x 0 + x 3)) := by
    dsimp only [p7]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg5
  rw [w12, w13, hg6, det3_rk2_a0]
  have hsq : x 0 * x 0 + x 0 = 0 := by rw [h00, zmod2_add_self]
  have h07 : x 0 * (x 0 * x 7 + x 4 * x 6) = x 0 * x 7 + x 0 * (x 4 * x 6) := by
    rw [mul_add, ← mul_assoc, h00]
  rw [h07]
  calc x 5 * (x 0 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) + (x 0 + x 1) * (x 0 + x 3 + x 4)) +
        (x 6 * (x 0 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) + (x 0 + x 1 + x 2) * (x 0 + x 3)) +
        x 7 * (x 0 + x 1 * x 3))
      = (x 0 * x 7 + x 0 * (x 4 * x 6)) + x 1 * (x 3 * x 7 + x 4 * x 5) +
        x 2 * (x 3 * x 6 + x 0 * x 5) +
        (x 0 * x 0 + x 0) * (x 5 + x 6) +
        2 * (x 5 * (x 0 * x 1 + x 0 * x 3 + x 0 * x 4 + x 1 * x 3) +
             x 6 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 3)) := by ring
    _ = _ := by rw [hsq, zero_mul, add_zero, h2, zero_mul, add_zero]

/-- **Upper Bound (`MC(det₃|_{a+e=1}) ≤ 7`):** Explicit 7-AND circuit via the same 4-AND cofactor
realization plus 3 outer products. -/
theorem mc_det3_rk2_a1_le_7 :
    ∃ C : MCCircuit 8 1, C.mcSize = 7 ∧ C.computes (fun _ => det3_rk2_a1) := by
  let p0 : MCProgram 8 0 := .empty
  let p1 : MCProgram 8 1 := .gate p0 ⟨mkAff 0 [1], mkAff 0 [3]⟩
  let p2 : MCProgram 8 2 := .gate p1 ⟨mkAff 0 [0], mkAff 0 [1, 2, 3, 4]⟩
  let p3 : MCProgram 8 3 := .gate p2 ⟨mkAff 0 [0, 1], mkAff 0 [0, 3, 4]⟩
  let p4 : MCProgram 8 4 := .gate p3 ⟨mkAff 0 [0, 1, 2], mkAff 0 [0, 3]⟩
  let p5 : MCProgram 8 5 := .gate p4 ⟨mkAff 0 [5], mkAff 0 [0, 2, 8, 9, 10]⟩
  let p6 : MCProgram 8 6 := .gate p5 ⟨mkAff 0 [6], mkAff 0 [0, 8, 9, 11]⟩
  let p7 : MCProgram 8 7 := .gate p6 ⟨mkAff 0 [7], mkAff 0 [8]⟩
  refine ⟨⟨7, p7, fun _ => mkAff 0 [12, 13, 14]⟩, rfl, fun x j => ?_⟩
  fin_cases j
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  have h00 : x 0 * x 0 = x 0 := zmod2_mul_self (x 0)
  have hg0 : p1.allWires x 8 = x 1 * x 3 := by
    change p1.allWires x (Fin.last 8) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]; rfl
  have hg1 : p2.allWires x 9 = x 0 * (x 1 + x 2 + x 3 + x 4) := by
    change p2.allWires x (Fin.last 9) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change x 0 * (x 1 + (x 2 + (x 3 + x 4))) = _; ring
  have hg2 : p3.allWires x 10 = (x 0 + x 1) * (x 0 + x 3 + x 4) := by
    change p3.allWires x (Fin.last 10) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change (x 0 + x 1) * (x 0 + (x 3 + x 4)) = _; ring
  have hg3 : p4.allWires x 11 = (x 0 + x 1 + x 2) * (x 0 + x 3) := by
    change p4.allWires x (Fin.last 11) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change (x 0 + (x 1 + x 2)) * (x 0 + x 3) = _; ring
  have hg4 : p5.allWires x 12 = x 5 * (x 0 + x 2 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
      (x 0 + x 1) * (x 0 + x 3 + x 4)) := by
    change p5.allWires x (Fin.last 12) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w0 : p4.allWires x 0 = x 0 := by
      dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w2 : p4.allWires x 2 = x 2 := by
      dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w5 : p4.allWires x 5 = x 5 := by
      dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p4.allWires x 8 = x 1 * x 3 := by
      dsimp only [p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w9 : p4.allWires x 9 = x 0 * (x 1 + x 2 + x 3 + x 4) := by
      dsimp only [p4, p3]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg1
    have w10 : p4.allWires x 10 = (x 0 + x 1) * (x 0 + x 3 + x 4) := by
      dsimp only [p4]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg2
    rw [w0, w2, w5, w8, w9, w10]; ring
  have hg5 : p6.allWires x 13 = x 6 * (x 0 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
      (x 0 + x 1 + x 2) * (x 0 + x 3)) := by
    change p6.allWires x (Fin.last 13) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w0 : p5.allWires x 0 = x 0 := by
      dsimp only [p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w6 : p5.allWires x 6 = x 6 := by
      dsimp only [p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p5.allWires x 8 = x 1 * x 3 := by
      dsimp only [p5, p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w9 : p5.allWires x 9 = x 0 * (x 1 + x 2 + x 3 + x 4) := by
      dsimp only [p5, p4, p3]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg1
    have w11 : p5.allWires x 11 = (x 0 + x 1 + x 2) * (x 0 + x 3) := by
      dsimp only [p5]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg3
    rw [w0, w6, w8, w9, w11]; ring
  have hg6 : p7.allWires x 14 = x 7 * (x 1 * x 3) := by
    change p7.allWires x (Fin.last 14) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w7 : p6.allWires x 7 = x 7 := by
      dsimp only [p6, p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p6.allWires x 8 = x 1 * x 3 := by
      dsimp only [p6, p5, p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    rw [w7, w8]
  change (mkAff 0 [12, 13, 14]).eval (p7.allWires x) = det3_rk2_a1 x
  rw [mkAff_eval_nodup _ _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
  have w12 : p7.allWires x 12 = x 5 * (x 0 + x 2 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
      (x 0 + x 1) * (x 0 + x 3 + x 4)) := by
    dsimp only [p7, p6]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    exact hg4
  have w13 : p7.allWires x 13 = x 6 * (x 0 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
      (x 0 + x 1 + x 2) * (x 0 + x 3)) := by
    dsimp only [p7]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg5
  rw [w12, w13, hg6, det3_rk2_a1]
  have hsq : x 0 * x 0 + x 0 = 0 := by rw [h00, zmod2_add_self]
  calc x 5 * (x 0 + x 2 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
              (x 0 + x 1) * (x 0 + x 3 + x 4)) +
        (x 6 * (x 0 + x 1 * x 3 + x 0 * (x 1 + x 2 + x 3 + x 4) +
              (x 0 + x 1 + x 2) * (x 0 + x 3)) +
        x 7 * (x 1 * x 3))
      = x 0 * ((x 0 + 1) * x 7 + x 4 * x 6) + x 1 * (x 3 * x 7 + x 4 * x 5) +
        x 2 * (x 3 * x 6 + (x 0 + 1) * x 5) +
        (x 0 * x 0 + x 0) * (x 5 + x 6 - x 7) +
        2 * (x 5 * (x 0 * x 1 + x 0 * x 3 + x 0 * x 4 + x 1 * x 3) +
             x 6 * (x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 3)) := by ring
    _ = _ := by rw [hsq, zero_mul, add_zero, h2, zero_mul, add_zero]

/-- **Upper Bound (`MC(det₃|_{tr=0}) ≤ 7`):** Explicit 7-AND circuit for traceless `3×3` matrices
`sl₃(𝔽₂)` using a 4-AND bilinear cofactor realization `(bf + ce, af + cd, bd)` plus 3 outer products. -/
theorem mc_det3_rk3_tr0_le_7 :
    ∃ C : MCCircuit 8 1, C.mcSize = 7 ∧ C.computes (fun _ => det3_rk3_tr0) := by
  let p0 : MCProgram 8 0 := .empty
  let p1 : MCProgram 8 1 := .gate p0 ⟨mkAff 0 [1], mkAff 0 [3]⟩
  let p2 : MCProgram 8 2 := .gate p1 ⟨mkAff 0 [2], mkAff 0 [3, 4, 5]⟩
  let p3 : MCProgram 8 3 := .gate p2 ⟨mkAff 0 [1, 2], mkAff 0 [3, 5]⟩
  let p4 : MCProgram 8 4 := .gate p3 ⟨mkAff 0 [0, 1, 2], mkAff 0 [5]⟩
  let p5 : MCProgram 8 5 := .gate p4 ⟨mkAff 0 [6], mkAff 0 [8, 9, 10]⟩
  let p6 : MCProgram 8 6 := .gate p5 ⟨mkAff 0 [7], mkAff 0 [8, 10, 11]⟩
  let p7 : MCProgram 8 7 := .gate p6 ⟨mkAff 0 [0, 4], mkAff 0 [8]⟩
  refine ⟨⟨7, p7, fun _ => mkAff 0 [12, 13, 14]⟩, rfl, fun x j => ?_⟩
  fin_cases j
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  have h00 : x 0 * x 0 = x 0 := zmod2_mul_self (x 0)
  have h44 : x 4 * x 4 = x 4 := zmod2_mul_self (x 4)
  have hg0 : p1.allWires x 8 = x 1 * x 3 := by
    change p1.allWires x (Fin.last 8) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]; rfl
  have hg1 : p2.allWires x 9 = x 2 * (x 3 + x 4 + x 5) := by
    change p2.allWires x (Fin.last 9) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change x 2 * (x 3 + (x 4 + x 5)) = _; ring
  have hg2 : p3.allWires x 10 = (x 1 + x 2) * (x 3 + x 5) := by
    change p3.allWires x (Fin.last 10) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    rfl
  have hg3 : p4.allWires x 11 = (x 0 + x 1 + x 2) * x 5 := by
    change p4.allWires x (Fin.last 11) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    dsimp only [p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    change (x 0 + (x 1 + x 2)) * x 5 = _; ring
  have hg4 : p5.allWires x 12 = x 6 * (x 1 * x 3 + x 2 * (x 3 + x 4 + x 5) +
      (x 1 + x 2) * (x 3 + x 5)) := by
    change p5.allWires x (Fin.last 12) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w6 : p4.allWires x 6 = x 6 := by
      dsimp only [p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p4.allWires x 8 = x 1 * x 3 := by
      dsimp only [p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w9 : p4.allWires x 9 = x 2 * (x 3 + x 4 + x 5) := by
      dsimp only [p4, p3]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg1
    have w10 : p4.allWires x 10 = (x 1 + x 2) * (x 3 + x 5) := by
      dsimp only [p4]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg2
    rw [w6, w8, w9, w10]; ring
  have hg5 : p6.allWires x 13 = x 7 * (x 1 * x 3 + (x 1 + x 2) * (x 3 + x 5) +
      (x 0 + x 1 + x 2) * x 5) := by
    change p6.allWires x (Fin.last 13) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w7 : p5.allWires x 7 = x 7 := by
      dsimp only [p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p5.allWires x 8 = x 1 * x 3 := by
      dsimp only [p5, p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    have w10 : p5.allWires x 10 = (x 1 + x 2) * (x 3 + x 5) := by
      dsimp only [p5, p4]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg2
    have w11 : p5.allWires x 11 = (x 0 + x 1 + x 2) * x 5 := by
      dsimp only [p5]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg3
    rw [w7, w8, w10, w11]; ring
  have hg6 : p7.allWires x 14 = (x 0 + x 4) * (x 1 * x 3) := by
    change p7.allWires x (Fin.last 14) = _; rw [allWires_gate_last]
    rw [mkAff_eval_nodup _ _ (by decide), mkAff_eval_nodup _ _ (by decide)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
    have w0 : p6.allWires x 0 = x 0 := by
      dsimp only [p6, p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w4 : p6.allWires x 4 = x 4 := by
      dsimp only [p6, p5, p4, p3, p2, p1]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      rfl
    have w8 : p6.allWires x 8 = x 1 * x 3 := by
      dsimp only [p6, p5, p4, p3, p2]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
      exact hg0
    rw [w0, w4, w8]
  change (mkAff 0 [12, 13, 14]).eval (p7.allWires x) = det3_rk3_tr0 x
  rw [mkAff_eval_nodup _ _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero]
  have w12 : p7.allWires x 12 = x 6 * (x 1 * x 3 + x 2 * (x 3 + x 4 + x 5) +
      (x 1 + x 2) * (x 3 + x 5)) := by
    dsimp only [p7, p6]; repeat rw [allWires_gate_ofNat _ _ _ _ (by decide)]
    exact hg4
  have w13 : p7.allWires x 13 = x 7 * (x 1 * x 3 + (x 1 + x 2) * (x 3 + x 5) +
      (x 0 + x 1 + x 2) * x 5) := by
    dsimp only [p7]; rw [allWires_gate_ofNat _ _ _ _ (by decide)]; exact hg5
  rw [w12, w13, hg6, det3_rk3_tr0]
  have h04 : x 0 * (x 4 * (x 0 + x 4) + x 5 * x 7) = x 0 * (x 5 * x 7) := by
    rw [mul_add]
    have hz : x 0 * (x 4 * (x 0 + x 4)) = 0 := by
      calc x 0 * (x 4 * (x 0 + x 4))
          = (x 0 * x 0) * x 4 + x 0 * (x 4 * x 4) := by ring
        _ = x 0 * x 4 + x 0 * x 4 := by rw [h00, h44]
        _ = 0 := zmod2_add_self _
    rw [hz, zero_add]
  rw [h04]
  calc x 6 * (x 1 * x 3 + x 2 * (x 3 + x 4 + x 5) + (x 1 + x 2) * (x 3 + x 5)) +
        (x 7 * (x 1 * x 3 + (x 1 + x 2) * (x 3 + x 5) + (x 0 + x 1 + x 2) * x 5) +
        (x 0 + x 4) * (x 1 * x 3))
      = x 0 * (x 5 * x 7) + x 1 * (x 3 * (x 0 + x 4) + x 5 * x 6) +
        x 2 * (x 3 * x 7 + x 4 * x 6) +
        2 * (x 6 * (x 1 * x 3 + x 2 * x 3 + x 2 * x 5) +
             x 7 * (x 1 * x 3 + x 1 * x 5 + x 2 * x 5)) := by ring
    _ = _ := by rw [h2, zero_mul, add_zero]

end Internal

/-! ### `GL₃(𝔽₂) × GL₃(𝔽₂)` Invariance of `det₃` & 3-Orbit Hyperplane Normalization -/

/-- Pack a `3×3` matrix over `𝔽₂` into `Vec 9` (row-major). -/
def matToVec9 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Vec 9 :=
  fun k => A ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩

/-- Unpack `Vec 9` into a `3×3` matrix over `𝔽₂`. -/
def vec9ToMat (x : Vec 9) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  fun r c => x ⟨3 * r.val + c.val, by omega⟩

lemma vec9ToMat_entries (x : Vec 9) :
    vec9ToMat x 0 0 = x 0 ∧ vec9ToMat x 0 1 = x 1 ∧ vec9ToMat x 0 2 = x 2 ∧
    vec9ToMat x 1 0 = x 3 ∧ vec9ToMat x 1 1 = x 4 ∧ vec9ToMat x 1 2 = x 5 ∧
    vec9ToMat x 2 0 = x 6 ∧ vec9ToMat x 2 1 = x 7 ∧ vec9ToMat x 2 2 = x 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma det3_eq_matrix_det (x : Vec 9) : det3 x = (vec9ToMat x).det := by
  rw [Matrix.det_fin_three]
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := vec9ToMat_entries x
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have hsub : ∀ a b : ZMod 2, a - b = a + b := zmod2_sub
  simp only [det3, hsub]
  ring

lemma matToVec9_vec9ToMat (x : Vec 9) : matToVec9 (vec9ToMat x) = x := by
  ext k; fin_cases k <;> rfl

lemma vec9ToMat_matToVec9 (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    vec9ToMat (matToVec9 A) = A := by
  ext r c; fin_cases r <;> fin_cases c <;> rfl

/-- Linear map `A ↦ P * A * Q` on `Vec 9`. -/
def gl3ActLin (P Q : Matrix (Fin 3) (Fin 3) (ZMod 2)) : Vec 9 →ₗ[ZMod 2] Vec 9 where
  toFun x := matToVec9 (P * vec9ToMat x * Q)
  map_add' x y := by
    ext k
    simp only [matToVec9, Pi.add_apply]
    have : vec9ToMat (x + y) = vec9ToMat x + vec9ToMat y := by ext r c; rfl
    rw [this, Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c x := by
    ext k
    simp only [matToVec9, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have : vec9ToMat (c • x) = c • vec9ToMat x := by ext r c'; rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma det3_gl3ActLin (P Q : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hP : P.det = 1) (hQ : Q.det = 1) (x : Vec 9) :
    det3 (gl3ActLin P Q x) = det3 x := by
  rw [det3_eq_matrix_det, det3_eq_matrix_det]
  change (vec9ToMat (matToVec9 (P * vec9ToMat x * Q))).det = (vec9ToMat x).det
  rw [vec9ToMat_matToVec9, Matrix.det_mul, Matrix.det_mul, hP, hQ, one_mul, mul_one]

/-- Dot product on `Vec 9` equals Frobenius inner product `∑ r c, W r c * A r c`. -/
lemma dotProduct_vec9_eq (w x : Vec 9) :
    w ⬝ᵥ x = ∑ r : Fin 3, ∑ c : Fin 3, vec9ToMat w r c * vec9ToMat x r c := by
  simp only [dotProduct, Fin.sum_univ_three]
  obtain ⟨w00, w01, w02, w10, w11, w12, w20, w21, w22⟩ := vec9ToMat_entries w
  obtain ⟨x00, x01, x02, x10, x11, x12, x20, x21, x22⟩ := vec9ToMat_entries x
  rw [w00, w01, w02, w10, w11, w12, w20, w21, w22, x00, x01, x02, x10, x11, x12, x20, x21, x22]
  have h9 : ∑ i : Fin 9, w i * x i =
      w 0 * x 0 + w 1 * x 1 + w 2 * x 2 + w 3 * x 3 + w 4 * x 4 + w 5 * x 5 +
      w 6 * x 6 + w 7 * x 7 + w 8 * x 8 := by
    simp [Fin.sum_univ_succ, add_assoc]
  rw [h9]; ring

lemma dotProduct_gl3ActLin (P Q : Matrix (Fin 3) (Fin 3) (ZMod 2)) (w x : Vec 9) :
    w ⬝ᵥ (gl3ActLin P Q x) = matToVec9 (Pᵀ * vec9ToMat w * Qᵀ) ⬝ᵥ x := by
  rw [dotProduct_vec9_eq, dotProduct_vec9_eq]
  change (∑ r : Fin 3, ∑ c : Fin 3, vec9ToMat w r c * (vec9ToMat (matToVec9 (P * vec9ToMat x * Q))) r c) =
    ∑ r : Fin 3, ∑ c : Fin 3, (vec9ToMat (matToVec9 (Pᵀ * vec9ToMat w * Qᵀ))) r c * vec9ToMat x r c
  rw [vec9ToMat_matToVec9, vec9ToMat_matToVec9]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

/-- Elementary row-swap matrix on `Fin 3`. -/
def matSwap (i j : Fin 3) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c => if r = (if c = i then j else if c = j then i else c) then 1 else 0

/-- Elementary row-addition shear `I + E_{ij}` on `Fin 3`. -/
def matShear (i j : Fin 3) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun r c => (if r = c then 1 else 0) + (if r = i ∧ c = j then 1 else 0)

/-- Factored step 1 of `gl3RowReduce`: swap a nonzero entry into `(0, 0)`. -/
def gl3Step1 (W : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Matrix (Fin 3) (Fin 3) (ZMod 2) × Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  let p1 : Fin 3 × Fin 3 :=
    if W 0 0 ≠ 0 then (0, 0) else if W 0 1 ≠ 0 then (0, 1) else if W 0 2 ≠ 0 then (0, 2)
    else if W 1 0 ≠ 0 then (1, 0) else if W 1 1 ≠ 0 then (1, 1) else if W 1 2 ≠ 0 then (1, 2)
    else if W 2 0 ≠ 0 then (2, 0) else if W 2 1 ≠ 0 then (2, 1) else (2, 2)
  (matSwap 0 p1.1, matSwap 0 p1.2)

/-- Factored step 2 of `gl3RowReduce`: clear column 0 and row 0 using row/col shears. -/
def gl3Step2 (W1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Matrix (Fin 3) (Fin 3) (ZMod 2) × Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  let P2a := if W1 1 0 ≠ 0 then matShear 1 0 else 1
  let P2b := if W1 2 0 ≠ 0 then matShear 2 0 else 1
  let Q2a := if W1 0 1 ≠ 0 then matShear 0 1 else 1
  let Q2b := if W1 0 2 ≠ 0 then matShear 0 2 else 1
  (P2b * P2a, Q2a * Q2b)

/-- Factored steps 3–4 of `gl3RowReduce`: reduce the lower-right `2×2` block. -/
def gl3Step34 (W2 : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Matrix (Fin 3) (Fin 3) (ZMod 2) × Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  let p3 : Fin 3 × Fin 3 :=
    if W2 1 1 ≠ 0 then (1, 1) else if W2 1 2 ≠ 0 then (1, 2)
    else if W2 2 1 ≠ 0 then (2, 1) else (2, 2)
  let P3 := matSwap 1 p3.1
  let Q3 := matSwap 1 p3.2
  let W3 := P3 * W2 * Q3
  if W3 1 1 ≠ 0 then
    ((if W3 2 1 ≠ 0 then matShear 2 1 else 1) * P3,
     Q3 * (if W3 1 2 ≠ 0 then matShear 1 2 else 1))
  else
    (P3, Q3)

/-- Constructive Gaussian-elimination normalizer sending any nonzero `3×3` matrix `W` over `𝔽₂`
to `E₀₀` (rank 1), `E₀₀ + E₁₁` (rank 2), or `I₃` (rank 3) via invertible `P, Q ∈ GL₃(𝔽₂)`! -/
def gl3RowReduce (W : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Matrix (Fin 3) (Fin 3) (ZMod 2) × Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  let s1 := gl3Step1 W
  let W1 := s1.1 * W * s1.2
  let s2 := gl3Step2 W1
  let W2 := s2.1 * W1 * s2.2
  let s3 := gl3Step34 W2
  (s3.1 * s2.1 * s1.1, s1.2 * s2.2 * s3.2)

def matRk1 : Matrix (Fin 3) (Fin 3) (ZMod 2) := ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
def matRk2 : Matrix (Fin 3) (Fin 3) (ZMod 2) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
def matRk3 : Matrix (Fin 3) (Fin 3) (ZMod 2) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

lemma matSwap_det (i j : Fin 3) : (matSwap i j).det = 1 := by
  rw [Matrix.det_fin_three]; fin_cases i <;> fin_cases j <;> decide

lemma matShear_det (i j : Fin 3) (hij : i ≠ j) : (matShear i j).det = 1 := by
  rw [Matrix.det_fin_three]; fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

lemma gl3Step1_spec (W : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hW : W ≠ 0) :
    (gl3Step1 W).1.det = 1 ∧ (gl3Step1 W).2.det = 1 ∧
      ((gl3Step1 W).1 * W * (gl3Step1 W).2) 0 0 = 1 := by
  refine ⟨matSwap_det _ _, matSwap_det _ _, ?_⟩
  have hex : ∃ r c : Fin 3, W r c ≠ 0 := by
    by_contra h; push Not at h; exact hW (by ext r c; exact h r c)
  have hmul : ∀ (i j : Fin 3), (matSwap 0 i * W * matSwap 0 j) 0 0 = W i j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, matSwap, Fin.sum_univ_three]
  dsimp only [gl3Step1]
  split_ifs with h00 h01 h02 h10 h11 h12 h20 h21
  all_goals rw [hmul]
  · rcases zmod2_eq_zero_or_one (W 0 0) with h | h; exact (h00 h).elim; exact h
  · rcases zmod2_eq_zero_or_one (W 0 1) with h | h; exact (h01 h).elim; exact h
  · rcases zmod2_eq_zero_or_one (W 0 2) with h | h; exact (h02 h).elim; exact h
  · rcases zmod2_eq_zero_or_one (W 1 0) with h | h; exact (h10 h).elim; exact h
  · rcases zmod2_eq_zero_or_one (W 1 1) with h | h; exact (h11 h).elim; exact h
  · rcases zmod2_eq_zero_or_one (W 1 2) with h | h; exact (h12 h).elim; exact h
  · rcases zmod2_eq_zero_or_one (W 2 0) with h | h; exact (h20 h).elim; exact h
  · rcases zmod2_eq_zero_or_one (W 2 1) with h | h; exact (h21 h).elim; exact h
  · have h22 : W 2 2 ≠ 0 := by
      rcases hex with ⟨r, c, hrc⟩
      fin_cases r <;> fin_cases c
      · exact (h00 hrc).elim
      · exact (h01 hrc).elim
      · exact (h02 hrc).elim
      · exact (h10 hrc).elim
      · exact (h11 hrc).elim
      · exact (h12 hrc).elim
      · exact (h20 hrc).elim
      · exact (h21 hrc).elim
      · exact hrc
    rcases zmod2_eq_zero_or_one (W 2 2) with h | h; exact (h22 h).elim; exact h

lemma gl3Step2_spec (W1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) (h11 : W1 0 0 = 1) :
    (gl3Step2 W1).1.det = 1 ∧ (gl3Step2 W1).2.det = 1 ∧
      let W2 := (gl3Step2 W1).1 * W1 * (gl3Step2 W1).2
      W2 0 0 = 1 ∧ W2 1 0 = 0 ∧ W2 2 0 = 0 ∧ W2 0 1 = 0 ∧ W2 0 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [gl3Step2]; rw [Matrix.det_mul]
    have h1 : (if W1 2 0 ≠ 0 then matShear 2 0 else 1).det = 1 := by
      split_ifs; exact matShear_det 2 0 (by decide); exact Matrix.det_one
    have h2 : (if W1 1 0 ≠ 0 then matShear 1 0 else 1).det = 1 := by
      split_ifs; exact matShear_det 1 0 (by decide); exact Matrix.det_one
    rw [h1, h2, mul_one]
  · dsimp only [gl3Step2]; rw [Matrix.det_mul]
    have h1 : (if W1 0 1 ≠ 0 then matShear 0 1 else 1).det = 1 := by
      split_ifs; exact matShear_det 0 1 (by decide); exact Matrix.det_one
    have h2 : (if W1 0 2 ≠ 0 then matShear 0 2 else 1).det = 1 := by
      split_ifs; exact matShear_det 0 2 (by decide); exact Matrix.det_one
    rw [h1, h2, mul_one]
  · have hW1eq : W1 = Matrix.of ![![1, W1 0 1, W1 0 2], ![W1 1 0, W1 1 1, W1 1 2],
        ![W1 2 0, W1 2 1, W1 2 2]] := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [h11]
    rw [hW1eq]
    generalize W1 0 1 = a; generalize W1 0 2 = b; generalize W1 1 0 = c; generalize W1 2 0 = d
    generalize W1 1 1 = e; generalize W1 1 2 = f; generalize W1 2 1 = g; generalize W1 2 2 = h
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one d with rfl | rfl <;>
    (dsimp only [gl3Step2]; simp only [matShear, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.sum_univ_three, Fin.reduceEq, ne_eq, not_true_eq_false, one_ne_zero, not_false_eq_true,
      ↓reduceIte, and_self, and_false, false_and, zero_mul, one_mul, mul_zero, mul_one,
      zero_add, add_zero]) <;>
    decide

lemma gl3Step34_spec (W2 : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (h00 : W2 0 0 = 1) (h10 : W2 1 0 = 0) (h20 : W2 2 0 = 0)
    (h01 : W2 0 1 = 0) (h02 : W2 0 2 = 0) :
    (gl3Step34 W2).1.det = 1 ∧ (gl3Step34 W2).2.det = 1 ∧
      ((gl3Step34 W2).1 * W2 * (gl3Step34 W2).2 = matRk1 ∨
       (gl3Step34 W2).1 * W2 * (gl3Step34 W2).2 = matRk2 ∨
       (gl3Step34 W2).1 * W2 * (gl3Step34 W2).2 = matRk3) := by
  let p3 : Fin 3 × Fin 3 :=
    if W2 1 1 ≠ 0 then (1, 1) else if W2 1 2 ≠ 0 then (1, 2)
    else if W2 2 1 ≠ 0 then (2, 1) else (2, 2)
  let P3 := matSwap 1 p3.1
  let Q3 := matSwap 1 p3.2
  let W3 := P3 * W2 * Q3
  have hdef : gl3Step34 W2 =
      if W3 1 1 ≠ 0 then
        ((if W3 2 1 ≠ 0 then matShear 2 1 else 1) * P3,
         Q3 * (if W3 1 2 ≠ 0 then matShear 1 2 else 1))
      else (P3, Q3) := rfl
  rw [hdef]
  have hp3_ge : (p3.1 = 1 ∨ p3.1 = 2) ∧ (p3.2 = 1 ∨ p3.2 = 2) := by
    dsimp only [p3]; split_ifs <;> decide
  have hW3_shape : W3 0 0 = 1 ∧ W3 1 0 = 0 ∧ W3 2 0 = 0 ∧ W3 0 1 = 0 ∧ W3 0 2 = 0 := by
    have hW2eq : W2 = Matrix.of ![![1, 0, 0], ![0, W2 1 1, W2 1 2], ![0, W2 2 1, W2 2 2]] := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [h00, h10, h20, h01, h02]
    have hgen : ∀ (i j : Fin 3), (i = 1 ∨ i = 2) → (j = 1 ∨ j = 2) →
        ∀ a b c d : ZMod 2,
        let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 0], ![0, a, b], ![0, c, d]]
        let N := matSwap 1 i * M * matSwap 1 j
        N 0 0 = 1 ∧ N 1 0 = 0 ∧ N 2 0 = 0 ∧ N 0 1 = 0 ∧ N 0 2 = 0 := by
      intro i j hi hj a b c d
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [matSwap, Matrix.mul_apply, Fin.sum_univ_three]
    have h := hgen p3.1 p3.2 hp3_ge.1 hp3_ge.2 (W2 1 1) (W2 1 2) (W2 2 1) (W2 2 2)
    simpa only [W3, P3, Q3, ← hW2eq] using h
  by_cases h11 : W3 1 1 ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h11)]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.det_mul, matSwap_det, mul_one]
      split_ifs; exact matShear_det 2 1 (by decide); exact Matrix.det_one
    · rw [Matrix.det_mul, matSwap_det, one_mul]
      split_ifs; exact matShear_det 1 2 (by decide); exact Matrix.det_one
    · have hmul : ((if W3 2 1 ≠ 0 then matShear 2 1 else 1) * P3) * W2 *
          (Q3 * (if W3 1 2 ≠ 0 then matShear 1 2 else 1)) =
          (if W3 2 1 ≠ 0 then matShear 2 1 else 1) * W3 *
          (if W3 1 2 ≠ 0 then matShear 1 2 else 1) := by
        simp only [W3, Matrix.mul_assoc]
      rw [hmul]
      have hW3_11 : W3 1 1 = 1 := by
        rcases zmod2_eq_zero_or_one (W3 1 1) with h | h; exact (h11 h).elim; exact h
      have hW3eq : W3 = Matrix.of ![![1, 0, 0], ![0, 1, W3 1 2], ![0, W3 2 1, W3 2 2]] := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [hW3_shape.1, hW3_shape.2.1, hW3_shape.2.2.1, hW3_shape.2.2.2.1, hW3_shape.2.2.2.2, hW3_11]
      rw [hW3eq]
      generalize W3 1 2 = b; generalize W3 2 1 = c; generalize W3 2 2 = d
      have h8 : ∀ (b c d : ZMod 2),
          let M : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 0], ![0, 1, b], ![0, c, d]]
          let R := (if M 2 1 ≠ 0 then matShear 2 1 else 1) * M *
                   (if M 1 2 ≠ 0 then matShear 1 2 else 1)
          R = matRk2 ∨ R = matRk3 := by
        intro b c d
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one d with rfl | rfl <;>
        (first
          | (left; ext r c; fin_cases r <;> fin_cases c <;> decide)
          | (right; ext r c; fin_cases r <;> fin_cases c <;> decide))
      exact Or.inr (h8 b c d)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h11)]
    refine ⟨matSwap_det _ _, matSwap_det _ _, Or.inl ?_⟩
    change W3 = matRk1
    have hmul11 : ∀ (i j : Fin 3), (i = 1 ∨ i = 2) → (j = 1 ∨ j = 2) →
        (matSwap 1 i * W2 * matSwap 1 j) 1 1 = W2 i j := by
      intro i j hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [matSwap, Matrix.mul_apply, Fin.sum_univ_three]
    have hW2_11 : W2 1 1 = 0 := by
      by_contra hne
      have hp : p3 = (1, 1) := by dsimp [p3]; simp [hne]
      have : W3 1 1 = W2 1 1 := by simpa [W3, P3, Q3, hp] using hmul11 1 1 (Or.inl rfl) (Or.inl rfl)
      exact h11 (this ▸ hne)
    have hW2_12 : W2 1 2 = 0 := by
      by_contra hne
      have hp : p3 = (1, 2) := by dsimp [p3]; simp [hW2_11, hne]
      have : W3 1 1 = W2 1 2 := by simpa [W3, P3, Q3, hp] using hmul11 1 2 (Or.inl rfl) (Or.inr rfl)
      exact h11 (this ▸ hne)
    have hW2_21 : W2 2 1 = 0 := by
      by_contra hne
      have hp : p3 = (2, 1) := by dsimp [p3]; simp [hW2_11, hW2_12, hne]
      have : W3 1 1 = W2 2 1 := by simpa [W3, P3, Q3, hp] using hmul11 2 1 (Or.inr rfl) (Or.inl rfl)
      exact h11 (this ▸ hne)
    have hW2_22 : W2 2 2 = 0 := by
      by_contra hne
      have hp : p3 = (2, 2) := by dsimp [p3]; simp [hW2_11, hW2_12, hW2_21]
      have : W3 1 1 = W2 2 2 := by simpa [W3, P3, Q3, hp] using hmul11 2 2 (Or.inr rfl) (Or.inr rfl)
      exact h11 (this ▸ hne)
    have hW2_rk1 : W2 = matRk1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [matRk1, h00, h10, h20, h01, h02, hW2_11, hW2_12, hW2_21, hW2_22]
    have hp : p3 = (2, 2) := by dsimp [p3]; simp [hW2_11, hW2_12, hW2_21]
    simp only [W3, P3, Q3, hp, hW2_rk1]
    ext r c; fin_cases r <;> fin_cases c <;> decide

lemma gl3RowReduce_spec (w : Vec 9) (hw : w ≠ 0) :
    let pq := gl3RowReduce (vec9ToMat w)
    pq.1.det = 1 ∧ pq.2.det = 1 ∧
      (pq.1 * vec9ToMat w * pq.2 = matRk1 ∨
       pq.1 * vec9ToMat w * pq.2 = matRk2 ∨
       pq.1 * vec9ToMat w * pq.2 = matRk3) := by
  have hWne : vec9ToMat w ≠ 0 := by
    intro h0; apply hw; rw [← matToVec9_vec9ToMat w, h0]; ext k; fin_cases k <;> rfl
  dsimp only [gl3RowReduce]
  generalize hs1 : gl3Step1 (vec9ToMat w) = s1
  obtain ⟨hd1l, hd1r, h1_00⟩ : s1.1.det = 1 ∧ s1.2.det = 1 ∧ (s1.1 * vec9ToMat w * s1.2) 0 0 = 1 :=
    hs1 ▸ gl3Step1_spec (vec9ToMat w) hWne
  generalize hW1 : s1.1 * vec9ToMat w * s1.2 = W1
  rw [hW1] at h1_00
  generalize hs2 : gl3Step2 W1 = s2
  obtain ⟨hd2l, hd2r, h2_00, h2_10, h2_20, h2_01, h2_02⟩ :
      s2.1.det = 1 ∧ s2.2.det = 1 ∧
        let W2 := s2.1 * W1 * s2.2
        W2 0 0 = 1 ∧ W2 1 0 = 0 ∧ W2 2 0 = 0 ∧ W2 0 1 = 0 ∧ W2 0 2 = 0 :=
    hs2 ▸ gl3Step2_spec W1 h1_00
  generalize hW2 : s2.1 * W1 * s2.2 = W2
  rw [hW2] at h2_00 h2_10 h2_20 h2_01 h2_02
  generalize hs3 : gl3Step34 W2 = s3
  obtain ⟨hd3l, hd3r, h3res⟩ :
      s3.1.det = 1 ∧ s3.2.det = 1 ∧
        (s3.1 * W2 * s3.2 = matRk1 ∨ s3.1 * W2 * s3.2 = matRk2 ∨ s3.1 * W2 * s3.2 = matRk3) :=
    hs3 ▸ gl3Step34_spec W2 h2_00 h2_10 h2_20 h2_01 h2_02
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, hd3l, hd2l, hd1l, mul_one, mul_one]
  · rw [Matrix.det_mul, Matrix.det_mul, hd1r, hd2r, hd3r, mul_one, mul_one]
  · have hmul : (s3.1 * s2.1 * s1.1) * vec9ToMat w * (s1.2 * s2.2 * s3.2) = s3.1 * W2 * s3.2 := by
      rw [← hW2, ← hW1]; simp only [Matrix.mul_assoc]
    rw [hmul]
    exact h3res

/-! ## Section 2: Target B (`TruncMul₅` & Infinite Family `TruncMulₙ`) — Upper Bound `≤ 11` and General Inductive `+2` Lower Bound -/

namespace Internal

/-- **Target B Upper Bound (`MC(TruncMul₅) ≤ qMC(TruncMul₅) ≤ R(TruncMul₅) ≤ 11`):**
Explicit 11-gate bilinear depth-1 circuit for multiplication in `𝔽₂[t]/(t⁵)`. -/
theorem mc_truncMul5_le_11 : HasDepth1QMC (truncMul 5) 11 := by
  let u : Fin 11 → Vec 10 := fun t i =>
    match t.val with
    | 0 => if i.val = 4 then 1 else 0
    | 1 => if i.val < 4 then 1 else 0
    | 2 => if i.val = 0 then 1 else 0
    | 3 => if i.val = 1 then 1 else 0
    | 4 => if i.val = 0 then 1 else 0
    | 5 => if i.val = 0 then 1 else 0
    | 6 => if i.val < 3 then 1 else 0
    | 7 => if i.val = 0 ∨ i.val = 1 ∨ i.val = 3 then 1 else 0
    | 8 => if i.val < 2 then 1 else 0
    | 9 => if i.val = 3 then 1 else 0
    | _ => if i.val = 0 ∨ i.val = 2 ∨ i.val = 3 then 1 else 0
  let v : Fin 11 → Vec 10 := fun t i =>
    match t.val with
    | 0 => if i.val = 5 then 1 else 0
    | 1 => if i.val = 5 ∨ i.val = 6 ∨ i.val = 7 then 1 else 0
    | 2 => if i.val = 5 ∨ i.val = 6 ∨ i.val = 8 then 1 else 0
    | 3 => if i.val = 5 ∨ i.val = 8 then 1 else 0
    | 4 => if i.val = 5 ∨ i.val = 6 ∨ i.val = 8 ∨ i.val = 9 then 1 else 0
    | 5 => if i.val = 5 then 1 else 0
    | 6 => if i.val = 5 ∨ i.val = 6 then 1 else 0
    | 7 => if i.val = 5 ∨ i.val = 7 then 1 else 0
    | 8 => if i.val = 8 then 1 else 0
    | 9 => if i.val = 7 then 1 else 0
    | _ => if i.val = 6 ∨ i.val = 7 then 1 else 0
  let coeff : Fin 5 → Fin 11 → ZMod 2 := fun j t =>
    match j.val with
    | 0 => if t.val = 5 then 1 else 0
    | 1 => if t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 8 then 1 else 0
    | 2 => if t.val = 1 ∨ t.val = 7 ∨ t.val = 9 ∨ t.val = 10 then 1 else 0
    | 3 => if t.val = 1 ∨ t.val = 2 ∨ t.val = 5 ∨ t.val = 6 ∨ t.val = 10 then 1 else 0
    | _ => if t.val < 8 then 1 else 0
  refine hasDepth1QMC_of_bilinear (truncMul 5) u v coeff fun x j => ?_
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  have h10 : ∀ (f : Fin 10 → ZMod 2), ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f => by
    simp [Fin.sum_univ_succ, add_assoc]
  have h11 : ∀ (f : Fin 11 → ZMod 2), ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := fun f => by
    simp [Fin.sum_univ_succ, add_assoc]
  have h5 : ∀ (f : Fin 5 → ZMod 2), ∑ i : Fin 5, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by
    simp [Fin.sum_univ_succ, add_assoc]
  have hu0 : u 0 ⬝ᵥ x = x 4 := by simp [dotProduct, h10, u]
  have hu1 : u 1 ⬝ᵥ x = x 0 + x 1 + x 2 + x 3 := by simp [dotProduct, h10, u]
  have hu2 : u 2 ⬝ᵥ x = x 0 := by simp [dotProduct, h10, u]
  have hu3 : u 3 ⬝ᵥ x = x 1 := by simp [dotProduct, h10, u]
  have hu4 : u 4 ⬝ᵥ x = x 0 := by simp [dotProduct, h10, u]
  have hu5 : u 5 ⬝ᵥ x = x 0 := by simp [dotProduct, h10, u]
  have hu6 : u 6 ⬝ᵥ x = x 0 + x 1 + x 2 := by simp [dotProduct, h10, u]
  have hu7 : u 7 ⬝ᵥ x = x 0 + x 1 + x 3 := by simp [dotProduct, h10, u]
  have hu8 : u 8 ⬝ᵥ x = x 0 + x 1 := by simp [dotProduct, h10, u]
  have hu9 : u 9 ⬝ᵥ x = x 3 := by simp [dotProduct, h10, u]
  have hu10 : u 10 ⬝ᵥ x = x 0 + x 2 + x 3 := by simp [dotProduct, h10, u]
  have hv0 : v 0 ⬝ᵥ x = x 5 := by simp [dotProduct, h10, v]
  have hv1 : v 1 ⬝ᵥ x = x 5 + x 6 + x 7 := by simp [dotProduct, h10, v]
  have hv2 : v 2 ⬝ᵥ x = x 5 + x 6 + x 8 := by simp [dotProduct, h10, v]
  have hv3 : v 3 ⬝ᵥ x = x 5 + x 8 := by simp [dotProduct, h10, v]
  have hv4 : v 4 ⬝ᵥ x = x 5 + x 6 + x 8 + x 9 := by simp [dotProduct, h10, v]
  have hv5 : v 5 ⬝ᵥ x = x 5 := by simp [dotProduct, h10, v]
  have hv6 : v 6 ⬝ᵥ x = x 5 + x 6 := by simp [dotProduct, h10, v]
  have hv7 : v 7 ⬝ᵥ x = x 5 + x 7 := by simp [dotProduct, h10, v]
  have hv8 : v 8 ⬝ᵥ x = x 8 := by simp [dotProduct, h10, v]
  have hv9 : v 9 ⬝ᵥ x = x 7 := by simp [dotProduct, h10, v]
  have hv10 : v 10 ⬝ᵥ x = x 6 + x 7 := by simp [dotProduct, h10, v]
  rw [h11]; simp only [truncMul, h5]
  fin_cases j
  · dsimp only
    simp [coeff, hu5, hv5]
  · dsimp only
    simp only [coeff]
    simp [hu2, hv2, hu3, hv3, hu5, hv5, hu8, hv8]
    calc x 0 * (x 5 + x 6 + x 8) + x 1 * (x 5 + x 8) + x 0 * x 5 + (x 0 + x 1) * x 8
        = x 0 * x 6 + x 1 * x 5 + 2 * (x 0 * x 5 + x 0 * x 8 + x 1 * x 8) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  · dsimp only
    simp only [coeff]
    simp [hu1, hv1, hu7, hv7, hu9, hv9, hu10, hv10]
    calc (x 0 + x 1 + x 2 + x 3) * (x 5 + x 6 + x 7) + (x 0 + x 1 + x 3) * (x 5 + x 7) +
          x 3 * x 7 + (x 0 + x 2 + x 3) * (x 6 + x 7)
        = x 0 * x 7 + x 1 * x 6 + x 2 * x 5 +
          2 * (x 0 * x 5 + x 0 * x 6 + x 0 * x 7 + x 1 * x 5 + x 1 * x 7 +
               x 2 * x 6 + x 2 * x 7 + x 3 * x 5 + x 3 * x 6 + x 3 * x 7 + x 3 * x 7) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  · dsimp only
    simp only [coeff]
    simp [hu1, hv1, hu2, hv2, hu5, hv5, hu6, hv6, hu10, hv10]
    calc (x 0 + x 1 + x 2 + x 3) * (x 5 + x 6 + x 7) + x 0 * (x 5 + x 6 + x 8) +
          x 0 * x 5 + (x 0 + x 1 + x 2) * (x 5 + x 6) + (x 0 + x 2 + x 3) * (x 6 + x 7)
        = x 0 * x 8 + x 1 * x 7 + x 2 * x 6 + x 3 * x 5 +
          2 * (x 0 * x 5 + x 0 * x 5 + x 0 * x 6 + x 0 * x 6 + x 0 * x 7 +
               x 1 * x 5 + x 1 * x 6 + x 2 * x 5 + x 2 * x 6 + x 2 * x 7 +
               x 3 * x 6 + x 3 * x 7) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  · dsimp only
    simp only [coeff]
    simp [hu0, hv0, hu1, hv1, hu2, hv2, hu3, hv3, hu4, hv4, hu5, hv5, hu6, hv6, hu7, hv7]
    calc x 4 * x 5 + (x 0 + x 1 + x 2 + x 3) * (x 5 + x 6 + x 7) + x 0 * (x 5 + x 6 + x 8) +
          x 1 * (x 5 + x 8) + x 0 * (x 5 + x 6 + x 8 + x 9) + x 0 * x 5 +
          (x 0 + x 1 + x 2) * (x 5 + x 6) + (x 0 + x 1 + x 3) * (x 5 + x 7)
        = x 0 * x 9 + x 1 * x 8 + x 2 * x 7 + x 3 * x 6 + x 4 * x 5 +
          2 * (x 0 * x 5 + x 0 * x 5 + x 0 * x 5 + x 0 * x 6 + x 0 * x 6 + x 0 * x 7 + x 0 * x 8 +
               x 1 * x 5 + x 1 * x 5 + x 1 * x 6 + x 1 * x 7 +
               x 2 * x 5 + x 2 * x 6 + x 3 * x 5 + x 3 * x 7) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]

/-- Reorder `Vec (2 * n + 2)` to `Vec (2 * (n + 1))` by placing `(a_n, b_n)` at indices `n` and `2n + 1`. -/
def truncMulReorderLin (n : ℕ) : Vec (2 * n + 2) →ₗ[ZMod 2] Vec (2 * (n + 1)) where
  toFun v idx :=
    if h1 : idx.val < n then v ⟨idx.val, by omega⟩
    else if h2 : idx.val = n then v ⟨2 * n, by omega⟩
    else if h3 : idx.val < 2 * n + 1 then v ⟨idx.val - 1, by omega⟩
    else v ⟨2 * n + 1, by omega⟩
  map_add' x y := by ext idx; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' c x := by ext idx; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

/-- **General Inductive `+2` Lower Bound on Truncated Polynomial Multiplication (`mc_truncMul_step`):**
For EVERY `n ≥ 1`, eliminating `(a_n, b_n)` via `circuit_elim_subspace` kills 2 AND gates without
touching `c₀, …, c_{n-1}`, proving unconditionally:
`MC(TruncMul_{n+1}) ≥ MC(TruncMul_n) + 2`. -/
theorem mc_truncMul_step (n : ℕ) (hn : 1 ≤ n) (B : ℕ)
    (hB : ∀ C : MCCircuit (2 * n) n, C.computes (truncMul n) → B ≤ C.mcSize) :
    ∀ C : MCCircuit (2 * (n + 1)) (n + 1), C.computes (truncMul (n + 1)) → B + 2 ≤ C.mcSize := by
  intro C hC
  let C₁ : MCCircuit (2 * n + 2) (n + 1) := C.compLinear (truncMulReorderLin n)
  have hC₁ : C₁.computes (fun k v => truncMul (n + 1) k (truncMulReorderLin n v)) :=
    C.compLinear_computes (truncMulReorderLin n) hC
  let F₀ : Fin (n + 1) → BFun (2 * n) := fun k x =>
    if hk : k.val < n then truncMul n ⟨k.val, hk⟩ x
    else ∑ i : Fin n, if h : 1 ≤ i.val then
      x ⟨i.val, by omega⟩ * x ⟨n + (n - i.val), by omega⟩
    else 0
  let T : Fin (n + 1) → Fin 2 → BFun (2 * n) := fun k t x =>
    if k.val < n then 0
    else if t = 0 then x ⟨n, by omega⟩ else x ⟨0, by omega⟩
  have hlin : ∀ (k : Fin (n + 1)) (x : Vec (2 * n)) (z : Vec 2),
      truncMul (n + 1) k (truncMulReorderLin n (Fin.append x z)) =
      F₀ k x + ∑ t : Fin 2, z t * T k t x := by
    intro k x z
    by_cases hk : k.val < n
    · simp only [F₀, T, hk, ↓reduceDIte, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
      simp only [truncMul]
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last n).val ≤ k.val := by simp; omega
      simp only [hlast, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_castSucc]
      by_cases hik : i.val ≤ k.val
      · simp only [hik, ↓reduceDIte]
        have hi_lt : i.val < n := by omega
        have hj_lt : (n + 1) + (k.val - i.val) < 2 * n + 1 := by omega
        have hj_gt : ¬ (n + 1) + (k.val - i.val) < n := by omega
        have hj_ne : (n + 1) + (k.val - i.val) ≠ n := by omega
        simp only [truncMulReorderLin, LinearMap.coe_mk, AddHom.coe_mk, hi_lt, hj_lt, hj_gt, hj_ne,
          ↓reduceDIte]
        have h1 : Fin.append x z ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩ :=
          Fin.append_left x z ⟨i.val, by omega⟩
        have h2 : Fin.append x z ⟨(n + 1) + (k.val - i.val) - 1, by omega⟩ =
            x ⟨n + (k.val - i.val), by omega⟩ := by
          convert Fin.append_left x z ⟨n + (k.val - i.val), by omega⟩ using 2
          ext; dsimp; omega
        rw [h1, h2]
      · simp only [hik, ↓reduceDIte]
    · have hk_eq : k.val = n := by omega
      simp only [F₀, T, hk, ↓reduceDIte, ↓reduceIte, Fin.sum_univ_two]
      simp only [truncMul, hk_eq]
      rw [Fin.sum_univ_castSucc]
      have hnle : (Fin.last n).val ≤ n := by simp
      simp only [hnle, ↓reduceDIte]
      have htermn : truncMulReorderLin n (Fin.append x z) ⟨(Fin.last n).val, by omega⟩ *
          truncMulReorderLin n (Fin.append x z) ⟨n + 1 + (n - (Fin.last n).val), by omega⟩ =
          z 0 * x ⟨n, by omega⟩ := by
        simp only [Fin.val_last]
        have hn1 : ¬ n < n := by omega
        have hn2 : ¬ n + 1 + (n - n) < n := by omega
        have hn3 : n + 1 + (n - n) ≠ n := by omega
        have hn4 : n + 1 + (n - n) < 2 * n + 1 := by omega
        simp only [truncMulReorderLin, LinearMap.coe_mk, AddHom.coe_mk, hn1, hn2, hn3, hn4,
          ↓reduceDIte]
        have ha : Fin.append x z ⟨2 * n, by omega⟩ = z 0 := by
          convert Fin.append_right x z 0 using 2; ext; simp
        have hb : Fin.append x z ⟨n + 1 + (n - n) - 1, by omega⟩ = x ⟨n, by omega⟩ := by
          convert Fin.append_left x z ⟨n, by omega⟩ using 2
          ext; dsimp; omega
        rw [ha, hb]
      rw [htermn]
      let i0 : Fin n := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hF0split : (∑ i : Fin n, if h : 1 ≤ i.val then
            x ⟨i.val, by omega⟩ * x ⟨n + (n - i.val), by omega⟩ else 0) =
          ∑ i ∈ Finset.univ.erase i0, if h : 1 ≤ i.val then
            x ⟨i.val, by omega⟩ * x ⟨n + (n - i.val), by omega⟩ else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have h0 : ¬ 1 ≤ i0.val := by simp [i0]
        simp only [h0, ↓reduceDIte, zero_add]
      rw [hF0split]
      have hterm0 : (if h : (Fin.castSucc i0).val ≤ n then
          truncMulReorderLin n (Fin.append x z) ⟨(Fin.castSucc i0).val, by omega⟩ *
          truncMulReorderLin n (Fin.append x z) ⟨n + 1 + (n - (Fin.castSucc i0).val), by omega⟩ else 0) =
          z 1 * x ⟨0, by omega⟩ := by
        have hle : (Fin.castSucc i0).val ≤ n := by simp [i0]
        simp only [Fin.val_castSucc, i0, Nat.zero_le, ↓reduceDIte]
        have hlt0 : 0 < n := by omega
        have h2n1 : ¬ n + 1 + (n - 0) < n := by omega
        have h2n2 : n + 1 + (n - 0) ≠ n := by omega
        have h2n3 : ¬ n + 1 + (n - 0) < 2 * n + 1 := by omega
        simp only [truncMulReorderLin, LinearMap.coe_mk, AddHom.coe_mk, hlt0, h2n1, h2n2, h2n3,
          ↓reduceDIte]
        have ha : Fin.append x z ⟨0, by omega⟩ = x ⟨0, by omega⟩ :=
          Fin.append_left x z ⟨0, by omega⟩
        have hb : Fin.append x z ⟨2 * n + 1, by omega⟩ = z 1 := by
          convert Fin.append_right x z 1 using 2; ext; simp
        rw [ha, hb, mul_comm]
      rw [hterm0]
      have hmid : (∑ i ∈ Finset.univ.erase i0,
          if h : (Fin.castSucc i).val ≤ n then
            truncMulReorderLin n (Fin.append x z) ⟨(Fin.castSucc i).val, by omega⟩ *
            truncMulReorderLin n (Fin.append x z) ⟨n + 1 + (n - (Fin.castSucc i).val), by omega⟩
          else 0) =
          ∑ i ∈ Finset.univ.erase i0, if h : 1 ≤ i.val then
            x ⟨i.val, by omega⟩ * x ⟨n + (n - i.val), by omega⟩ else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hine : i ≠ i0 := Finset.ne_of_mem_erase hi
        have hi1 : 1 ≤ i.val := by
          have : i.val ≠ 0 := fun h => hine (Fin.ext h)
          omega
        have hle : (Fin.castSucc i).val ≤ n := by simp
        simp only [Fin.val_castSucc, hi1, ↓reduceDIte]
        have hle' : i.val ≤ n := by omega
        simp only [hle', ↓reduceDIte]
        have hi_lt : i.val < n := i.isLt
        have hj_gt : ¬ n + 1 + (n - i.val) < n := by omega
        have hj_ne : n + 1 + (n - i.val) ≠ n := by omega
        have hj_lt : n + 1 + (n - i.val) < 2 * n + 1 := by omega
        simp only [truncMulReorderLin, LinearMap.coe_mk, AddHom.coe_mk, hi_lt, hj_gt, hj_ne, hj_lt,
          ↓reduceDIte]
        have h1 : Fin.append x z ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩ :=
          Fin.append_left x z ⟨i.val, by omega⟩
        have h2 : Fin.append x z ⟨n + 1 + (n - i.val) - 1, by omega⟩ =
            x ⟨n + (n - i.val), by omega⟩ := by
          convert Fin.append_left x z ⟨n + (n - i.val), by omega⟩ using 2
          ext; dsimp; omega
        rw [h1, h2]
      rw [hmid]
      have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h1ne0, ↓reduceIte]
      ring
  have hinj : ∀ v : Vec 2, v ≠ 0 → ∃ (k₀ : Fin (n + 1)) (x₁ x₂ : Vec (2 * n)),
      (∑ t : Fin 2, v t * T k₀ t x₁) ≠ (∑ t : Fin 2, v t * T k₀ t x₂) := by
    intro v hv
    refine ⟨Fin.last n, 0, ?_⟩
    by_cases hv0 : v 0 = 1
    · refine ⟨Pi.single ⟨n, by omega⟩ 1, ?_⟩
      simp only [T, Fin.val_last, lt_self_iff_false, ↓reduceIte, Fin.sum_univ_two,
        Pi.zero_apply, mul_zero, hv0, one_mul, Pi.single_apply]
      have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨n, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      simp [hne]
    · have hv0' : v 0 = 0 := by
        rcases zmod2_eq_zero_or_one (v 0) with h | h; exact h; exact (hv0 h).elim
      have hv1 : v 1 = 1 := by
        rcases zmod2_eq_zero_or_one (v 1) with h | h
        · exfalso; apply hv; ext i; fin_cases i <;> assumption
        · exact h
      refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩
      simp only [T, Fin.val_last, lt_self_iff_false, ↓reduceIte, Fin.sum_univ_two,
        Pi.zero_apply, mul_zero, hv0', zero_mul, hv1, one_mul, zero_add, Pi.single_apply]
      simp
  rcases circuit_elim_subspace 2 F₀ T hlin hinj C₁ hC₁ with ⟨hge2, f, C₂, hC₂sz, hC₂comp⟩
  let C₃ : MCCircuit (2 * n) n :=
    ⟨C₂.mcSize, C₂.program, fun j => C₂.outputs (Fin.castSucc j)⟩
  have hC₃ : C₃.computes (truncMul n) := by
    intro x j
    have h := hC₂comp x (Fin.castSucc j)
    dsimp only at h
    rw [hlin (Fin.castSucc j) x (f x)] at h
    have hjlt : (Fin.castSucc j).val < n := j.isLt
    simp only [F₀, T, hjlt, ↓reduceDIte, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero] at h
    exact h
  have hgeB : B ≤ C₃.mcSize := hB C₃ hC₃
  have hC₁sz : C₁.mcSize = C.mcSize := rfl
  change B ≤ C₂.mcSize at hgeB
  omega

/-- Inductive multi-step corollary: any base lower bound `MC(TruncMul_k) ≥ B` (`k ≥ 1`)
automatically lifts to `MC(TruncMul_n) ≥ B + 2 * (n - k)` for all `n ≥ k`. -/
theorem mc_truncMul_ge_of_base (k B : ℕ) (hk : 1 ≤ k)
    (hB : ∀ C : MCCircuit (2 * k) k, C.computes (truncMul k) → B ≤ C.mcSize) :
    ∀ (d : ℕ) (C : MCCircuit (2 * (k + d)) (k + d)),
      C.computes (truncMul (k + d)) → B + 2 * d ≤ C.mcSize := by
  intro d
  induction d with
  | zero => intro C hC; simpa using hB C hC
  | succ d ih =>
    intro C hC
    have hstep := mc_truncMul_step (k + d) (by omega) (B + 2 * d) ih C hC
    omega

/-- **Target B Lower Bound (`MC(TruncMul₅) ≥ 10`, conditional on `MC(TruncMul₄) ≥ 8`
given `h4 : MC(TruncMul₄) ≥ 8`):** Unconditional 1-line lift from `n = 4` to `n = 5`! -/
theorem mc_truncMul5_ge_10_of_truncMul4
    (h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize)
    (C : MCCircuit 10 5) (hC : C.computes (truncMul 5)) : 10 ≤ C.mcSize :=
  mc_truncMul_step 4 (by omega) 8 h4 C hC

/-- **Infinite-Family Lift (`MC(TruncMul_n) ≥ 2n` for all `n ≥ 4`, given `h4 : MC(TruncMul₄) ≥ 8`):** -/
theorem mc_truncMul_ge_two_mul_of_truncMul4
    (h4 : ∀ C : MCCircuit 8 4, C.computes (truncMul 4) → 8 ≤ C.mcSize)
    (n : ℕ) (hn : 4 ≤ n) (C : MCCircuit (2 * n) n) (hC : C.computes (truncMul n)) :
    2 * n ≤ C.mcSize := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 4 + d := ⟨n - 4, by omega⟩
  have h := mc_truncMul_ge_of_base 4 8 (by omega) h4 d C hC
  omega

/-- Any matrix `M : Matrix (Fin n) (Fin n) (ZMod 2)` with an explicit left inverse `Minv * M = 1`
has full rank `n ≤ M.rank`. -/
lemma matrix_rank_ge_of_left_inv {n : ℕ} (M Minv : Matrix (Fin n) (Fin n) (ZMod 2))
    (hinv : Minv * M = 1) : n ≤ M.rank := by
  have hli : LinearIndependent (ZMod 2)
      (fun k : Fin n => (⟨M.mulVec (Pi.single k 1), LinearMap.mem_range_self M.mulVecLin _⟩ :
        LinearMap.range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]; intro w hw
    have hmv : M.mulVec w = 0 := by
      have h := congr_arg Subtype.val hw
      ext r; have hr := congr_fun h r
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_comm] using hr
    have hw0 : w = 0 := by
      calc w = (1 : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec w := (Matrix.one_mulVec w).symm
        _ = (Minv * M).mulVec w := by rw [hinv]
        _ = Minv.mulVec (M.mulVec w) := (Matrix.mulVec_mulVec w Minv M).symm
        _ = Minv.mulVec 0 := by rw [hmv]
        _ = 0 := Matrix.mulVec_zero _
    intro k; exact congr_fun hw0 k
  simpa [Matrix.rank, Fintype.card_fin] using hli.fintype_card_le_finrank

/-- Standalone base lower bound `MC(TruncMul₃) ≥ 5` (self-contained, using explicit 6×6 inverses). -/
theorem mc_truncMul3_ge_5 (C : MCCircuit 6 3) (hC : C.computes (truncMul 3)) : 5 ≤ C.mcSize := by
  by_contra hlt
  have hle : C.mcSize ≤ 4 := by omega
  have ht0 : truncMul 3 0 = (fun x : Vec 6 => x 0 * x 3) := by
    ext x; simp [truncMul]
  have ht1 : truncMul 3 1 = (fun x : Vec 6 => x 0 * x 4) + (fun x : Vec 6 => x 1 * x 3) := by
    ext x; simp [truncMul, Fin.sum_univ_three]
  have ht2 : truncMul 3 2 = (fun x : Vec 6 => x 0 * x 5) +
      ((fun x : Vec 6 => x 1 * x 4) + (fun x : Vec 6 => x 2 * x 3)) := by
    ext x; simp [truncMul, Fin.sum_univ_three]; ring
  have hQ : ∀ j : Fin 3, IsQuad (truncMul 3 j) := by
    intro j; fin_cases j
    · change IsQuad (truncMul 3 0); rw [ht0]; exact isQuad_coord_mul 0 3
    · change IsQuad (truncMul 3 1); rw [ht1]; exact isQuad_add (isQuad_coord_mul 0 4) (isQuad_coord_mul 1 3)
    · change IsQuad (truncMul 3 2); rw [ht2]
      exact isQuad_add (isQuad_coord_mul 0 5) (isQuad_add (isQuad_coord_mul 1 4) (isQuad_coord_mul 2 3))
  have hPM : ∀ j : Fin 3, polarMat (truncMul 3 j) =
      match j with
      | 0 => Matrix.of ![![0,0,0,1,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0]]
      | 1 => Matrix.of ![![0,0,0,0,1,0],![0,0,0,1,0,0],![0,0,0,0,0,0],![0,1,0,0,0,0],![1,0,0,0,0,0],![0,0,0,0,0,0]]
      | 2 => Matrix.of ![![0,0,0,0,0,1],![0,0,0,0,1,0],![0,0,0,1,0,0],![0,0,1,0,0,0],![0,1,0,0,0,0],![1,0,0,0,0,0]] := by
    intro j; fin_cases j
    · change polarMat (truncMul 3 0) = _
      rw [ht0, polarMat_coord_mul]; ext r c; fin_cases r <;> fin_cases c <;> decide
    · change polarMat (truncMul 3 1) = _
      rw [ht1, polarMat_add, polarMat_coord_mul, polarMat_coord_mul]
      ext r c; fin_cases r <;> fin_cases c <;> decide
    · change polarMat (truncMul 3 2) = _
      rw [ht2, polarMat_add, polarMat_add, polarMat_coord_mul, polarMat_coord_mul, polarMat_coord_mul]
      ext r c; fin_cases r <;> fin_cases c <;> decide
  have hout : outDim (truncMul 3) = 3 := by
    have hli : LinearIndependent (ZMod 2) (fun j : Fin 3 => polarMat (truncMul 3 j)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h03 := congr_fun (congr_fun hc 0) 3
      have h04 := congr_fun (congr_fun hc 0) 4
      have h05 := congr_fun (congr_fun hc 0) 5
      simp only [Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply, hPM] at h03 h04 h05
      have hc0 : c 0 = 0 := by simpa using h03
      have hc1 : c 1 = 0 := by simpa using h04
      have hc2 : c 2 = 0 := by simpa using h05
      intro i; fin_cases i <;> assumption
    rw [outDim, finrank_span_eq_card hli, Fintype.card_fin]
  have hqmc4 : HasDepth1QMC (truncMul 3) 4 := by
    have h := slack1_rigidity_d_le_4 hQ (by omega) C hC (by omega)
    rwa [hout] at h
  rcases (hasDepth1QMC_iff_polarMat_span hQ).mp hqmc4 with ⟨u, v, hspan⟩
  have hmem : ∀ j : Fin 3, ∃ c : Fin 4 → ZMod 2,
      polarMat (truncMul 3 j) = ∑ t : Fin 4, c t • wedgeMat (u t) (v t) := by
    intro j; have hj := hspan j; rw [Submodule.mem_span_range_iff_exists_fun] at hj
    rcases hj with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  rcases hmem 0 with ⟨c₀, hc₀⟩
  rcases hmem 1 with ⟨c₁, hc₁⟩
  rcases hmem 2 with ⟨c₂, hc₂⟩
  have hrk_wt : ∀ a : Fin 4 → ZMod 2,
      (∑ t : Fin 4, a t • wedgeMat (u t) (v t)).rank ≤
      2 * (Finset.univ.filter (fun t : Fin 4 => a t ≠ 0)).card := by
    intro a
    have hsum : ∑ t : Fin 4, a t • wedgeMat (u t) (v t) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin 4 => a t ≠ 0), wedgeMat (u t) (v t) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin 4 => a t ≠ 0)]
      have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin 4 => ¬ a t ≠ 0), a t • wedgeMat (u t) (v t) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        simp only [Finset.mem_filter, not_not] at ht; simp [ht.2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.mem_filter] at ht
      rcases zmod2_eq_zero_or_one (a t) with h | h; exact (ht.2 h).elim; simp [h]
    rw [hsum]
    induction (Finset.univ.filter (fun t : Fin 4 => a t ≠ 0)) using Finset.induction with
    | empty =>
      have hrg : (Matrix.mulVecLin (0 : Matrix (Fin 6) (Fin 6) (ZMod 2))).range = ⊥ := by
        ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.zero_mulVec,
          Submodule.mem_bot, exists_const]; exact eq_comm
      rw [Finset.sum_empty, Matrix.rank, hrg, finrank_bot, Finset.card_empty, mul_zero]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
      calc (wedgeMat (u x) (v x) + ∑ t ∈ s, wedgeMat (u t) (v t)).rank
          ≤ (wedgeMat (u x) (v x)).rank + (∑ t ∈ s, wedgeMat (u t) (v t)).rank :=
            matrix_rank_add_le _ _
        _ ≤ 2 + 2 * s.card := Nat.add_le_add (wedgeMat_rank_le_two _ _) ih
        _ = 2 * (s.card + 1) := by omega
  have hrk6 : ∀ a b : ZMod 2,
      6 ≤ (polarMat (truncMul 3 2) + a • polarMat (truncMul 3 0) + b • polarMat (truncMul 3 1)).rank := by
    intro a b
    let M : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
      polarMat (truncMul 3 2) + a • polarMat (truncMul 3 0) + b • polarMat (truncMul 3 1)
    let Minv : Matrix (Fin 6) (Fin 6) (ZMod 2) := fun r c =>
      match r.val, c.val with
      | 0, 5 | 1, 4 | 2, 3 | 3, 2 | 4, 1 | 5, 0 => 1
      | 1, 5 | 2, 4 | 4, 2 | 5, 1 => b
      | 2, 5 | 5, 2 => a + b
      | _, _ => 0
    have hMval : ∀ r c : Fin 6, M r c =
        match r.val, c.val with
        | 0, 5 | 1, 4 | 2, 3 | 3, 2 | 4, 1 | 5, 0 => 1
        | 0, 4 | 1, 3 | 3, 1 | 4, 0 => b
        | 0, 3 | 3, 0 => a
        | _, _ => 0 := by
      intro r c; dsimp only [M]; rw [hPM 0, hPM 1, hPM 2]
      fin_cases r <;> fin_cases c <;> simp
    have hinv : Minv * M = 1 := by
      have hdec : ∀ (a b : ZMod 2) (r c : Fin 6),
          (∑ k : Fin 6,
            (match r.val, k.val with
              | 0, 5 | 1, 4 | 2, 3 | 3, 2 | 4, 1 | 5, 0 => (1 : ZMod 2)
              | 1, 5 | 2, 4 | 4, 2 | 5, 1 => b
              | 2, 5 | 5, 2 => a + b
              | _, _ => 0) *
            (match k.val, c.val with
              | 0, 5 | 1, 4 | 2, 3 | 3, 2 | 4, 1 | 5, 0 => (1 : ZMod 2)
              | 0, 4 | 1, 3 | 3, 1 | 4, 0 => b
              | 0, 3 | 3, 0 => a
              | _, _ => 0)) = (if r = c then (1 : ZMod 2) else 0) := by decide
      ext r c; rw [Matrix.mul_apply]
      have hsum : ∑ k : Fin 6, Minv r k * M k c =
          ∑ k : Fin 6, Minv r k * (match k.val, c.val with
            | 0, 5 | 1, 4 | 2, 3 | 3, 2 | 4, 1 | 5, 0 => 1
            | 0, 4 | 1, 3 | 3, 1 | 4, 0 => b
            | 0, 3 | 3, 0 => a
            | _, _ => 0) :=
        Finset.sum_congr rfl fun k _ => by rw [hMval k c]
      rw [hsum]
      exact hdec a b r c
    exact matrix_rank_ge_of_left_inv M Minv hinv
  have hrk4 : ∀ a : ZMod 2,
      4 ≤ (polarMat (truncMul 3 1) + a • polarMat (truncMul 3 0)).rank := by
    intro a
    refine pf4_eq_one_imp_rank_ge_4 _
      (fun i => by simp [polarMat_diag])
      (fun i j => by
        have h1 : polarMat (truncMul 3 1) i j = polarMat (truncMul 3 1) j i := by
          have := congr_fun (congr_fun (polarMat_transpose (truncMul 3 1)) i) j
          simpa [Matrix.transpose_apply] using this.symm
        have h0 : polarMat (truncMul 3 0) i j = polarMat (truncMul 3 0) j i := by
          have := congr_fun (congr_fun (polarMat_transpose (truncMul 3 0)) i) j
          simpa [Matrix.transpose_apply] using this.symm
        simp only [Matrix.add_apply, Matrix.smul_apply, h1, h0])
      0 1 3 4 ?_
    rw [hPM 0, hPM 1]; revert a; decide
  have hc0_ne : c₀ ≠ 0 := by
    intro h0; rw [h0] at hc₀
    have h03 := congr_fun (congr_fun hc₀ 0) 3
    rw [hPM 0] at h03
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Matrix.zero_apply] at h03
    revert h03; decide
  have hw6 : ∀ a b : ZMod 2, 3 ≤ (Finset.univ.filter (fun t : Fin 4 => (c₂ + a • c₀ + b • c₁) t ≠ 0)).card := by
    intro a b
    have h6 := hrk6 a b
    have heq : polarMat (truncMul 3 2) + a • polarMat (truncMul 3 0) + b • polarMat (truncMul 3 1) =
        ∑ t : Fin 4, (c₂ + a • c₀ + b • c₁) t • wedgeMat (u t) (v t) := by
      rw [hc₂, hc₀, hc₁, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_smul]
    rw [heq] at h6
    have hle' := hrk_wt (c₂ + a • c₀ + b • c₁)
    omega
  have hw4 : ∀ a : ZMod 2, 2 ≤ (Finset.univ.filter (fun t : Fin 4 => (c₁ + a • c₀) t ≠ 0)).card := by
    intro a
    have h4 := hrk4 a
    have heq : polarMat (truncMul 3 1) + a • polarMat (truncMul 3 0) =
        ∑ t : Fin 4, (c₁ + a • c₀) t • wedgeMat (u t) (v t) := by
      rw [hc₁, hc₀, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_smul]
    rw [heq] at h4
    have hle' := hrk_wt (c₁ + a • c₀)
    omega
  have hno : ∀ (v₀ v₁ v₂ : Fin 4 → ZMod 2), v₀ ≠ 0 →
      (∀ a : ZMod 2, 2 ≤ (Finset.univ.filter (fun t : Fin 4 => (v₁ + a • v₀) t ≠ 0)).card) →
      (∀ a b : ZMod 2, 3 ≤ (Finset.univ.filter (fun t : Fin 4 => (v₂ + a • v₀ + b • v₁) t ≠ 0)).card) →
      False := by
    intro v₀ v₁ v₂ hv0 h1 h2
    let S := Finset.univ.filter (fun t : Fin 4 => v₀ t ≠ 0 ∨ v₁ t ≠ 0)
    have hS3 : 3 ≤ S.card := by
      by_contra hlt3
      have hS2 : S.card ≤ 2 := by omega
      have hv1_sub : Finset.univ.filter (fun t : Fin 4 => v₁ t ≠ 0) ⊆ S := by
        intro t ht; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact Or.inr ht
      have hv1_ge2 := h1 0
      simp only [zero_smul, add_zero] at hv1_ge2
      have hv1_eq : Finset.univ.filter (fun t : Fin 4 => v₁ t ≠ 0) = S :=
        Finset.eq_of_subset_of_card_le hv1_sub (by omega)
      have hv0_ne : ∃ t₀ : Fin 4, v₀ t₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv0 (funext h)
      rcases hv0_ne with ⟨t₀, ht₀⟩
      have ht0_S : t₀ ∈ S := by simp [S, ht₀]
      have hsub2 : Finset.univ.filter (fun t : Fin 4 => (v₁ + (1 : ZMod 2) • v₀) t ≠ 0) ⊆ S.erase t₀ := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, one_smul] at ht
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro heq; subst heq
          have hv1t : v₁ t = 1 := by
            have hmem : t ∈ Finset.univ.filter (fun s : Fin 4 => v₁ s ≠ 0) := hv1_eq ▸ ht0_S
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            rcases zmod2_eq_zero_or_one (v₁ t) with h | h; exact (hmem h).elim; exact h
          have hv0t : v₀ t = 1 := by
            rcases zmod2_eq_zero_or_one (v₀ t) with h | h; exact (ht₀ h).elim; exact h
          rw [hv1t, hv0t, zmod2_add_self] at ht; exact ht rfl
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hnot; push Not at hnot; rw [hnot.1, hnot.2, add_zero] at ht; exact ht rfl
      have hcard_er : (S.erase t₀).card ≤ 1 := by rw [Finset.card_erase_of_mem ht0_S]; omega
      have hcard_1 := Finset.card_le_card hsub2
      have := h1 1
      omega
    let ind : ZMod 2 → ℕ := fun z => if z ≠ 0 then 1 else 0
    have hrow : ∀ a b : ZMod 2, 3 ≤ ∑ t : Fin 4, ind ((v₂ + a • v₀ + b • v₁) t) := by
      intro a b
      have hcard : (Finset.univ.filter (fun t : Fin 4 => (v₂ + a • v₀ + b • v₁) t ≠ 0)).card =
          ∑ t : Fin 4, ind ((v₂ + a • v₀ + b • v₁) t) := by
        rw [Finset.card_filter]
      rw [← hcard]; exact h2 a b
    have hsum_ge : 12 ≤ ∑ p : ZMod 2 × ZMod 2, ∑ t : Fin 4, ind ((v₂ + p.1 • v₀ + p.2 • v₁) t) := by
      calc 12 = ∑ _p : ZMod 2 × ZMod 2, (3 : ℕ) := by decide
        _ ≤ _ := Finset.sum_le_sum fun p _ => hrow p.1 p.2
    rw [Finset.sum_comm] at hsum_ge
    have hcol : ∀ t : Fin 4,
        (∑ p : ZMod 2 × ZMod 2, ind ((v₂ + p.1 • v₀ + p.2 • v₁) t)) ≤ if t ∈ S then 2 else 4 := by
      intro t
      by_cases ht : t ∈ S
      · simp only [ht, ↓reduceIte]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind]
        generalize v₂ t = z2; generalize v₀ t = z0 at ht ⊢; generalize v₁ t = z1 at ht ⊢
        revert z2 z0 z1 ht; decide
      · simp only [ht, ↓reduceIte]
        calc ∑ p : ZMod 2 × ZMod 2, ind ((v₂ + p.1 • v₀ + p.2 • v₁) t)
            ≤ ∑ _p : ZMod 2 × ZMod 2, (1 : ℕ) := Finset.sum_le_sum fun p _ => by dsimp [ind]; split_ifs <;> omega
          _ = 4 := by decide
    have hsum_le : (∑ t : Fin 4, ∑ p : ZMod 2 × ZMod 2, ind ((v₂ + p.1 • v₀ + p.2 • v₁) t)) ≤
        ∑ t : Fin 4, (if t ∈ S then (2 : ℕ) else 4) := Finset.sum_le_sum fun t _ => hcol t
    have hSsum : (∑ t : Fin 4, (if t ∈ S then (2 : ℕ) else 4)) = 2 * S.card + 4 * (4 - S.card) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin 4 => t ∈ S)]
      have hA : (∑ t ∈ Finset.univ.filter (fun t : Fin 4 => t ∈ S), if t ∈ S then (2 : ℕ) else 4) = 2 * S.card := by
        have hfilt : Finset.univ.filter (fun t : Fin 4 => t ∈ S) = S := by ext t; simp
        rw [hfilt]
        calc ∑ t ∈ S, (if t ∈ S then (2 : ℕ) else 4)
            = ∑ _t ∈ S, (2 : ℕ) := Finset.sum_congr rfl fun t ht => by simp [ht]
          _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hB : (∑ t ∈ Finset.univ.filter (fun t : Fin 4 => t ∉ S), if t ∈ S then (2 : ℕ) else 4) =
          4 * (4 - S.card) := by
        have hcard : (Finset.univ.filter (fun t : Fin 4 => t ∉ S)).card = 4 - S.card := by
          have hdisj : Disjoint (Finset.univ.filter (fun t : Fin 4 => t ∈ S))
              (Finset.univ.filter (fun t : Fin 4 => t ∉ S)) :=
            Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          have hunion : Finset.univ.filter (fun t : Fin 4 => t ∈ S) ∪
              Finset.univ.filter (fun t : Fin 4 => t ∉ S) = Finset.univ := by
            ext t; simp [em]
          have htot := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
          have hfilt : Finset.univ.filter (fun t : Fin 4 => t ∈ S) = S := by ext t; simp
          rw [hfilt] at htot
          omega
        calc ∑ t ∈ Finset.univ.filter (fun t : Fin 4 => t ∉ S), (if t ∈ S then (2 : ℕ) else 4)
            = ∑ _t ∈ Finset.univ.filter (fun t : Fin 4 => t ∉ S), (4 : ℕ) :=
              Finset.sum_congr rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2]
          _ = 4 * (4 - S.card) := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hcard]
      rw [hA, hB]
    have hSle4 : S.card ≤ 4 := by
      calc S.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ S
        _ = 4 := by decide
    omega
  exact hno c₀ c₁ c₂ hc0_ne hw4 hw6

/-- Standalone infinite-family lower bound `MC(TruncMul_n) ≥ 2n - 1` for all `n ≥ 3`. -/
theorem mc_truncMul_ge_two_mul_sub_one (n : ℕ) (hn : 3 ≤ n)
    (C : MCCircuit (2 * n) n) (hC : C.computes (truncMul n)) : 2 * n - 1 ≤ C.mcSize := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 3 + d := ⟨n - 3, by omega⟩
  have h := mc_truncMul_ge_of_base 3 5 (by omega) mc_truncMul3_ge_5 d C hC
  omega

/-- Standalone `MC(TruncMul₅) ≥ 9` (and `MC(TruncMul₅) ≥ 10` via `mc_truncMul5_ge_10_of_truncMul4`). -/
theorem mc_truncMul5_ge_9 (C : MCCircuit 10 5) (hC : C.computes (truncMul 5)) : 9 ≤ C.mcSize :=
  mc_truncMul_ge_two_mul_sub_one 5 (by omega) C hC


end Internal

end Det3MC7
