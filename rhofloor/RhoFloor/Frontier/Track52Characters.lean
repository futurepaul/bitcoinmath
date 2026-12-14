module

public import RhoFloor.Frontier.Track52Averages
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.FieldTheory.Finiteness

/-! The two quadratic algebras, the exact three-point transform and the signed column probes.
A probe consists of an injective linear frame and an independent vector of phases. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1
abbrev EisensteinQ := QuadraticAlgebra ℚ (-1) (-1)
abbrev V3 (m : ℕ) := Fin m → ZMod 3

instance f4Irred : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩
instance f4Finite : Fintype F4 := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd 1 1).symm

lemma f4_card : Fintype.card F4 = 4 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd 1 1), Fintype.card_prod, ZMod.card]

@[simp] lemma v3_card (m : ℕ) : Fintype.card (V3 m) = 3^m := by
  simp [V3, ZMod.card]

def f4Omega : F4 := ⟨0,1⟩
def f4OmegaPow (v : ZMod 3) : F4 := if v = 0 then 1 else if v = 1 then f4Omega else ⟨1,1⟩
def psiF4 (z : F4) : ℚ := if z.im = 0 then 1 else -1

lemma f4OmegaPow_add (v w : ZMod 3) : f4OmegaPow (v+w) = f4OmegaPow v * f4OmegaPow w := by
  revert v w; decide +kernel

lemma f4_double (x : F4) : x + x = 0 := by
  rcases x with ⟨a,b⟩
  revert a b; decide +kernel

lemma psiF4_add (x y : F4) : psiF4 (x+y) = psiF4 x * psiF4 y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  change (if b+d = 0 then (1:ℚ) else -1) = (if b = 0 then 1 else -1)*(if d = 0 then 1 else -1)
  revert b d; decide +kernel

lemma sum_z3 {D : Type*} [AddCommMonoid D] (f : ZMod 3 → D) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset (ZMod 3)) = {0,1,2} by decide]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

lemma psiF4_unit_sum (z : F4) :
    ∑ e : ZMod 3, psiF4 (f4OmegaPow e * z) = if z = 0 then 3 else -1 := by
  rw [sum_z3]
  rcases z with ⟨a,b⟩
  revert a b; decide +kernel

def conj (z : EisensteinQ) : EisensteinQ := star z
def normSq (z : EisensteinQ) : ℚ := QuadraticAlgebra.norm z
abbrev ofRat := algebraMap ℚ EisensteinQ
def zetaPow (v : ZMod 3) : EisensteinQ :=
  if v = 0 then 1 else if v = 1 then ⟨0,1⟩ else ⟨-1,-1⟩

lemma zetaPow_add (v w : ZMod 3) : zetaPow (v+w) = zetaPow v * zetaPow w := by
  revert v w; decide +kernel

lemma eisenstein_three_point_dft (v : ZMod 3) :
    ofRat (psiF4 (f4OmegaPow v)) =
      ofRat (-1/3) + ofRat (2/3) * zetaPow v + ofRat (2/3) * zetaPow (2*v) := by
  revert v; decide +kernel

def coeff3 (i : ZMod 3) : ℚ := if i = 0 then -1/3 else 2/3

lemma dft_weights (u v : ZMod 3) :
    normSq (ofRat (coeff3 u) * zetaPow v) = coeff3 u ^ 2 ∧
      coeff3 u ^ 2 = if u = 0 then 1/9 else 4/9 := by
  revert u v; decide +kernel

/-- The absolute Frobenius trace on a 16-element field vanishes on its four-element subfield. -/
theorem trace16_subfield_collapse {K : Type*} [Field K] [Fintype K]
    (_h : Fintype.card K = 16) (ι : F4 →+* K) (z : F4) :
    ι z + ι z ^ 2 + ι z ^ 4 + ι z ^ 8 = 0 := by
  have h : z^4 = z := by rcases z with ⟨a,b⟩; revert a b; decide +kernel
  rw [show 8 = 4*2 by rfl, pow_mul, ← map_pow ι z 4, h, add_right_comm (ι z) (ι z ^ 2) (ι z),
    ← map_add, f4_double, map_zero, zero_add, ← map_pow, ← map_add, f4_double, map_zero]

variable {m k : ℕ}

def dftF3F4 (m : ℕ) : Matrix (V3 m) (V3 m) F4 :=
  Matrix.of fun x y => f4OmegaPow (x ⬝ᵥ y)

def HasRectRankLe {I J K : Type*} [CommRing K] (r : ℕ) (A : Matrix I J K) : Prop :=
  ∃ (U : Matrix I (Fin r) K) (V : Matrix (Fin r) J K), A = U * V

def rectSparsity {I J K : Type*} [Fintype I] [Fintype J] [Zero K] [DecidableEq K]
    (A : Matrix I J K) := #{p : I × J | A p.1 p.2 ≠ 0}

abbrev Frame (m k : ℕ) := V3 k →ₗ[ZMod 3] V3 m

abbrev Good (m k : ℕ) := {a : Frame m k // Function.Injective a}
abbrev ProbeF4 (m k : ℕ) := Good m k × V3 k

def col (a : Frame m k) (i : Fin k) := a (Pi.basisFun (ZMod 3) (Fin k) i)

lemma frame_sum (a : Frame m k) (u : V3 k) : ∑ i, u i • col a i = a u := by
  simpa [col] using congrArg a ((Pi.basisFun (ZMod 3) (Fin k)).sum_repr u)

def probeSpan (a : ProbeF4 m k) := LinearMap.range a.1.val

def signedVec (M : Matrix (V3 m) (V3 m) F4) (a : Frame m k) (e : V3 k) (x : V3 m) :=
  psiF4 (∑ i, f4OmegaPow (e i) * M x (col a i))

def probeVec (M : Matrix (V3 m) (V3 m) F4) (a : ProbeF4 m k) := signedVec M a.1.val a.2

lemma psi_sum {I : Type*} (s : Finset I) (f : I → F4) :
    psiF4 (∑ i ∈ s, f i) = ∏ i ∈ s, psiF4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [psiF4]
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, psiF4_add, ih]

lemma probe_unit (M : Matrix (V3 m) (V3 m) F4) (a : ProbeF4 m k) :
    normInnerG (probeVec M a) (probeVec M a) = 1 := by
  simp only [normInnerG, probeVec, signedVec, ← psiF4_add, f4_double, avg_const]
  rfl
