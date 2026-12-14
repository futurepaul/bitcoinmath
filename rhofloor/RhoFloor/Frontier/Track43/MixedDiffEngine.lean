module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track38.BeyondDegreeCore

/-!
# Track 43 — Module 1 (`MixedDiffEngine`):
Universal Mixed-Difference & Bivector-Contraction Engine at the Degree Limit (`g = D - 1`),
Bivector-Space Dimension Bound (`dim ℬ(H) ≤ D - 2`), Exact Single-Output Pure-`D`-Blade
Infinite Family (`MC = B₂ NL = D`, `∀ D ≥ 4`), & Exact 5-Variable 4-Term Witness (`MC = 4`)

100% pure-Mathlib4 + `Track38.BeyondDegreeCore` Lean 4 formalization (`0` Era-2 shard imports;
zero custom recursion or heartbeat overrides; every public declaration depends strictly on
`[propext, Classical.choice, Quot.sound]`).

## Mathematical Attribution
- The degree-limit mixed-difference bivector-contraction lemma (`Δ_u H = ι(β_u) Ω` and
  `Δ_u Δ_v H = ι(β_u) ι(β_v) Ω` for `u, v ∈ W^⊥`) is inspired by `cave-math/geometry/sign/README.md`,
  here formalized for the first time in Lean 4 at full generality `(N, g)` together with:
  1. the universal bivector-space dimension bound `dim ℬ(H) ≤ D - 2` (`D ≥ 3`),
  2. an exact 3-term pure-`D`-blade single-output family `MC = B₂ NL = D` (`∀ D ≥ 4`),
  3. an exact 5-variable 4-term pure-4-blade witness `MC = B₂ NL = 4`, and
  4. a bivector-dimension single-output family (`∀ D ≥ 4`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track43

open scoped BigOperators Matrix
open Finset
open RhoFloor.Frontier.Track38

/-! ## Section 1.1: `PolyLt` Strict Degree Filtration & Boolean Directional Derivatives `boolDiff` -/

section PolyLtAndDiff

/-- Strict ANF degree filtration over `𝔽₂`: `PolyLt N 0 = ⊥` (zero function),
    and `PolyLt N (k + 1) = PolyLe N k` (degree `≤ k`). -/
def PolyLt (N : ℕ) : ℕ → Submodule (ZMod 2) (F2Fun N)
  | 0 => ⊥
  | k + 1 => PolyLe N k

@[simp] lemma mem_polyLt_zero_iff {N : ℕ} {f : F2Fun N} :
    f ∈ PolyLt N 0 ↔ f = 0 := Submodule.mem_bot (ZMod 2)

@[simp] lemma mem_polyLt_succ_iff {N k : ℕ} {f : F2Fun N} :
    f ∈ PolyLt N (k + 1) ↔ f ∈ PolyLe N k := Iff.rfl

lemma polyLt_mono {N d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : PolyLt N d₁ ≤ PolyLt N d₂ := by
  cases d₁ with
  | zero => exact bot_le
  | succ k₁ =>
      cases d₂ with
      | zero => omega
      | succ k₂ => exact polyLe_mono (by omega)

lemma polyLe_le_polyLt_succ {N d : ℕ} : PolyLe N d ≤ PolyLt N (d + 1) := le_rfl

lemma polyLt_mul_polyLe {N a b : ℕ} {f g : F2Fun N}
    (hf : f ∈ PolyLt N a) (hg : g ∈ PolyLe N b) : f * g ∈ PolyLt N (a + b) := by
  cases a with
  | zero =>
      rw [mem_polyLt_zero_iff] at hf
      subst hf; rw [zero_mul]; exact Submodule.zero_mem _
  | succ k =>
      have heq : k + 1 + b = (k + b) + 1 := by omega
      rw [heq, mem_polyLt_succ_iff]
      exact polyLe_mul hf hg

lemma polyLe_mul_polyLt {N a b : ℕ} {f g : F2Fun N}
    (hf : f ∈ PolyLe N a) (hg : g ∈ PolyLt N b) : f * g ∈ PolyLt N (a + b) := by
  rw [mul_comm, add_comm]
  exact polyLt_mul_polyLe hg hf

lemma polyLt_subst_quad {N d : ℕ} {f : F2Fun (N + 1)} {q : (Fin N → Bool) → Bool}
    (hf : f ∈ PolyLt (N + 1) d) (hq : (fun x => boolToZ2 (q x)) ∈ PolyLe N 2) :
    (fun x => f (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLt N (d + 1) := by
  cases d with
  | zero =>
      rw [mem_polyLt_zero_iff] at hf
      subst hf
      have hz : (fun x : Fin N → Bool => (0 : F2Fun (N + 1)) (Fin.snoc (α := fun _ => Bool) x (q x))) = 0 := rfl
      rw [hz]; exact Submodule.zero_mem _
  | succ k =>
      exact polyLe_subst_quad hf hq

/-- Boolean directional derivative `(Δ_u f)(x) = f(x ⊕ u) + f(x)` over `𝔽₂`. -/
def boolDiff {N : ℕ} (u : Fin N → Bool) (f : F2Fun N) : F2Fun N :=
  fun x => f (fun i => xor (x i) (u i)) + f x

lemma boolDiff_add {N : ℕ} (u : Fin N → Bool) (f g : F2Fun N) :
    boolDiff u (f + g) = boolDiff u f + boolDiff u g := by
  funext x; simp only [boolDiff, Pi.add_apply]; ring

lemma boolDiff_smul {N : ℕ} (u : Fin N → Bool) (c : ZMod 2) (f : F2Fun N) :
    boolDiff u (c • f) = c • boolDiff u f := by
  funext x; simp only [boolDiff, Pi.smul_apply, smul_eq_mul]; ring

lemma boolDiff_zero_fun {N : ℕ} (u : Fin N → Bool) : boolDiff u (0 : F2Fun N) = 0 := by
  funext x; simp [boolDiff]

lemma boolDiff_sum {N : ℕ} {ι : Type*} (u : Fin N → Bool) (s : Finset ι) (f : ι → F2Fun N) :
    boolDiff u (∑ i ∈ s, f i) = ∑ i ∈ s, boolDiff u (f i) := by
  funext x; simp only [boolDiff, Finset.sum_apply, Finset.sum_add_distrib]

lemma boolDiff_comm {N : ℕ} (u v : Fin N → Bool) (f : F2Fun N) :
    boolDiff u (boolDiff v f) = boolDiff v (boolDiff u f) := by
  funext x
  simp only [boolDiff]
  have hx : (fun i => xor (xor (x i) (u i)) (v i)) = (fun i => xor (xor (x i) (v i)) (u i)) := by
    funext i; cases x i <;> cases u i <;> cases v i <;> rfl
  rw [hx]; ring

lemma boolDiff_self {N : ℕ} (u : Fin N → Bool) (f : F2Fun N) :
    boolDiff u (boolDiff u f) = 0 := by
  funext x
  simp only [boolDiff, Pi.zero_apply]
  have hx : (fun i => xor (xor (x i) (u i)) (u i)) = x := by
    funext i; cases x i <;> cases u i <;> rfl
  rw [hx]
  have h1 : f x + f (fun i => xor (x i) (u i)) + (f (fun i => xor (x i) (u i)) + f x) =
      (f x + f x) + (f (fun i => xor (x i) (u i)) + f (fun i => xor (x i) (u i))) := by ring
  rw [h1, z2_add_self, z2_add_self, add_zero]

lemma boolDiff_mul {N : ℕ} (u : Fin N → Bool) (f g : F2Fun N) :
    boolDiff u (f * g) = boolDiff u f * g + f * boolDiff u g + boolDiff u f * boolDiff u g := by
  funext x
  simp only [boolDiff, Pi.mul_apply, Pi.add_apply]
  set f1 := f (fun i => xor (x i) (u i))
  set f0 := f x
  set g1 := g (fun i => xor (x i) (u i))
  set g0 := g x
  have h : (f1 + f0) * g0 + f0 * (g1 + g0) + (f1 + f0) * (g1 + g0) =
      f1 * g1 + f0 * g0 + (f0 * g0 + f0 * g0) + (f1 * g0 + f1 * g0) + (f0 * g1 + f0 * g1) := by ring
  rw [h, z2_add_self, z2_add_self, z2_add_self, add_zero, add_zero, add_zero]

lemma boolDiff_const {N : ℕ} (u : Fin N → Bool) (c : ZMod 2) :
    boolDiff u (fun _ => c) = 0 := by
  funext x; simp [boolDiff]

lemma boolDiff_monom_mem_polyLt {N : ℕ} (u : Fin N → Bool) (S : Finset (Fin N)) :
    boolDiff u (monom S) ∈ PolyLt N S.card := by
  induction S using Finset.induction_on with
  | empty =>
      have h1 : monom (∅ : Finset (Fin N)) = fun _ => 1 := by funext x; simp [monom]
      rw [h1, boolDiff_const]; exact Submodule.zero_mem _
  | @insert a t hat ih =>
      rw [Finset.card_insert_of_notMem hat]
      have hprod : monom (insert a t) = (fun x => boolToZ2 (x a)) * monom t := by
        funext x; simp [monom, Finset.prod_insert hat]
      rw [hprod, boolDiff_mul]
      have hda : boolDiff u (fun x => boolToZ2 (x a)) = fun _ => boolToZ2 (u a) := by
        funext x; simp only [boolDiff, boolToZ2_xor]
        rw [add_comm (boolToZ2 (x a)), add_assoc, z2_add_self, add_zero]
      have h1 : boolDiff u (fun x => boolToZ2 (x a)) * monom t ∈ PolyLe N t.card := by
        rw [hda]
        have hsm : (fun _ : Fin N → Bool => boolToZ2 (u a)) * monom t = boolToZ2 (u a) • monom t := by
          funext x; simp
        rw [hsm]; exact Submodule.smul_mem _ _ (monom_mem_polyLe t le_rfl)
      have h2 : (fun x => boolToZ2 (x a)) * boolDiff u (monom t) ∈ PolyLt N (t.card + 1) := by
        have hm := polyLe_mul_polyLt (coord_mem_polyLe (le_refl 1) a) ih
        rwa [add_comm] at hm
      have h3 : boolDiff u (fun x => boolToZ2 (x a)) * boolDiff u (monom t) ∈ PolyLt N (t.card + 1) := by
        rw [hda]
        have hm := polyLe_mul_polyLt (const_mem_polyLe (d := 0) (boolToZ2 (u a))) ih
        rw [zero_add] at hm
        exact polyLt_mono (Nat.le_succ _) hm
      exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3

lemma boolDiff_mem_polyLt {N d : ℕ} (u : Fin N → Bool) {f : F2Fun N} (hf : f ∈ PolyLe N d) :
    boolDiff u f ∈ PolyLt N d := by
  refine Submodule.span_induction (p := fun f _ => boolDiff u f ∈ PolyLt N d) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    exact polyLt_mono hS (boolDiff_monom_mem_polyLt u S)
  · rw [boolDiff_zero_fun]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [boolDiff_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [boolDiff_smul]; exact Submodule.smul_mem _ c ha

lemma boolDiff_polyLt_mem_polyLt {N d : ℕ} (u : Fin N → Bool) {f : F2Fun N} (hf : f ∈ PolyLt N (d + 1)) :
    boolDiff u f ∈ PolyLt N d :=
  boolDiff_mem_polyLt u hf

lemma boolDiff_mem_polyLe {N d : ℕ} (u : Fin N → Bool) {f : F2Fun N} (hf : f ∈ PolyLe N (d + 1)) :
    boolDiff u f ∈ PolyLe N d :=
  boolDiff_mem_polyLt u hf

/-- A `z`-independent function in `PolyLe (N + 1) d` restricts to `PolyLe N d` at `z = false`. -/
lemma polyLe_restrict_last_false {N d : ℕ} {f : F2Fun (N + 1)} (hf : f ∈ PolyLe (N + 1) d) :
    (fun x : Fin N → Bool => f (Fin.snoc (α := fun _ => Bool) x false)) ∈ PolyLe N d := by
  refine Submodule.span_induction
    (p := fun f _ => (fun x : Fin N → Bool => f (Fin.snoc (α := fun _ => Bool) x false)) ∈ PolyLe N d)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    by_cases hlast : Fin.last N ∈ S
    · have hz : (fun x : Fin N → Bool => monom S (Fin.snoc (α := fun _ => Bool) x false)) = 0 := by
        funext x; simp only [monom, Pi.zero_apply]
        exact Finset.prod_eq_zero hlast (by simp [Fin.snoc_last])
      rw [hz]; exact Submodule.zero_mem _
    · let S' : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.castSucc ∈ S
      have himg : S'.image Fin.castSucc = S := by
        ext i
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S']
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hi; revert hi
          refine Fin.lastCases (fun h => absurd h hlast) (fun j hj => ⟨j, hj, rfl⟩) i
      have hcard : S'.card = S.card := by
        rw [← himg, Finset.card_image_of_injective S' (Fin.castSucc_injective N)]
      have heq : (fun x : Fin N → Bool => monom S (Fin.snoc (α := fun _ => Bool) x false)) = monom S' := by
        funext x; simp only [monom]
        rw [← himg, Finset.prod_image (fun a _ b _ hab => Fin.castSucc_injective N hab)]
        exact Finset.prod_congr rfl fun j _ => by simp [Fin.snoc_castSucc]
      rw [heq]; exact monom_mem_polyLe S' (by omega)
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; exact Submodule.smul_mem _ c ha

lemma polyLt_restrict_last_false {N d : ℕ} {f : F2Fun (N + 1)} (hf : f ∈ PolyLt (N + 1) d) :
    (fun x : Fin N → Bool => f (Fin.snoc (α := fun _ => Bool) x false)) ∈ PolyLt N d := by
  cases d with
  | zero =>
      rw [mem_polyLt_zero_iff] at hf; subst hf; exact Submodule.zero_mem _
  | succ k => exact polyLe_restrict_last_false hf

/-- The last-coordinate unit direction `e_last = (0, …, 0, true) : Fin (N + 1) → Bool`. -/
def lastDir (N : ℕ) : Fin (N + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) (fun _ => false) true

lemma boolDiff_lastDir_indep_last {N : ℕ} (f : F2Fun (N + 1)) (x : Fin N → Bool) (b : Bool) :
    boolDiff (lastDir N) f (Fin.snoc (α := fun _ => Bool) x b) =
      boolDiff (lastDir N) f (Fin.snoc (α := fun _ => Bool) x false) := by
  simp only [boolDiff]
  have h1 : ∀ c : Bool,
      (fun i => xor (Fin.snoc (α := fun _ => Bool) x c i) (lastDir N i)) =
        Fin.snoc (α := fun _ => Bool) x (!c) := fun c => by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [lastDir, Fin.snoc_last]
    · intro j; simp [lastDir, Fin.snoc_castSucc]
  rw [h1 b, h1 false]
  cases b
  · rfl
  · simp only [Bool.not_true, Bool.not_false]; ring

lemma boolDiff_lastDir_subst_mem_polyLt {N d : ℕ} {f : F2Fun (N + 1)}
    (q : (Fin N → Bool) → Bool) (hf : f ∈ PolyLt (N + 1) (d + 1)) :
    (fun x => boolDiff (lastDir N) f (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLt N d := by
  have hdiff : boolDiff (lastDir N) f ∈ PolyLt (N + 1) d := boolDiff_polyLt_mem_polyLt (lastDir N) hf
  have hcongr : (fun x => boolDiff (lastDir N) f (Fin.snoc (α := fun _ => Bool) x (q x))) =
      (fun x => boolDiff (lastDir N) f (Fin.snoc (α := fun _ => Bool) x false)) := by
    funext x; exact boolDiff_lastDir_indep_last f x (q x)
  rw [hcongr]
  exact polyLt_restrict_last_false hdiff

end PolyLtAndDiff

/-! ## Section 1.2: Linear Forms, Blade Contractions (`contractBiv2`, `contractBiv4`), & Elementary Row Ops -/

section BladeContraction

/-- Evaluate a linear form `ℓ : Fin N → ZMod 2` at a Boolean vector `x : Fin N → Bool`. -/
def evalLin {N : ℕ} (ℓ : Fin N → ZMod 2) (x : Fin N → Bool) : ZMod 2 :=
  ∑ i : Fin N, ℓ i * boolToZ2 (x i)

lemma evalLin_mem_polyLe {N : ℕ} (ℓ : Fin N → ZMod 2) : evalLin ℓ ∈ PolyLe N 1 := by
  have heq : evalLin ℓ = ∑ i : Fin N, ℓ i • (fun x : Fin N → Bool => boolToZ2 (x i)) := by
    funext x; simp [evalLin, Finset.sum_apply]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (coord_mem_polyLe le_rfl i)

lemma evalLin_xor {N : ℕ} (ℓ : Fin N → ZMod 2) (x u : Fin N → Bool) :
    evalLin ℓ (fun i => xor (x i) (u i)) = evalLin ℓ x + evalLin ℓ u := by
  simp only [evalLin, boolToZ2_xor, mul_add, Finset.sum_add_distrib]

lemma boolDiff_evalLin {N : ℕ} (ℓ : Fin N → ZMod 2) (u : Fin N → Bool) :
    boolDiff u (evalLin ℓ) = fun _ => evalLin ℓ u := by
  funext x; simp only [boolDiff, evalLin_xor]
  have h : evalLin ℓ x + evalLin ℓ u + evalLin ℓ x = evalLin ℓ u + (evalLin ℓ x + evalLin ℓ x) := by ring
  rw [h, z2_add_self, add_zero]

lemma evalLin_add_form {N : ℕ} (ℓ₁ ℓ₂ : Fin N → ZMod 2) (x : Fin N → Bool) :
    evalLin (fun i => ℓ₁ i + ℓ₂ i) x = evalLin ℓ₁ x + evalLin ℓ₂ x := by
  simp only [evalLin, add_mul, Finset.sum_add_distrib]

lemma evalLin_smul_form {N : ℕ} (c : ZMod 2) (ℓ : Fin N → ZMod 2) (x : Fin N → Bool) :
    evalLin (fun i => c * ℓ i) x = c * evalLin ℓ x := by
  simp only [evalLin, mul_assoc, Finset.mul_sum]

/-- Product of `evalLin (L r)` over an arbitrary subset `s ⊆ Fin D`. -/
def linProdOn {N D : ℕ} (L : Fin D → Fin N → ZMod 2) (s : Finset (Fin D)) : F2Fun N :=
  fun x => ∏ r ∈ s, evalLin (L r) x

lemma linProdOn_univ {N D : ℕ} (L : Fin D → Fin N → ZMod 2) :
    linProdOn L Finset.univ = linProd L := rfl

lemma linProdOn_mem_polyLe {N D : ℕ} (L : Fin D → Fin N → ZMod 2) (s : Finset (Fin D)) :
    linProdOn L s ∈ PolyLe N s.card := by
  induction s using Finset.induction_on with
  | empty =>
      have h : linProdOn L ∅ = fun _ => 1 := by funext x; simp [linProdOn]
      rw [h]; exact const_mem_polyLe _
  | @insert a t hat ih =>
      rw [Finset.card_insert_of_notMem hat]
      have hprod : linProdOn L (insert a t) = evalLin (L a) * linProdOn L t := by
        funext x; simp [linProdOn, Finset.prod_insert hat]
      rw [hprod]
      have hm := polyLe_mul (evalLin_mem_polyLe (L a)) ih
      rwa [add_comm] at hm

/-- Direction `u` annihilates every linear form in the `D`-blade `L`. -/
def Annihilates {N D : ℕ} (L : Fin D → Fin N → ZMod 2) (u : Fin N → Bool) : Prop :=
  ∀ r : Fin D, evalLin (L r) u = 0

lemma boolDiff_linProdOn_of_ann {N D : ℕ} (L : Fin D → Fin N → ZMod 2) (s : Finset (Fin D))
    (u : Fin N → Bool) (hu : ∀ r ∈ s, evalLin (L r) u = 0) :
    boolDiff u (linProdOn L s) = 0 := by
  funext x
  simp only [boolDiff, linProdOn, Pi.zero_apply]
  have hcongr : ∏ r ∈ s, evalLin (L r) (fun i => xor (x i) (u i)) = ∏ r ∈ s, evalLin (L r) x :=
    Finset.prod_congr rfl fun r hr => by rw [evalLin_xor, hu r hr, add_zero]
  rw [hcongr, z2_add_self]

/-- Canonical set of strictly ordered pairs `(a, b)` with `a < b` in `Fin D`. -/
def upperPairs (D : ℕ) : Finset (Fin D × Fin D) :=
  Finset.univ.filter fun p : Fin D × Fin D => p.1 < p.2

/-- Bivector type on `Fin D`: functions `Fin D → Fin D → ZMod 2` (only entries `a < b` are read). -/
abbrev Biv (D : ℕ) : Type := Fin D → Fin D → ZMod 2

/-- Contraction `ι(β) Ω` of the `D`-blade `linProd L` by a bivector `β : Biv D`. -/
def contractBiv2 {N D : ℕ} (L : Fin D → Fin N → ZMod 2) (β : Biv D) : F2Fun N :=
  ∑ p ∈ upperPairs D, β p.1 p.2 • linProdOn L ((Finset.univ.erase p.1).erase p.2)

/-- Double contraction `ι(β₁) ι(β₂) Ω` of the `D`-blade `linProd L` by two bivectors `β₁, β₂`. -/
def contractBiv4 {N D : ℕ} (L : Fin D → Fin N → ZMod 2) (β₁ β₂ : Biv D) : F2Fun N :=
  ∑ p ∈ upperPairs D, ∑ q ∈ upperPairs D,
    if Disjoint ({p.1, p.2} : Finset (Fin D)) {q.1, q.2} then
      (β₁ p.1 p.2 * β₂ q.1 q.2) •
        linProdOn L ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
    else 0

lemma card_erase2 {D : ℕ} {a b : Fin D} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = D - 2 := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  omega

lemma card_erase4 {D : ℕ} {a b c d : Fin D} (hab : a ≠ b) (hcd : c ≠ d)
    (hdisj : Disjoint ({a, b} : Finset (Fin D)) {c, d}) :
    ((((Finset.univ.erase a).erase b).erase c).erase d).card = D - 4 := by
  have hca : c ≠ a := fun h => Finset.disjoint_left.mp hdisj (by rw [← h]; simp : c ∈ ({a, b} : Finset _)) (by simp)
  have hcb : c ≠ b := fun h => Finset.disjoint_left.mp hdisj (by rw [← h]; simp : c ∈ ({a, b} : Finset _)) (by simp)
  have hda : d ≠ a := fun h => Finset.disjoint_left.mp hdisj (by rw [← h]; simp : d ∈ ({a, b} : Finset _)) (by simp)
  have hdb : d ≠ b := fun h => Finset.disjoint_left.mp hdisj (by rw [← h]; simp : d ∈ ({a, b} : Finset _)) (by simp)
  have hc : c ∈ (Finset.univ.erase a).erase b := by simp [hca, hcb]
  have hd : d ∈ ((Finset.univ.erase a).erase b).erase c := by simp [hda, hdb, hcd.symm]
  rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc, card_erase2 hab]
  omega

lemma contractBiv2_mem_polyLt {N D : ℕ} (L : Fin D → Fin N → ZMod 2) (β : Biv D) :
    contractBiv2 L β ∈ PolyLt N (D - 1) := by
  unfold contractBiv2
  refine Submodule.sum_mem _ fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hD : 2 ≤ D := by have := p.2.isLt; omega
  have hcard : ((Finset.univ.erase p.1).erase p.2).card = D - 2 := card_erase2 (ne_of_lt hlt)
  have hmem := linProdOn_mem_polyLe L ((Finset.univ.erase p.1).erase p.2)
  rw [hcard] at hmem
  have heq : D - 1 = (D - 2) + 1 := by omega
  rw [heq, mem_polyLt_succ_iff]
  exact Submodule.smul_mem _ _ hmem

lemma contractBiv4_mem_polyLt {N D : ℕ} (L : Fin D → Fin N → ZMod 2) (β₁ β₂ : Biv D) :
    contractBiv4 L β₁ β₂ ∈ PolyLt N (D - 3) := by
  unfold contractBiv4
  refine Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun q hq => ?_
  by_cases hdisj : Disjoint ({p.1, p.2} : Finset (Fin D)) {q.1, q.2}
  · simp only [hdisj, ↓reduceIte]
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hD : 4 ≤ D := by
      have hcard4 : ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin D)).card = 4 := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (ne_of_lt hp_lt),
            Finset.card_pair (ne_of_lt hq_lt)]
      have hle := Finset.card_le_univ ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin D))
      simp only [Fintype.card_fin] at hle; omega
    have hcard := card_erase4 (ne_of_lt hp_lt) (ne_of_lt hq_lt) hdisj
    have hmem := linProdOn_mem_polyLe L ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
    rw [hcard] at hmem
    have heq : D - 3 = (D - 4) + 1 := by omega
    rw [heq, mem_polyLt_succ_iff]
    exact Submodule.smul_mem _ _ hmem
  · simp only [hdisj, ↓reduceIte]; exact Submodule.zero_mem _

lemma contractBiv2_zero_of_lt_two {N D : ℕ} (hD : D < 2) (L : Fin D → Fin N → ZMod 2) (β : Biv D) :
    contractBiv2 L β = 0 := by
  unfold contractBiv2
  refine Finset.sum_eq_zero fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have := p.2.isLt; omega

lemma contractBiv4_zero_of_lt_four {N D : ℕ} (hD : D < 4) (L : Fin D → Fin N → ZMod 2) (β₁ β₂ : Biv D) :
    contractBiv4 L β₁ β₂ = 0 := by
  unfold contractBiv4
  refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
  by_cases hdisj : Disjoint ({p.1, p.2} : Finset (Fin D)) {q.1, q.2}
  · exfalso
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hcard4 : ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin D)).card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (ne_of_lt hp_lt),
          Finset.card_pair (ne_of_lt hq_lt)]
    have hle := Finset.card_le_univ ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin D))
    simp only [Fintype.card_fin] at hle; omega
  · simp [hdisj]

/-- Canonical symmetric access to `β` at an unordered pair `{a, b}` (`a ≠ b`). -/
def bivGet {D : ℕ} (β : Biv D) (a b : Fin D) : ZMod 2 :=
  if a < b then β a b else if b < a then β b a else 0

lemma bivGet_symm {D : ℕ} (β : Biv D) (a b : Fin D) : bivGet β a b = bivGet β b a := by
  unfold bivGet
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt_of_gt h1
    simp [h1, h2]
  · by_cases h2 : b < a
    · simp [h1, h2]
    · simp [h1, h2]

lemma bivGet_of_lt {D : ℕ} (β : Biv D) {a b : Fin D} (h : a < b) : bivGet β a b = β a b := by
  simp [bivGet, h]

/-- Elementary row-addition `row t ← row t + row r₀` (`t ≠ r₀`) on a `D × N` matrix. -/
def rowAdd1 {N D : ℕ} (M : Fin D → Fin N → ZMod 2) (t r₀ : Fin D) : Fin D → Fin N → ZMod 2 :=
  fun r => if r = t then fun i => M t i + M r₀ i else M r

/-- Matching dual bivector transform under `rowAdd1 M t r₀` (`t ≠ r₀`):
    for `a < b`, adds `bivGet β r₀ s` into `{t, s}` whenever `{a, b} = {t, s}` (`s ≠ r₀`). -/
def bivRowAdd1 {D : ℕ} (t r₀ : Fin D) (β : Biv D) : Biv D :=
  fun a b =>
    if a < b then
      if a = t ∧ b ≠ r₀ then β a b + bivGet β r₀ b
      else if b = t ∧ a ≠ r₀ then β a b + bivGet β r₀ a
      else β a b
    else 0

lemma bivRowAdd1_add {D : ℕ} (t r₀ : Fin D) (β₁ β₂ : Biv D) :
    bivRowAdd1 t r₀ (β₁ + β₂) = bivRowAdd1 t r₀ β₁ + bivRowAdd1 t r₀ β₂ := by
  funext a b
  simp only [bivRowAdd1, bivGet, Pi.add_apply]
  split_ifs <;> ring

lemma bivRowAdd1_smul {D : ℕ} (t r₀ : Fin D) (c : ZMod 2) (β : Biv D) :
    bivRowAdd1 t r₀ (c • β) = c • bivRowAdd1 t r₀ β := by
  funext a b
  simp only [bivRowAdd1, bivGet, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

def bivRowAdd1_linear {D : ℕ} (t r₀ : Fin D) : Biv D →ₗ[ZMod 2] Biv D where
  toFun := bivRowAdd1 t r₀
  map_add' := bivRowAdd1_add t r₀
  map_smul' := bivRowAdd1_smul t r₀

lemma annihilates_rowAdd1 {N D : ℕ} (M : Fin D → Fin N → ZMod 2) {t r₀ : Fin D} (hne : t ≠ r₀)
    (u : Fin N → Bool) :
    Annihilates (rowAdd1 M t r₀) u ↔ Annihilates M u := by
  constructor
  · intro h r
    by_cases hrt : r = t
    · rw [hrt]
      have ht := h t
      have hr0 := h r₀
      simp only [rowAdd1, ↓reduceIte, evalLin_add_form] at ht
      simp only [rowAdd1, Ne.symm hne, ↓reduceIte] at hr0
      rw [hr0, add_zero] at ht; exact ht
    · have hr := h r
      simp only [rowAdd1, hrt, ↓reduceIte] at hr
      exact hr
  · intro h r
    by_cases hrt : r = t
    · rw [hrt]; simp only [rowAdd1, ↓reduceIte, evalLin_add_form, h t, h r₀, add_zero]
    · simp only [rowAdd1, hrt, ↓reduceIte, h r]

lemma linProdOn_rowAdd1_mem {N D : ℕ} (M : Fin D → Fin N → ZMod 2) {t r₀ : Fin D} (hne : t ≠ r₀)
    (s : Finset (Fin D)) (ht : t ∈ s) (hr0 : r₀ ∈ s) :
    linProdOn M s + linProdOn (rowAdd1 M t r₀) s ∈ PolyLt N s.card := by
  have hsplit : linProdOn M s + linProdOn (rowAdd1 M t r₀) s =
      evalLin (M r₀) * linProdOn M ((s.erase t).erase r₀) := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, linProdOn]
    have hr0' : r₀ ∈ s.erase t := Finset.mem_erase.mpr ⟨hne.symm, hr0⟩
    rw [← Finset.mul_prod_erase s _ ht, ← Finset.mul_prod_erase (s.erase t) _ hr0']
    rw [← Finset.mul_prod_erase s (fun r => evalLin (rowAdd1 M t r₀ r) x) ht,
        ← Finset.mul_prod_erase (s.erase t) (fun r => evalLin (rowAdd1 M t r₀ r) x) hr0']
    have hrest : ∏ r ∈ (s.erase t).erase r₀, evalLin (rowAdd1 M t r₀ r) x =
        ∏ r ∈ (s.erase t).erase r₀, evalLin (M r) x :=
      Finset.prod_congr rfl fun r hr => by
        have hrt : r ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp only [rowAdd1, hrt, ↓reduceIte]
    rw [hrest]
    have hmt : evalLin (rowAdd1 M t r₀ t) x = evalLin (M t) x + evalLin (M r₀) x := by
      simp only [rowAdd1, ↓reduceIte, evalLin_add_form]
    have hmr0 : evalLin (rowAdd1 M t r₀ r₀) x = evalLin (M r₀) x := by
      simp only [rowAdd1, hne.symm, ↓reduceIte]
    rw [hmt, hmr0]
    set A := evalLin (M t) x
    set B := evalLin (M r₀) x
    set P := ∏ r ∈ (s.erase t).erase r₀, evalLin (M r) x
    have hBB : B * B = B := by
      have : B = 0 ∨ B = 1 := z2_eq_zero_or_one B
      rcases this with h | h <;> rw [h] <;> decide
    calc A * (B * P) + (A + B) * (B * P)
        = (A * B + A * B) * P + (B * B) * P := by ring
      _ = B * P := by rw [z2_add_self, zero_mul, zero_add, hBB]
  rw [hsplit]
  have hr0' : r₀ ∈ s.erase t := Finset.mem_erase.mpr ⟨hne.symm, hr0⟩
  have hcard : ((s.erase t).erase r₀).card = s.card - 2 := by
    rw [Finset.card_erase_of_mem hr0', Finset.card_erase_of_mem ht]; omega
  have h2le : 2 ≤ s.card := by
    have hsub : ({t, r₀} : Finset (Fin D)) ⊆ s := Finset.insert_subset_iff.mpr ⟨ht, Finset.singleton_subset_iff.mpr hr0⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  have hmul := polyLe_mul (evalLin_mem_polyLe (M r₀)) (linProdOn_mem_polyLe M ((s.erase t).erase r₀))
  rw [hcard] at hmul
  have heq : s.card = (1 + (s.card - 2)) + 1 := by omega
  rw [heq, mem_polyLt_succ_iff]
  exact hmul

lemma linProdOn_rowAdd1_eq_of_notMem_t {N D : ℕ} (M : Fin D → Fin N → ZMod 2) (t r₀ : Fin D)
    (s : Finset (Fin D)) (ht : t ∉ s) :
    linProdOn (rowAdd1 M t r₀) s = linProdOn M s := by
  funext x; simp only [linProdOn]
  exact Finset.prod_congr rfl fun r hr => by
    have hrt : r ≠ t := fun h => ht (h ▸ hr)
    simp only [rowAdd1, hrt, ↓reduceIte]

lemma linProdOn_rowAdd1_split_r0 {N D : ℕ} (M : Fin D → Fin N → ZMod 2) {t r₀ : Fin D} (_hne : t ≠ r₀)
    (s : Finset (Fin D)) (ht : t ∈ s) (hr0 : r₀ ∉ s) :
    linProdOn (rowAdd1 M t r₀) s =
      linProdOn M s + linProdOn M (insert r₀ (s.erase t)) := by
  funext x
  simp only [linProdOn, Pi.add_apply]
  have hr0' : r₀ ∉ s.erase t := fun h => hr0 (Finset.mem_erase.mp h).2
  rw [← Finset.mul_prod_erase s _ ht, ← Finset.mul_prod_erase s (fun r => evalLin (M r) x) ht,
      Finset.prod_insert hr0']
  have hrest : ∏ r ∈ s.erase t, evalLin (rowAdd1 M t r₀ r) x = ∏ r ∈ s.erase t, evalLin (M r) x :=
    Finset.prod_congr rfl fun r hr => by simp only [rowAdd1, (Finset.mem_erase.mp hr).1, ↓reduceIte]
  rw [hrest]
  have hmt : evalLin (rowAdd1 M t r₀ t) x = evalLin (M t) x + evalLin (M r₀) x := by
    simp only [rowAdd1, ↓reduceIte, evalLin_add_form]
  rw [hmt]; ring

lemma linProd_rowAdd1_diff {N D : ℕ} (M : Fin D → Fin N → ZMod 2) {t r₀ : Fin D} (hne : t ≠ r₀) :
    linProd M + linProd (rowAdd1 M t r₀) ∈ PolyLt N D := by
  have h := linProdOn_rowAdd1_mem M hne Finset.univ (Finset.mem_univ t) (Finset.mem_univ r₀)
  simpa [linProdOn_univ] using h

lemma erase2_eq_comm {D : ℕ} (a b : Fin D) :
    ((Finset.univ : Finset (Fin D)).erase a).erase b = ((Finset.univ : Finset (Fin D)).erase b).erase a := by
  ext x; simp [and_comm]

lemma erase2_insert_swap {D : ℕ} {t r₀ s : Fin D} (htr0 : t ≠ r₀) (_hts : t ≠ s) (hr0s : r₀ ≠ s) :
    insert r₀ ((((Finset.univ : Finset (Fin D)).erase r₀).erase s).erase t) =
      ((Finset.univ : Finset (Fin D)).erase t).erase s := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro (rfl | ⟨hxt, hxs, hxr0⟩)
    · exact ⟨hr0s, htr0.symm⟩
    · exact ⟨hxs, hxt⟩
  · rintro ⟨hxs, hxt⟩
    by_cases hxr0 : x = r₀
    · exact Or.inl hxr0
    · exact Or.inr ⟨hxt, hxs, hxr0⟩

lemma contractBiv2_rowAdd1 {N D : ℕ} (M : Fin D → Fin N → ZMod 2) {t r₀ : Fin D} (hne : t ≠ r₀)
    (β : Biv D) :
    contractBiv2 M β + contractBiv2 (rowAdd1 M t r₀) (bivRowAdd1 t r₀ β) ∈ PolyLt N (D - 2) := by
  let M' := rowAdd1 M t r₀
  -- Rewrite contractBiv2 M' (bivRowAdd1 t r₀ β) as contractBiv2 M' β + extra sum over {t, s} (s ≠ t, r₀).
  have hsplit_biv : contractBiv2 M' (bivRowAdd1 t r₀ β) =
      contractBiv2 M' β +
        ∑ p ∈ (upperPairs D).filter (fun p => (p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀)),
          (if p.1 = t then bivGet β r₀ p.2 else bivGet β r₀ p.1) •
            linProdOn M' ((Finset.univ.erase p.1).erase p.2) := by
    unfold contractBiv2
    rw [← Finset.sum_filter_add_sum_filter_not (upperPairs D)
      (fun p => (p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀))]
    conv_rhs =>
      arg 1
      rw [← Finset.sum_filter_add_sum_filter_not (upperPairs D)
        (fun p => (p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀))]
    have hsame : ∑ p ∈ (upperPairs D).filter (fun p => ¬ ((p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀))),
        bivRowAdd1 t r₀ β p.1 p.2 • linProdOn M' ((Finset.univ.erase p.1).erase p.2) =
      ∑ p ∈ (upperPairs D).filter (fun p => ¬ ((p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀))),
        β p.1 p.2 • linProdOn M' ((Finset.univ.erase p.1).erase p.2) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hnot := (Finset.mem_filter.mp hp).2
      push Not at hnot
      have h1 : ¬ (p.1 = t ∧ p.2 ≠ r₀) := fun ⟨a, b⟩ => b (hnot.1 a)
      have h2 : ¬ (p.2 = t ∧ p.1 ≠ r₀) := fun ⟨a, b⟩ => b (hnot.2 a)
      simp only [bivRowAdd1, hlt, h1, h2, ↓reduceIte]
    have hdiff : ∑ p ∈ (upperPairs D).filter (fun p => (p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀)),
        bivRowAdd1 t r₀ β p.1 p.2 • linProdOn M' ((Finset.univ.erase p.1).erase p.2) =
      (∑ p ∈ (upperPairs D).filter (fun p => (p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀)),
        β p.1 p.2 • linProdOn M' ((Finset.univ.erase p.1).erase p.2)) +
      (∑ p ∈ (upperPairs D).filter (fun p => (p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀)),
        (if p.1 = t then bivGet β r₀ p.2 else bivGet β r₀ p.1) •
          linProdOn M' ((Finset.univ.erase p.1).erase p.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hor := (Finset.mem_filter.mp hp).2
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt' : t < p.2 := h1 ▸ hlt
        rw [h1]
        simp only [bivRowAdd1, hlt', h2, ne_eq, not_false_eq_true, and_self, ↓reduceIte, add_smul]
      · have hne1 : p.1 ≠ t := fun he => ne_of_lt hlt (he.trans h1.symm)
        have hlt' : p.1 < t := h1 ▸ hlt
        rw [h1]
        simp only [bivRowAdd1, hlt', h2, hne1, ne_eq, not_false_eq_true, false_and, and_self, ↓reduceIte, add_smul]
    rw [hsame, hdiff]; abel
  -- Next, rewrite the extra sum by pairing with the {r₀, s} terms in contractBiv2 M' β!
  -- Specifically: for each s ∉ {t, r₀}, the pair {r₀, s} in M' equals M{r₀, s} + M{t, s},
  -- and M'{t, s} = M{t, s}!
  -- So contractBiv2 M β + contractBiv2 M' β + extra_sum cancels ALL {r₀, s} and {t, s} terms identically,
  -- leaving ONLY terms where BOTH t and r₀ stay in the product (each diff is in PolyLt N (D - 2))!
  rw [hsplit_biv]
  -- Simplify extra sum to a sum over s ∈ (univ.erase t).erase r₀!
  let S_other : Finset (Fin D) := (Finset.univ.erase t).erase r₀
  have hextra_eq :
      ∑ p ∈ (upperPairs D).filter (fun p => (p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀)),
        (if p.1 = t then bivGet β r₀ p.2 else bivGet β r₀ p.1) •
          linProdOn M' ((Finset.univ.erase p.1).erase p.2) =
      ∑ s ∈ S_other, bivGet β r₀ s • linProdOn M ((Finset.univ.erase t).erase s) := by
    refine Finset.sum_bij (fun p _ => if p.1 = t then p.2 else p.1) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [S_other, h1, h2, (ne_of_lt (h1 ▸ hlt)).symm]
      · have hne1 : p.1 ≠ t := fun he => ne_of_lt hlt (he.trans h1.symm)
        simp [S_other, hne1, h2]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases (Finset.mem_filter.mp hp₂).2 with ⟨h2, _⟩ | ⟨h2, _⟩
      · simp only [h1, h2, ↓reduceIte] at heq; exact Prod.ext (h1.trans h2.symm) heq
      · have hne2 : p₂.1 ≠ t := fun he => ne_of_lt hlt₂ (he.trans h2.symm)
        simp only [h1, hne2, ↓reduceIte] at heq
        exfalso; have := lt_trans (h1 ▸ hlt₁) (heq ▸ (h2 ▸ hlt₂)); exact lt_irrefl t this
      · have hne1 : p₁.1 ≠ t := fun he => ne_of_lt hlt₁ (he.trans h1.symm)
        simp only [hne1, h2, ↓reduceIte] at heq
        exfalso; have := lt_trans (h2 ▸ hlt₂) (heq.symm ▸ (h1 ▸ hlt₁)); exact lt_irrefl t this
      · have hne1 : p₁.1 ≠ t := fun he => ne_of_lt hlt₁ (he.trans h1.symm)
        have hne2 : p₂.1 ≠ t := fun he => ne_of_lt hlt₂ (he.trans h2.symm)
        simp only [hne1, hne2, ↓reduceIte] at heq
        exact Prod.ext heq (h1.trans h2.symm)
    · intro s hs
      have hsr0 : s ≠ r₀ := (Finset.mem_erase.mp hs).1
      have hst : s ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      by_cases hts : t < s
      · refine ⟨(t, s), ?_, by simp⟩
        simp [upperPairs, hts, hsr0]
      · have hst_lt : s < t := lt_of_le_of_ne (not_lt.mp hts) hst
        refine ⟨(s, t), ?_, by simp [hst]⟩
        simp [upperPairs, hst_lt, hsr0]
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
        have hnot : t ∉ (Finset.univ.erase t).erase p.2 := by simp
        simp only [↓reduceIte, M']
        rw [linProdOn_rowAdd1_eq_of_notMem_t M t r₀ _ hnot]
      · have hne1 : p.1 ≠ t := fun he => ne_of_lt hlt (he.trans h1.symm)
        rw [h1]
        have hnot : t ∉ (Finset.univ.erase p.1).erase t := by simp
        simp only [hne1, ↓reduceIte, M']
        rw [linProdOn_rowAdd1_eq_of_notMem_t M t r₀ _ hnot, erase2_eq_comm]
  -- Also write contractBiv2 M β + contractBiv2 M' β = ∑ p ∈ upperPairs D, β p.1 p.2 • (linProdOn M + linProdOn M')
  -- and split upperPairs D into: {r₀, s} (s ∈ S_other) vs the rest!
  have hsum_pair : contractBiv2 M β + contractBiv2 M' β =
      ∑ p ∈ upperPairs D, β p.1 p.2 • (linProdOn M ((Finset.univ.erase p.1).erase p.2) +
        linProdOn M' ((Finset.univ.erase p.1).erase p.2)) := by
    unfold contractBiv2
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [smul_add]
  have hsplit_r0 :
      (∑ p ∈ upperPairs D, β p.1 p.2 • (linProdOn M ((Finset.univ.erase p.1).erase p.2) +
          linProdOn M' ((Finset.univ.erase p.1).erase p.2))) =
      (∑ p ∈ (upperPairs D).filter (fun p => (p.1 = r₀ ∧ p.2 ≠ t) ∨ (p.2 = r₀ ∧ p.1 ≠ t)),
          β p.1 p.2 • (linProdOn M ((Finset.univ.erase p.1).erase p.2) +
            linProdOn M' ((Finset.univ.erase p.1).erase p.2))) +
      (∑ p ∈ (upperPairs D).filter (fun p => ¬ ((p.1 = r₀ ∧ p.2 ≠ t) ∨ (p.2 = r₀ ∧ p.1 ≠ t))),
          β p.1 p.2 • (linProdOn M ((Finset.univ.erase p.1).erase p.2) +
            linProdOn M' ((Finset.univ.erase p.1).erase p.2))) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hr0_eq :
      ∑ p ∈ (upperPairs D).filter (fun p => (p.1 = r₀ ∧ p.2 ≠ t) ∨ (p.2 = r₀ ∧ p.1 ≠ t)),
        β p.1 p.2 • (linProdOn M ((Finset.univ.erase p.1).erase p.2) +
          linProdOn M' ((Finset.univ.erase p.1).erase p.2)) =
      ∑ s ∈ S_other, bivGet β r₀ s • linProdOn M ((Finset.univ.erase t).erase s) := by
    refine Finset.sum_bij (fun p _ => if p.1 = r₀ then p.2 else p.1) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [S_other, h1, h2, (ne_of_lt (h1 ▸ hlt)).symm]
      · have hne1 : p.1 ≠ r₀ := fun he => ne_of_lt hlt (he.trans h1.symm)
        simp [S_other, hne1, h2]
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
      have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases (Finset.mem_filter.mp hp₂).2 with ⟨h2, _⟩ | ⟨h2, _⟩
      · simp only [h1, h2, ↓reduceIte] at heq; exact Prod.ext (h1.trans h2.symm) heq
      · have hne2 : p₂.1 ≠ r₀ := fun he => ne_of_lt hlt₂ (he.trans h2.symm)
        simp only [h1, hne2, ↓reduceIte] at heq
        exfalso; have := lt_trans (h1 ▸ hlt₁) (heq ▸ (h2 ▸ hlt₂)); exact lt_irrefl r₀ this
      · have hne1 : p₁.1 ≠ r₀ := fun he => ne_of_lt hlt₁ (he.trans h1.symm)
        simp only [hne1, h2, ↓reduceIte] at heq
        exfalso; have := lt_trans (h2 ▸ hlt₂) (heq.symm ▸ (h1 ▸ hlt₁)); exact lt_irrefl r₀ this
      · have hne1 : p₁.1 ≠ r₀ := fun he => ne_of_lt hlt₁ (he.trans h1.symm)
        have hne2 : p₂.1 ≠ r₀ := fun he => ne_of_lt hlt₂ (he.trans h2.symm)
        simp only [hne1, hne2, ↓reduceIte] at heq
        exact Prod.ext heq (h1.trans h2.symm)
    · intro s hs
      have hsr0 : s ≠ r₀ := (Finset.mem_erase.mp hs).1
      have hst : s ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      by_cases hr0s : r₀ < s
      · refine ⟨(r₀, s), ?_, by simp⟩
        simp [upperPairs, hr0s, hst]
      · have hsr0_lt : s < r₀ := lt_of_le_of_ne (not_lt.mp hr0s) hsr0
        refine ⟨(s, r₀), ?_, by simp [hsr0]⟩
        simp [upperPairs, hsr0_lt, hst]
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlt' : r₀ < p.2 := h1 ▸ hlt
        rw [h1]
        have ht_mem : t ∈ (Finset.univ.erase r₀).erase p.2 := by simp [hne, h2.symm]
        have hr0_not : r₀ ∉ (Finset.univ.erase r₀).erase p.2 := by simp
        simp only [↓reduceIte, M']
        rw [bivGet_of_lt β hlt', linProdOn_rowAdd1_split_r0 M hne _ ht_mem hr0_not,
            erase2_insert_swap hne h2.symm (ne_of_lt hlt')]
        congr 1; funext x; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
      · have hne1 : p.1 ≠ r₀ := fun he => ne_of_lt hlt (he.trans h1.symm)
        have hlt' : p.1 < r₀ := h1 ▸ hlt
        rw [h1]
        have ht_mem : t ∈ (Finset.univ.erase p.1).erase r₀ := by simp [hne, h2.symm]
        have hr0_not : r₀ ∉ (Finset.univ.erase p.1).erase r₀ := by simp
        simp only [hne1, ↓reduceIte, M']
        rw [bivGet_symm β r₀ p.1, bivGet_of_lt β hlt',
            linProdOn_rowAdd1_split_r0 M hne _ ht_mem hr0_not, erase2_eq_comm p.1 r₀,
            erase2_insert_swap hne h2.symm hne1.symm]
        congr 1; funext x; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
  have hcancel : contractBiv2 M β + (contractBiv2 M' β +
      ∑ p ∈ (upperPairs D).filter (fun p => (p.1 = t ∧ p.2 ≠ r₀) ∨ (p.2 = t ∧ p.1 ≠ r₀)),
        (if p.1 = t then bivGet β r₀ p.2 else bivGet β r₀ p.1) •
          linProdOn M' ((Finset.univ.erase p.1).erase p.2)) =
      ∑ p ∈ (upperPairs D).filter (fun p => ¬ ((p.1 = r₀ ∧ p.2 ≠ t) ∨ (p.2 = r₀ ∧ p.1 ≠ t))),
        β p.1 p.2 • (linProdOn M ((Finset.univ.erase p.1).erase p.2) +
          linProdOn M' ((Finset.univ.erase p.1).erase p.2)) := by
    rw [← add_assoc, hsum_pair, hsplit_r0, hr0_eq, hextra_eq]
    funext x
    simp only [Pi.add_apply]
    set A := (∑ s ∈ S_other, bivGet β r₀ s • linProdOn M ((Finset.univ.erase t).erase s)) x
    set B := (∑ p ∈ (upperPairs D).filter (fun p => ¬ ((p.1 = r₀ ∧ p.2 ≠ t) ∨ (p.2 = r₀ ∧ p.1 ≠ t))),
        β p.1 p.2 • (linProdOn M ((Finset.univ.erase p.1).erase p.2) +
          linProdOn M' ((Finset.univ.erase p.1).erase p.2))) x
    calc A + B + A = B + (A + A) := by ring
      _ = B := by rw [z2_add_self, add_zero]
  rw [hcancel]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hnot := (Finset.mem_filter.mp hp).2
  push Not at hnot
  by_cases ht_in : t ∈ (Finset.univ.erase p.1).erase p.2
  · have ht1 : t ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_in).2).1
    have ht2 : t ≠ p.2 := (Finset.mem_erase.mp ht_in).1
    have hr0_in : r₀ ∈ (Finset.univ.erase p.1).erase p.2 := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => ht1.symm (hnot.2 h.symm), fun h => ht2.symm (hnot.1 h.symm)⟩
    have hmem := linProdOn_rowAdd1_mem M hne ((Finset.univ.erase p.1).erase p.2) ht_in hr0_in
    rw [card_erase2 (ne_of_lt hlt)] at hmem
    exact Submodule.smul_mem _ _ hmem
  · rw [linProdOn_rowAdd1_eq_of_notMem_t M t r₀ _ ht_in]
    have hz : linProdOn M ((Finset.univ.erase p.1).erase p.2) +
        linProdOn M ((Finset.univ.erase p.1).erase p.2) = 0 := by
      funext x; simp only [Pi.add_apply, Pi.zero_apply, z2_add_self]
    rw [hz, smul_zero]; exact Submodule.zero_mem _

/-- Coefficient of the 4-element subset `Q` in `contractBiv4`. -/
private def coeff4 {D : ℕ} (b₁ b₂ : Biv D) (Q : Finset (Fin D)) : ZMod 2 :=
  ∑ p ∈ upperPairs D, ∑ q ∈ upperPairs D,
    if Disjoint ({p.1, p.2} : Finset (Fin D)) {q.1, q.2} ∧ ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin D)) = Q then
      b₁ p.1 p.2 * b₂ q.1 q.2
    else 0

private def quadsFinset (D : ℕ) : Finset (Finset (Fin D)) :=
  Finset.univ.filter fun Q : Finset (Fin D) => Q.card = 4

private lemma contractBiv4_eq_sum_quads {N D : ℕ} (L : Fin D → Fin N → ZMod 2) (b₁ b₂ : Biv D) :
    contractBiv4 L b₁ b₂ = ∑ Q ∈ quadsFinset D, coeff4 b₁ b₂ Q • linProdOn L (Finset.univ \ Q) := by
  unfold contractBiv4
  have hinner : ∀ Q ∈ quadsFinset D,
      coeff4 b₁ b₂ Q • linProdOn L (Finset.univ \ Q) =
      ∑ p ∈ upperPairs D, ∑ q ∈ upperPairs D,
        if Disjoint ({p.1, p.2} : Finset (Fin D)) {q.1, q.2} ∧ ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin D)) = Q then
          (b₁ p.1 p.2 * b₂ q.1 q.2) • linProdOn L ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
        else 0 := fun Q _ => by
    simp only [coeff4, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rcases h with ⟨_, rfl⟩
      congr 1; congr 1; ext x; simp; tauto
    · simp
  rw [Finset.sum_congr rfl hinner]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hdisj : Disjoint ({p.1, p.2} : Finset (Fin D)) {q.1, q.2}
  · simp only [hdisj, true_and, ↓reduceIte]
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    set Q0 : Finset (Fin D) := {p.1, p.2} ∪ {q.1, q.2}
    have hQ0_mem : Q0 ∈ quadsFinset D := by
      simp only [quadsFinset, Finset.mem_filter, Finset.mem_univ, true_and, Q0]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (ne_of_lt hp_lt), Finset.card_pair (ne_of_lt hq_lt)]
    rw [Finset.sum_eq_single Q0]
    · simp [Q0]
    · intro Q _ hneQ; simp [Ne.symm hneQ]
    · intro h; exact absurd hQ0_mem h
  · simp only [hdisj, false_and, ↓reduceIte]; simp

private lemma bivGet_rowAdd1_ne {D : ℕ} (t r₀ : Fin D) (b : Biv D) {x y : Fin D}
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) :
    bivGet (bivRowAdd1 t r₀ b) x y = bivGet b x y := by
  by_cases hlt : x < y
  · rw [bivGet_of_lt _ hlt, bivGet_of_lt b hlt]
    simp only [bivRowAdd1, hlt, hxt, hyt, false_and, ↓reduceIte]
  · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    rw [bivGet_symm _ x y, bivGet_of_lt _ hgt, bivGet_symm b x y, bivGet_of_lt b hgt]
    simp only [bivRowAdd1, hgt, hxt, hyt, false_and, ↓reduceIte]

private lemma bivGet_rowAdd1_tr0 {D : ℕ} {t r₀ : Fin D} (hne : t ≠ r₀) (b : Biv D) :
    bivGet (bivRowAdd1 t r₀ b) t r₀ = bivGet b t r₀ := by
  by_cases hlt : t < r₀
  · rw [bivGet_of_lt _ hlt, bivGet_of_lt b hlt]
    simp only [bivRowAdd1, hlt, hne.symm, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte]
  · have hgt : r₀ < t := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    rw [bivGet_symm _ t r₀, bivGet_of_lt _ hgt, bivGet_symm b t r₀, bivGet_of_lt b hgt]
    simp only [bivRowAdd1, hgt, hne.symm, ne_eq, not_true_eq_false, and_false, false_and, ↓reduceIte]

private lemma bivGet_rowAdd1_left {D : ℕ} (t r₀ : Fin D) (b : Biv D) {y : Fin D}
    (hyt : y ≠ t) (hyr0 : y ≠ r₀) :
    bivGet (bivRowAdd1 t r₀ b) t y = bivGet b t y + bivGet b r₀ y := by
  by_cases hlt : t < y
  · rw [bivGet_of_lt _ hlt, bivGet_of_lt b hlt]
    simp only [bivRowAdd1, hlt, hyr0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  · have hgt : y < t := lt_of_le_of_ne (not_lt.mp hlt) hyt
    rw [bivGet_symm _ t y, bivGet_of_lt _ hgt, bivGet_symm b t y, bivGet_of_lt b hgt]
    simp only [bivRowAdd1, hgt, hyt, hyr0, ne_eq, not_false_eq_true, false_and, and_self, ↓reduceIte]

private def mkPair {D : ℕ} (x y : Fin D) : Fin D × Fin D :=
  if x < y then (x, y) else (y, x)

private lemma mkPair_mem {D : ℕ} {x y : Fin D} (hxy : x ≠ y) : mkPair x y ∈ upperPairs D := by
  simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and, mkPair]
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (not_lt.mp h) hxy.symm

private lemma mkPair_set {D : ℕ} (x y : Fin D) :
    ({(mkPair x y).1, (mkPair x y).2} : Finset (Fin D)) = {x, y} := by
  simp only [mkPair]; split_ifs
  · rfl
  · exact Finset.pair_comm y x

private lemma mkPair_val {D : ℕ} (f : Biv D) {x y : Fin D} (hxy : x ≠ y) :
    f (mkPair x y).1 (mkPair x y).2 = bivGet f x y := by
  by_cases hlt : x < y
  · simp only [mkPair, bivGet, hlt, ↓reduceIte]
  · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hxy.symm
    simp only [mkPair, bivGet, hlt, hgt, ↓reduceIte]

private lemma validPairs_filter_eq {D : ℕ} {a b c d : Fin D}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (upperPairs D ×ˢ upperPairs D).filter
      (fun pq => Disjoint ({pq.1.1, pq.1.2} : Finset (Fin D)) {pq.2.1, pq.2.2} ∧
        ({pq.1.1, pq.1.2} ∪ {pq.2.1, pq.2.2} : Finset (Fin D)) = {a, b, c, d}) =
    {(mkPair a b, mkPair c d), (mkPair c d, mkPair a b),
     (mkPair a c, mkPair b d), (mkPair b d, mkPair a c),
     (mkPair a d, mkPair b c), (mkPair b c, mkPair a d)} := by
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hp, hq⟩, hdisj, hunion⟩
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hpair_eq : ∀ {u v : Fin D} (r : Fin D × Fin D), r.1 < r.2 →
        ({r.1, r.2} : Finset (Fin D)) = {u, v} → r = mkPair u v := fun {u v} r hr heq => by
      have hr1 : r.1 = u ∨ r.1 = v := by
        have : r.1 ∈ ({u, v} : Finset (Fin D)) := heq ▸ by simp
        simpa using this
      have hr2 : r.2 = u ∨ r.2 = v := by
        have : r.2 ∈ ({u, v} : Finset (Fin D)) := heq ▸ by simp
        simpa using this
      rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
      · exfalso; exact ne_of_lt hr (h1.trans h2.symm)
      · simp only [mkPair, h1 ▸ h2 ▸ hr, ↓reduceIte]; exact Prod.ext h1 h2
      · have hvu : v < u := h1 ▸ h2 ▸ hr
        simp only [mkPair, not_lt_of_gt hvu, ↓reduceIte]; exact Prod.ext h1 h2
      · exfalso; exact ne_of_lt hr (h1.trans h2.symm)
    have ha_mem : a ∈ ({p.1, p.2} : Finset (Fin D)) ∨ a ∈ ({q.1, q.2} : Finset (Fin D)) := by
      have : a ∈ ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin D)) := hunion.symm ▸ by simp
      exact Finset.mem_union.mp this
    have hsub_p : ({p.1, p.2} : Finset (Fin D)) ⊆ {a, b, c, d} := hunion ▸ Finset.subset_union_left
    have hsub_q : ({q.1, q.2} : Finset (Fin D)) ⊆ {a, b, c, d} := hunion ▸ Finset.subset_union_right
    have hcompl : ∀ (S T : Finset (Fin D)), Disjoint S T → S ∪ T = {a, b, c, d} →
        (S = {a, b} → T = {c, d}) ∧ (S = {a, c} → T = {b, d}) ∧ (S = {a, d} → T = {b, c}) := by
      intro S T hdj hu
      refine ⟨?_, ?_, ?_⟩ <;> (intro hS; subst hS; ext x; constructor)
      · intro hx
        have hx4 : x ∈ ({a, b, c, d} : Finset (Fin D)) := hu ▸ Finset.mem_union_right _ hx
        have hxn : x ∉ ({a, b} : Finset (Fin D)) := Finset.disjoint_right.mp hdj hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx4 hxn ⊢; tauto
      · intro hx
        have hx4 : x ∈ ({a, b} ∪ T : Finset (Fin D)) := hu.symm ▸ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        rcases Finset.mem_union.mp hx4 with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx h1
          rcases hx with rfl | rfl <;> rcases h1 with h | h <;>
            first | exact absurd h hac.symm | exact absurd h had.symm | exact absurd h hbc.symm | exact absurd h hbd.symm
        · exact h2
      · intro hx
        have hx4 : x ∈ ({a, b, c, d} : Finset (Fin D)) := hu ▸ Finset.mem_union_right _ hx
        have hxn : x ∉ ({a, c} : Finset (Fin D)) := Finset.disjoint_right.mp hdj hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx4 hxn ⊢; tauto
      · intro hx
        have hx4 : x ∈ ({a, c} ∪ T : Finset (Fin D)) := hu.symm ▸ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        rcases Finset.mem_union.mp hx4 with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx h1
          rcases hx with rfl | rfl <;> rcases h1 with h | h <;>
            first | exact absurd h hab.symm | exact absurd h had.symm | exact absurd h hbc | exact absurd h hcd.symm
        · exact h2
      · intro hx
        have hx4 : x ∈ ({a, b, c, d} : Finset (Fin D)) := hu ▸ Finset.mem_union_right _ hx
        have hxn : x ∉ ({a, d} : Finset (Fin D)) := Finset.disjoint_right.mp hdj hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx4 hxn ⊢; tauto
      · intro hx
        have hx4 : x ∈ ({a, d} ∪ T : Finset (Fin D)) := hu.symm ▸ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        rcases Finset.mem_union.mp hx4 with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx h1
          rcases hx with rfl | rfl <;> rcases h1 with h | h <;>
            first | exact absurd h hab.symm | exact absurd h hac.symm | exact absurd h hbd | exact absurd h hcd
        · exact h2
    rcases ha_mem with hap | haq
    · have hp_cases : ({p.1, p.2} : Finset (Fin D)) = {a, b} ∨
          ({p.1, p.2} : Finset (Fin D)) = {a, c} ∨ ({p.1, p.2} : Finset (Fin D)) = {a, d} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hap
        rcases hap with h1 | h2
        · have h2m : p.2 ∈ ({a, b, c, d} : Finset (Fin D)) := hsub_p (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2m
          rcases h2m with h2a | h2b | h2c | h2d
          · exfalso; exact ne_of_lt hp_lt (h1.symm.trans h2a.symm)
          · exact Or.inl (by rw [← h1, h2b])
          · exact Or.inr (Or.inl (by rw [← h1, h2c]))
          · exact Or.inr (Or.inr (by rw [← h1, h2d]))
        · have h1m : p.1 ∈ ({a, b, c, d} : Finset (Fin D)) := hsub_p (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1m
          rcases h1m with h1a | h1b | h1c | h1d
          · exfalso; exact ne_of_lt hp_lt (h1a.trans h2)
          · exact Or.inl (by rw [← h2, h1b, Finset.pair_comm])
          · exact Or.inr (Or.inl (by rw [← h2, h1c, Finset.pair_comm]))
          · exact Or.inr (Or.inr (by rw [← h2, h1d, Finset.pair_comm]))
      have hc := hcompl {p.1, p.2} {q.1, q.2} hdisj hunion
      rcases hp_cases with h1 | h2 | h3
      · left; exact ⟨hpair_eq p hp_lt h1, hpair_eq q hq_lt (hc.1 h1)⟩
      · right; right; left; exact ⟨hpair_eq p hp_lt h2, hpair_eq q hq_lt (hc.2.1 h2)⟩
      · right; right; right; right; left; exact ⟨hpair_eq p hp_lt h3, hpair_eq q hq_lt (hc.2.2 h3)⟩
    · have hq_cases : ({q.1, q.2} : Finset (Fin D)) = {a, b} ∨
          ({q.1, q.2} : Finset (Fin D)) = {a, c} ∨ ({q.1, q.2} : Finset (Fin D)) = {a, d} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at haq
        rcases haq with h1 | h2
        · have h2m : q.2 ∈ ({a, b, c, d} : Finset (Fin D)) := hsub_q (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2m
          rcases h2m with h2a | h2b | h2c | h2d
          · exfalso; exact ne_of_lt hq_lt (h1.symm.trans h2a.symm)
          · exact Or.inl (by rw [← h1, h2b])
          · exact Or.inr (Or.inl (by rw [← h1, h2c]))
          · exact Or.inr (Or.inr (by rw [← h1, h2d]))
        · have h1m : q.1 ∈ ({a, b, c, d} : Finset (Fin D)) := hsub_q (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1m
          rcases h1m with h1a | h1b | h1c | h1d
          · exfalso; exact ne_of_lt hq_lt (h1a.trans h2)
          · exact Or.inl (by rw [← h2, h1b, Finset.pair_comm])
          · exact Or.inr (Or.inl (by rw [← h2, h1c, Finset.pair_comm]))
          · exact Or.inr (Or.inr (by rw [← h2, h1d, Finset.pair_comm]))
      have hc := hcompl {q.1, q.2} {p.1, p.2} hdisj.symm (by rwa [Finset.union_comm])
      rcases hq_cases with h1 | h2 | h3
      · right; left; exact ⟨hpair_eq p hp_lt (hc.1 h1), hpair_eq q hq_lt h1⟩
      · right; right; right; left; exact ⟨hpair_eq p hp_lt (hc.2.1 h2), hpair_eq q hq_lt h2⟩
      · right; right; right; right; right; exact ⟨hpair_eq p hp_lt (hc.2.2 h3), hpair_eq q hq_lt h3⟩
  · have hunion_eq : ∀ u₁ u₂ v₁ v₂ : Fin D, ({u₁, u₂} ∪ {v₁, v₂} : Finset (Fin D)) = {u₁, u₂, v₁, v₂} :=
      fun _ _ _ _ => by ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨mkPair_mem hab, mkPair_mem hcd⟩,
        by rw [mkPair_set, mkPair_set, Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact hac rfl | exact had rfl | exact hbc rfl | exact hbd rfl,
        by rw [mkPair_set, mkPair_set, hunion_eq]⟩
    · exact ⟨⟨mkPair_mem hcd, mkPair_mem hab⟩,
        by rw [mkPair_set, mkPair_set, Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact hac.symm rfl | exact had.symm rfl | exact hbc.symm rfl | exact hbd.symm rfl,
        by rw [mkPair_set, mkPair_set, Finset.union_comm, hunion_eq]⟩
    · exact ⟨⟨mkPair_mem hac, mkPair_mem hbd⟩,
        by rw [mkPair_set, mkPair_set, Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact hab rfl | exact had rfl | exact hbc.symm rfl | exact hcd rfl,
        by rw [mkPair_set, mkPair_set]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨⟨mkPair_mem hbd, mkPair_mem hac⟩,
        by rw [mkPair_set, mkPair_set, Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact hab.symm rfl | exact had.symm rfl | exact hbc rfl | exact hcd.symm rfl,
        by rw [mkPair_set, mkPair_set]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨⟨mkPair_mem had, mkPair_mem hbc⟩,
        by rw [mkPair_set, mkPair_set, Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact hab rfl | exact hac rfl | exact hbd.symm rfl | exact hcd.symm rfl,
        by rw [mkPair_set, mkPair_set]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact ⟨⟨mkPair_mem hbc, mkPair_mem had⟩,
        by rw [mkPair_set, mkPair_set, Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact hab.symm rfl | exact hac.symm rfl | exact hbd rfl | exact hcd rfl,
        by rw [mkPair_set, mkPair_set]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto⟩

private lemma coeff4_four_el {D : ℕ} (b₁ b₂ : Biv D) {a b c d : Fin D}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    coeff4 b₁ b₂ {a, b, c, d} =
      bivGet b₁ a b * bivGet b₂ c d + bivGet b₁ c d * bivGet b₂ a b +
      bivGet b₁ a c * bivGet b₂ b d + bivGet b₁ b d * bivGet b₂ a c +
      bivGet b₁ a d * bivGet b₂ b c + bivGet b₁ b c * bivGet b₂ a d := by
  let p_ab := mkPair a b; let p_cd := mkPair c d
  let p_ac := mkPair a c; let p_bd := mkPair b d
  let p_ad := mkPair a d; let p_bc := mkPair b c
  have hset_ne : ∀ (x₁ y₁ x₂ y₂ : Fin D), ({x₁, y₁} : Finset (Fin D)) ≠ {x₂, y₂} → mkPair x₁ y₁ ≠ mkPair x₂ y₂ :=
    fun x₁ y₁ x₂ y₂ hne heq => hne (by rw [← mkPair_set x₁ y₁, ← mkPair_set x₂ y₂, heq])
  have hne_ab_cd : p_ab ≠ p_cd := hset_ne a b c d (fun h => by
    have : a ∈ ({c, d} : Finset (Fin D)) := h ▸ by simp
    simp [hac, had] at this)
  have hne_ab_ac : p_ab ≠ p_ac := hset_ne a b a c (fun h => by
    have : b ∈ ({a, c} : Finset (Fin D)) := h ▸ by simp
    simp [hab.symm, hbc] at this)
  have hne_ab_bd : p_ab ≠ p_bd := hset_ne a b b d (fun h => by
    have : a ∈ ({b, d} : Finset (Fin D)) := h ▸ by simp
    simp [hab, had] at this)
  have hne_ab_ad : p_ab ≠ p_ad := hset_ne a b a d (fun h => by
    have : b ∈ ({a, d} : Finset (Fin D)) := h ▸ by simp
    simp [hab.symm, hbd] at this)
  have hne_ab_bc : p_ab ≠ p_bc := hset_ne a b b c (fun h => by
    have : a ∈ ({b, c} : Finset (Fin D)) := h ▸ by simp
    simp [hab, hac] at this)
  have hne_cd_ac : p_cd ≠ p_ac := hset_ne c d a c (fun h => by
    have : d ∈ ({a, c} : Finset (Fin D)) := h ▸ by simp
    simp [had.symm, hcd.symm] at this)
  have hne_cd_bd : p_cd ≠ p_bd := hset_ne c d b d (fun h => by
    have : c ∈ ({b, d} : Finset (Fin D)) := h ▸ by simp
    simp [hbc.symm, hcd] at this)
  have hne_cd_ad : p_cd ≠ p_ad := hset_ne c d a d (fun h => by
    have : c ∈ ({a, d} : Finset (Fin D)) := h ▸ by simp
    simp [hac.symm, hcd] at this)
  have hne_cd_bc : p_cd ≠ p_bc := hset_ne c d b c (fun h => by
    have : d ∈ ({b, c} : Finset (Fin D)) := h ▸ by simp
    simp [hbd.symm, hcd.symm] at this)
  have hne_ac_bd : p_ac ≠ p_bd := hset_ne a c b d (fun h => by
    have : a ∈ ({b, d} : Finset (Fin D)) := h ▸ by simp
    simp [hab, had] at this)
  have hne_ac_ad : p_ac ≠ p_ad := hset_ne a c a d (fun h => by
    have : c ∈ ({a, d} : Finset (Fin D)) := h ▸ by simp
    simp [hac.symm, hcd] at this)
  have hne_ac_bc : p_ac ≠ p_bc := hset_ne a c b c (fun h => by
    have : a ∈ ({b, c} : Finset (Fin D)) := h ▸ by simp
    simp [hab, hac] at this)
  have hne_bd_ad : p_bd ≠ p_ad := hset_ne b d a d (fun h => by
    have : b ∈ ({a, d} : Finset (Fin D)) := h ▸ by simp
    simp [hab.symm, hbd] at this)
  have hne_bd_bc : p_bd ≠ p_bc := hset_ne b d b c (fun h => by
    have : d ∈ ({b, c} : Finset (Fin D)) := h ▸ by simp
    simp [hbd.symm, hcd.symm] at this)
  have hne_ad_bc : p_ad ≠ p_bc := hset_ne a d b c (fun h => by
    have : a ∈ ({b, c} : Finset (Fin D)) := h ▸ by simp
    simp [hab, hac] at this)
  have hprod_sum : coeff4 b₁ b₂ {a, b, c, d} =
      ∑ pq ∈ (upperPairs D ×ˢ upperPairs D).filter
        (fun pq => Disjoint ({pq.1.1, pq.1.2} : Finset (Fin D)) {pq.2.1, pq.2.2} ∧
          ({pq.1.1, pq.1.2} ∪ {pq.2.1, pq.2.2} : Finset (Fin D)) = {a, b, c, d}),
        b₁ pq.1.1 pq.1.2 * b₂ pq.2.1 pq.2.2 := by
    simp only [coeff4, Finset.sum_filter, Finset.sum_product]
  rw [hprod_sum, validPairs_filter_eq hab hac had hbc hbd hcd]
  have h1 : (p_ab, p_cd) ∉ ({(p_cd, p_ab), (p_ac, p_bd), (p_bd, p_ac), (p_ad, p_bc), (p_bc, p_ad)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => hne_ab_cd h.1, fun h => hne_ab_ac h.1, fun h => hne_ab_bd h.1,
           fun h => hne_ab_ad h.1, fun h => hne_ab_bc h.1⟩
  have h2 : (p_cd, p_ab) ∉ ({(p_ac, p_bd), (p_bd, p_ac), (p_ad, p_bc), (p_bc, p_ad)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => hne_cd_ac h.1, fun h => hne_cd_bd h.1, fun h => hne_cd_ad h.1, fun h => hne_cd_bc h.1⟩
  have h3 : (p_ac, p_bd) ∉ ({(p_bd, p_ac), (p_ad, p_bc), (p_bc, p_ad)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => hne_ac_bd h.1, fun h => hne_ac_ad h.1, fun h => hne_ac_bc h.1⟩
  have h4 : (p_bd, p_ac) ∉ ({(p_ad, p_bc), (p_bc, p_ad)} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h => hne_bd_ad h.1, fun h => hne_bd_bc h.1⟩
  have h5 : (p_ad, p_bc) ∉ ({(p_bc, p_ad)} : Finset _) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]
    exact fun h => hne_ad_bc h.1
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  rw [mkPair_val b₁ hab, mkPair_val b₂ hcd, mkPair_val b₁ hcd, mkPair_val b₂ hab,
      mkPair_val b₁ hac, mkPair_val b₂ hbd, mkPair_val b₁ hbd, mkPair_val b₂ hac,
      mkPair_val b₁ had, mkPair_val b₂ hbc, mkPair_val b₁ hbc, mkPair_val b₂ had]
  ring

private lemma coeff4_rowAdd1_not_t {D : ℕ} {t r₀ : Fin D} (β₁ β₂ : Biv D)
    {Q : Finset (Fin D)} (htQ : t ∉ Q) :
    coeff4 (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂) Q = coeff4 β₁ β₂ Q := by
  have hbra : ∀ (b : Biv D) (p : Fin D × Fin D), p ∈ upperPairs D → p.1 ≠ t → p.2 ≠ t →
      bivRowAdd1 t r₀ b p.1 p.2 = b p.1 p.2 := fun b p hp hp1 hp2 => by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    simp only [bivRowAdd1, hlt, hp1, hp2, false_and, ↓reduceIte]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  split_ifs with h
  · rcases h with ⟨_, hU⟩
    have hp1 : p.1 ≠ t := fun he => htQ (hU ▸ by simp [he])
    have hp2 : p.2 ≠ t := fun he => htQ (hU ▸ by simp [he])
    have hq1 : q.1 ≠ t := fun he => htQ (hU ▸ by simp [he])
    have hq2 : q.2 ≠ t := fun he => htQ (hU ▸ by simp [he])
    rw [hbra β₁ p hp hp1 hp2, hbra β₂ q hq hq1 hq2]
  · rfl

private lemma coeff4_rowAdd1_both {D : ℕ} {t r₀ : Fin D} (hne : t ≠ r₀) (β₁ β₂ : Biv D)
    {Q : Finset (Fin D)} (hQ : Q ∈ quadsFinset D) (htQ : t ∈ Q) (hr0Q : r₀ ∈ Q) :
    coeff4 (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂) Q = coeff4 β₁ β₂ Q := by
  have hcard : Q.card = 4 := (Finset.mem_filter.mp hQ).2
  have hcard2 : ((Q.erase t).erase r₀).card = 2 := by
    have hr0' : r₀ ∈ Q.erase t := Finset.mem_erase.mpr ⟨hne.symm, hr0Q⟩
    rw [Finset.card_erase_of_mem hr0', Finset.card_erase_of_mem htQ, hcard]
  obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hcard2
  have ha_mem : a ∈ (Q.erase t).erase r₀ := hab_eq ▸ by simp
  have hb_mem : b ∈ (Q.erase t).erase r₀ := hab_eq ▸ by simp
  have har0 : a ≠ r₀ := (Finset.mem_erase.mp ha_mem).1
  have hat : a ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).1
  have hbr0 : b ≠ r₀ := (Finset.mem_erase.mp hb_mem).1
  have hbt : b ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).1
  have hQeq : Q = {t, r₀, a, b} := by
    ext x; constructor
    · intro hx
      by_cases hxt : x = t
      · simp [hxt]
      · by_cases hxr0 : x = r₀
        · simp [hxr0]
        · have : x ∈ ({a, b} : Finset (Fin D)) := hab_eq ▸ Finset.mem_erase.mpr ⟨hxr0, Finset.mem_erase.mpr ⟨hxt, hx⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact htQ
      · exact hr0Q
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).2
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).2
  rw [hQeq, coeff4_four_el _ _ hne hat.symm hbt.symm har0.symm hbr0.symm hab,
      coeff4_four_el _ _ hne hat.symm hbt.symm har0.symm hbr0.symm hab]
  rw [bivGet_rowAdd1_tr0 hne β₁, bivGet_rowAdd1_ne t r₀ β₂ hab hat hbt,
      bivGet_rowAdd1_ne t r₀ β₁ hab hat hbt, bivGet_rowAdd1_tr0 hne β₂,
      bivGet_rowAdd1_left t r₀ β₁ hat har0, bivGet_rowAdd1_ne t r₀ β₂ hbr0.symm hne.symm hbt,
      bivGet_rowAdd1_ne t r₀ β₁ hbr0.symm hne.symm hbt, bivGet_rowAdd1_left t r₀ β₂ hat har0,
      bivGet_rowAdd1_left t r₀ β₁ hbt hbr0, bivGet_rowAdd1_ne t r₀ β₂ har0.symm hne.symm hat,
      bivGet_rowAdd1_ne t r₀ β₁ har0.symm hne.symm hat, bivGet_rowAdd1_left t r₀ β₂ hbt hbr0]
  ring_nf
  simp [show (2 : ZMod 2) = 0 from rfl]

private lemma coeff4_rowAdd1_t_only {D : ℕ} {t r₀ : Fin D} (β₁ β₂ : Biv D)
    {Q : Finset (Fin D)} (hQ : Q ∈ quadsFinset D) (htQ : t ∈ Q) (hr0Q : r₀ ∉ Q) :
    coeff4 (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂) Q =
      coeff4 β₁ β₂ Q + coeff4 β₁ β₂ (insert r₀ (Q.erase t)) := by
  have hcard : Q.card = 4 := (Finset.mem_filter.mp hQ).2
  have hcard3 : (Q.erase t).card = 3 := by rw [Finset.card_erase_of_mem htQ, hcard]
  obtain ⟨a, b, c, hab, hac, hbc, habc_eq⟩ := Finset.card_eq_three.mp hcard3
  have ha_m : a ∈ Q.erase t := habc_eq ▸ by simp
  have hb_m : b ∈ Q.erase t := habc_eq ▸ by simp
  have hc_m : c ∈ Q.erase t := habc_eq ▸ by simp
  have hat : a ≠ t := (Finset.mem_erase.mp ha_m).1
  have hbt : b ≠ t := (Finset.mem_erase.mp hb_m).1
  have hct : c ≠ t := (Finset.mem_erase.mp hc_m).1
  have har0 : a ≠ r₀ := fun h => hr0Q (h ▸ (Finset.mem_erase.mp ha_m).2)
  have hbr0 : b ≠ r₀ := fun h => hr0Q (h ▸ (Finset.mem_erase.mp hb_m).2)
  have hcr0 : c ≠ r₀ := fun h => hr0Q (h ▸ (Finset.mem_erase.mp hc_m).2)
  have hQeq : Q = {t, a, b, c} := by rw [← Finset.insert_erase htQ, habc_eq]
  have hQ'eq : insert r₀ (Q.erase t) = {r₀, a, b, c} := by rw [habc_eq]
  rw [hQ'eq, hQeq,
      coeff4_four_el _ _ hat.symm hbt.symm hct.symm hab hac hbc,
      coeff4_four_el _ _ hat.symm hbt.symm hct.symm hab hac hbc,
      coeff4_four_el _ _ har0.symm hbr0.symm hcr0.symm hab hac hbc]
  rw [bivGet_rowAdd1_left t r₀ β₁ hat har0, bivGet_rowAdd1_ne t r₀ β₂ hbc hbt hct,
      bivGet_rowAdd1_ne t r₀ β₁ hbc hbt hct, bivGet_rowAdd1_left t r₀ β₂ hat har0,
      bivGet_rowAdd1_left t r₀ β₁ hbt hbr0, bivGet_rowAdd1_ne t r₀ β₂ hac hat hct,
      bivGet_rowAdd1_ne t r₀ β₁ hac hat hct, bivGet_rowAdd1_left t r₀ β₂ hbt hbr0,
      bivGet_rowAdd1_left t r₀ β₁ hct hcr0, bivGet_rowAdd1_ne t r₀ β₂ hab hat hbt,
      bivGet_rowAdd1_ne t r₀ β₁ hab hat hbt, bivGet_rowAdd1_left t r₀ β₂ hct hcr0]
  ring

/-- Helper: double-contraction invariance under `rowAdd1 M t r₀` (`t ≠ r₀`). -/
lemma contractBiv4_rowAdd1 {N D : ℕ} (M : Fin D → Fin N → ZMod 2) {t r₀ : Fin D} (hne : t ≠ r₀)
    (β₁ β₂ : Biv D) :
    contractBiv4 M β₁ β₂ + contractBiv4 (rowAdd1 M t r₀) (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂) ∈
      PolyLt N (D - 4) := by
  let M' := rowAdd1 M t r₀
  let quads := quadsFinset D
  rw [contractBiv4_eq_sum_quads M β₁ β₂,
      contractBiv4_eq_sum_quads M' (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂)]
  rw [← Finset.sum_add_distrib]
  let B1 := quads.filter fun Q => t ∈ Q ∧ r₀ ∉ Q
  let B2 := quads.filter fun Q => t ∉ Q ∧ r₀ ∈ Q
  let Brest := quads.filter fun Q => ¬ ((t ∈ Q ∧ r₀ ∉ Q) ∨ (t ∉ Q ∧ r₀ ∈ Q))
  have hpart : ∀ f : Finset (Fin D) → F2Fun N,
      ∑ Q ∈ quads, f Q = (∑ Q ∈ B1, f Q) + (∑ Q ∈ B2, f Q) + (∑ Q ∈ Brest, f Q) := fun f => by
    rw [← Finset.sum_filter_add_sum_filter_not quads (fun Q => (t ∈ Q ∧ r₀ ∉ Q) ∨ (t ∉ Q ∧ r₀ ∈ Q))]
    congr 1
    rw [← Finset.sum_union]
    · congr 1; ext Q; simp only [B1, B2, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro Q h1 h2
      simp only [B1, B2, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
  rw [hpart]
  have hB12 : (∑ Q ∈ B1, (coeff4 β₁ β₂ Q • linProdOn M (Finset.univ \ Q) +
        coeff4 (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂) Q • linProdOn M' (Finset.univ \ Q))) +
      (∑ Q ∈ B2, (coeff4 β₁ β₂ Q • linProdOn M (Finset.univ \ Q) +
        coeff4 (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂) Q • linProdOn M' (Finset.univ \ Q))) = 0 := by
    have hB1_simp : ∑ Q ∈ B1, (coeff4 β₁ β₂ Q • linProdOn M (Finset.univ \ Q) +
        coeff4 (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂) Q • linProdOn M' (Finset.univ \ Q)) =
      ∑ Q ∈ B1, coeff4 β₁ β₂ (insert r₀ (Q.erase t)) • linProdOn M (Finset.univ \ Q) := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hQm := (Finset.mem_filter.mp hQ).1
      rcases (Finset.mem_filter.mp hQ).2 with ⟨htQ, hr0Q⟩
      rw [coeff4_rowAdd1_t_only β₁ β₂ hQm htQ hr0Q,
          linProdOn_rowAdd1_eq_of_notMem_t M t r₀ _ (by simp [htQ]), add_smul]
      funext x; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
    have hB2_simp : ∑ Q ∈ B2, (coeff4 β₁ β₂ Q • linProdOn M (Finset.univ \ Q) +
        coeff4 (bivRowAdd1 t r₀ β₁) (bivRowAdd1 t r₀ β₂) Q • linProdOn M' (Finset.univ \ Q)) =
      ∑ Q ∈ B2, coeff4 β₁ β₂ Q • linProdOn M (Finset.univ \ insert t (Q.erase r₀)) := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rcases (Finset.mem_filter.mp hQ).2 with ⟨htQ, hr0Q⟩
      rw [coeff4_rowAdd1_not_t β₁ β₂ htQ,
          linProdOn_rowAdd1_split_r0 M hne _ (by simp [htQ]) (by simp [hr0Q]), smul_add]
      have hset : insert r₀ ((Finset.univ \ Q).erase t) = Finset.univ \ insert t (Q.erase r₀) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨hxt, hxQ⟩)
          · rintro (h | ⟨h, _⟩)
            · exact hne h.symm
            · exact h rfl
          · rintro (rfl | ⟨_, hx⟩)
            · exact hxt rfl
            · exact hxQ hx
        · intro hx
          by_cases hxr0 : x = r₀
          · exact Or.inl hxr0
          · exact Or.inr ⟨fun hxt => hx (Or.inl hxt), fun hxQ => hx (Or.inr ⟨hxr0, hxQ⟩)⟩
      rw [hset]
      funext x; simp only [Pi.add_apply]; rw [← add_assoc, z2_add_self, zero_add]
    rw [hB1_simp, hB2_simp]
    have hbij : ∑ Q ∈ B1, coeff4 β₁ β₂ (insert r₀ (Q.erase t)) • linProdOn M (Finset.univ \ Q) =
        ∑ Q ∈ B2, coeff4 β₁ β₂ Q • linProdOn M (Finset.univ \ insert t (Q.erase r₀)) := by
      refine Finset.sum_bij (fun Q _ => insert r₀ (Q.erase t)) ?_ ?_ ?_ ?_
      · intro Q hQ
        have hQm := (Finset.mem_filter.mp hQ).1
        rcases (Finset.mem_filter.mp hQ).2 with ⟨htQ, hr0Q⟩
        have hcard : Q.card = 4 := (Finset.mem_filter.mp hQm).2
        have hr0_not : r₀ ∉ Q.erase t := fun h => hr0Q (Finset.mem_erase.mp h).2
        simp only [B2, quads, quadsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by simp [hne], Finset.mem_insert_self r₀ _⟩
        rw [Finset.card_insert_of_notMem hr0_not, Finset.card_erase_of_mem htQ, hcard]
      · intro Q₁ hQ₁ Q₂ hQ₂ heq
        rcases (Finset.mem_filter.mp hQ₁).2 with ⟨ht1, hr01⟩
        rcases (Finset.mem_filter.mp hQ₂).2 with ⟨ht2, hr02⟩
        have h1 := congrArg (fun A => insert t (A.erase r₀)) heq
        have hinv : ∀ Q : Finset (Fin D), t ∈ Q → r₀ ∉ Q → insert t ((insert r₀ (Q.erase t)).erase r₀) = Q := by
          intro Q htQ hr0Q
          rw [Finset.erase_insert (fun h => hr0Q (Finset.mem_erase.mp h).2), Finset.insert_erase htQ]
        rwa [hinv Q₁ ht1 hr01, hinv Q₂ ht2 hr02] at h1
      · intro Q hQ
        have hQm := (Finset.mem_filter.mp hQ).1
        rcases (Finset.mem_filter.mp hQ).2 with ⟨htQ, hr0Q⟩
        have hcard : Q.card = 4 := (Finset.mem_filter.mp hQm).2
        have ht_not : t ∉ Q.erase r₀ := fun h => htQ (Finset.mem_erase.mp h).2
        refine ⟨insert t (Q.erase r₀), ?_, ?_⟩
        · simp only [B1, quads, quadsFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, Finset.mem_insert_self t _, by simp [hne.symm]⟩
          rw [Finset.card_insert_of_notMem ht_not, Finset.card_erase_of_mem hr0Q, hcard]
        · rw [Finset.erase_insert ht_not, Finset.insert_erase hr0Q]
      · intro Q hQ
        rcases (Finset.mem_filter.mp hQ).2 with ⟨htQ, hr0Q⟩
        rw [Finset.erase_insert (fun h => hr0Q (Finset.mem_erase.mp h).2), Finset.insert_erase htQ]
    rw [hbij]; funext x; simp only [Pi.add_apply, Pi.zero_apply, z2_add_self]
  rw [hB12, zero_add]
  refine Submodule.sum_mem _ fun Q hQ => ?_
  have hQm := (Finset.mem_filter.mp hQ).1
  have hcard : Q.card = 4 := (Finset.mem_filter.mp hQm).2
  have hcond := (Finset.mem_filter.mp hQ).2
  by_cases htQ : t ∈ Q
  · have hr0Q : r₀ ∈ Q := by by_contra h; exact hcond (Or.inl ⟨htQ, h⟩)
    rw [coeff4_rowAdd1_both hne β₁ β₂ hQm htQ hr0Q,
        linProdOn_rowAdd1_eq_of_notMem_t M t r₀ _ (by simp [htQ])]
    have hz : coeff4 β₁ β₂ Q • linProdOn M (Finset.univ \ Q) +
        coeff4 β₁ β₂ Q • linProdOn M (Finset.univ \ Q) = 0 := by
      funext x; simp only [Pi.add_apply, Pi.zero_apply, z2_add_self]
    rw [hz]; exact Submodule.zero_mem _
  · have hr0Q : r₀ ∉ Q := fun h => hcond (Or.inr ⟨htQ, h⟩)
    rw [coeff4_rowAdd1_not_t β₁ β₂ htQ, ← smul_add]
    have hmem := linProdOn_rowAdd1_mem M hne (Finset.univ \ Q) (by simp [htQ]) (by simp [hr0Q])
    have hcard_sdiff : (Finset.univ \ Q).card = D - 4 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
    rw [hcard_sdiff] at hmem
    exact Submodule.smul_mem _ _ hmem

/-- Multi-row elimination: simultaneously add `c r • row r₀` to every row `r ≠ r₀`. -/
lemma exists_rowReduce_biv {N D : ℕ} (M : Fin D → Fin N → ZMod 2) (r₀ : Fin D) (c : Fin D → ZMod 2)
    (hc0 : c r₀ = 0) :
    ∃ (T : Biv D →ₗ[ZMod 2] Biv D),
      let M' : Fin D → Fin N → ZMod 2 := fun r i => M r i + c r * M r₀ i
      (∀ u, Annihilates M' u ↔ Annihilates M u) ∧
      (linProd M + linProd M') ∈ PolyLt N D ∧
      (∀ β, contractBiv2 M β + contractBiv2 M' (T β) ∈ PolyLt N (D - 2)) ∧
      (∀ β₁ β₂, contractBiv4 M β₁ β₂ + contractBiv4 M' (T β₁) (T β₂) ∈ PolyLt N (D - 4)) := by
  -- Prove by induction on the Finset S = univ.filter (fun r => c r = 1) (note r₀ ∉ S)!
  have hstep : ∀ (S : Finset (Fin D)), r₀ ∉ S →
      ∃ (T : Biv D →ₗ[ZMod 2] Biv D),
        let MS : Fin D → Fin N → ZMod 2 := fun r i => if r ∈ S then M r i + M r₀ i else M r i
        (∀ u, Annihilates MS u ↔ Annihilates M u) ∧
        (linProd M + linProd MS) ∈ PolyLt N D ∧
        (∀ β, contractBiv2 M β + contractBiv2 MS (T β) ∈ PolyLt N (D - 2)) ∧
        (∀ β₁ β₂, contractBiv4 M β₁ β₂ + contractBiv4 MS (T β₁) (T β₂) ∈ PolyLt N (D - 4)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        have hM0 : (fun r i => if r ∈ (∅ : Finset (Fin D)) then M r i + M r₀ i else M r i) = M := by
          funext r i; simp
        refine ⟨LinearMap.id, fun u => by rw [hM0], ?_, fun β => ?_, fun β₁ β₂ => ?_⟩
        · rw [hM0]
          have hz : linProd M + linProd M = 0 := by funext x; simp [z2_add_self]
          rw [hz]; exact Submodule.zero_mem _
        · rw [hM0, LinearMap.id_apply]
          have hz : contractBiv2 M β + contractBiv2 M β = 0 := by funext x; simp [z2_add_self]
          rw [hz]; exact Submodule.zero_mem _
        · rw [hM0, LinearMap.id_apply, LinearMap.id_apply]
          have hz : contractBiv4 M β₁ β₂ + contractBiv4 M β₁ β₂ = 0 := by funext x; simp [z2_add_self]
          rw [hz]; exact Submodule.zero_mem _
    | @insert t S' htS' ih =>
        intro hr0_not
        have htr0 : t ≠ r₀ := fun h => hr0_not (h ▸ Finset.mem_insert_self t S')
        have hr0_not' : r₀ ∉ S' := fun h => hr0_not (Finset.mem_insert_of_mem h)
        obtain ⟨T', hann', hprod', hb2', hb4'⟩ := ih hr0_not'
        let MS' : Fin D → Fin N → ZMod 2 := fun r i => if r ∈ S' then M r i + M r₀ i else M r i
        have hM_eq : (fun r i => if r ∈ insert t S' then M r i + M r₀ i else M r i) =
            rowAdd1 MS' t r₀ := by
          funext r i
          simp only [rowAdd1, MS', Finset.mem_insert]
          by_cases hrt : r = t
          · subst hrt; simp [htS', hr0_not']
          · simp [hrt]
        refine ⟨(bivRowAdd1_linear t r₀).comp T', ?_, ?_, ?_, ?_⟩
        · intro u; rw [hM_eq, annihilates_rowAdd1 MS' htr0, hann']
        · rw [hM_eq]
          have htri : linProd M + linProd (rowAdd1 MS' t r₀) =
              (linProd M + linProd MS') + (linProd MS' + linProd (rowAdd1 MS' t r₀)) := by
            funext x; simp only [Pi.add_apply]; rw [add_assoc, ← add_assoc (linProd MS' x), z2_add_self, zero_add]
          rw [htri]; exact Submodule.add_mem _ hprod' (linProd_rowAdd1_diff MS' htr0)
        · intro β; rw [hM_eq]
          change contractBiv2 M β + contractBiv2 (rowAdd1 MS' t r₀) (bivRowAdd1 t r₀ (T' β)) ∈ PolyLt N (D - 2)
          have htri : contractBiv2 M β + contractBiv2 (rowAdd1 MS' t r₀) (bivRowAdd1 t r₀ (T' β)) =
              (contractBiv2 M β + contractBiv2 MS' (T' β)) +
              (contractBiv2 MS' (T' β) + contractBiv2 (rowAdd1 MS' t r₀) (bivRowAdd1 t r₀ (T' β))) := by
            funext x; simp only [Pi.add_apply]; rw [add_assoc, ← add_assoc (contractBiv2 MS' (T' β) x), z2_add_self, zero_add]
          rw [htri]; exact Submodule.add_mem _ (hb2' β) (contractBiv2_rowAdd1 MS' htr0 (T' β))
        · intro β₁ β₂; rw [hM_eq]
          change contractBiv4 M β₁ β₂ +
            contractBiv4 (rowAdd1 MS' t r₀) (bivRowAdd1 t r₀ (T' β₁)) (bivRowAdd1 t r₀ (T' β₂)) ∈ PolyLt N (D - 4)
          have htri : contractBiv4 M β₁ β₂ +
                contractBiv4 (rowAdd1 MS' t r₀) (bivRowAdd1 t r₀ (T' β₁)) (bivRowAdd1 t r₀ (T' β₂)) =
              (contractBiv4 M β₁ β₂ + contractBiv4 MS' (T' β₁) (T' β₂)) +
              (contractBiv4 MS' (T' β₁) (T' β₂) +
                contractBiv4 (rowAdd1 MS' t r₀) (bivRowAdd1 t r₀ (T' β₁)) (bivRowAdd1 t r₀ (T' β₂))) := by
            funext x; simp only [Pi.add_apply]
            rw [add_assoc, ← add_assoc (contractBiv4 MS' (T' β₁) (T' β₂) x), z2_add_self, zero_add]
          rw [htri]; exact Submodule.add_mem _ (hb4' β₁ β₂) (contractBiv4_rowAdd1 MS' htr0 (T' β₁) (T' β₂))
  let S : Finset (Fin D) := Finset.univ.filter fun r => c r = 1
  have hr0_not : r₀ ∉ S := by simp [S, hc0]
  obtain ⟨T, hann, hprod, hb2, hb4⟩ := hstep S hr0_not
  have hMeq : (fun r i => M r i + c r * M r₀ i) = (fun r i => if r ∈ S then M r i + M r₀ i else M r i) := by
    funext r i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases z2_eq_zero_or_one (c r) with h | h <;> simp [h]
  refine ⟨T, ?_⟩
  dsimp only
  rw [hMeq]
  exact ⟨hann, hprod, hb2, hb4⟩

end BladeContraction

/-! ## Section 1.3: Master Degree-Limit Mixed-Difference & Bivector-Contraction Theorem -/

section MasterMixedDiff

/-- Pullback difference identity for substituting `z = q(x)` when `q(x ⊕ u) = q(x)`:
    if `u' = Fin.snoc u (z2ToBool δ)`, then `Δ_u (G(·, q(·)))` expands via `D_u + δ E + δ E D_u`. -/
private lemma boolDiff_subst_eq_of_inv {N : ℕ} (G : F2Fun (N + 1)) (q : (Fin N → Bool) → Bool)
    (u : Fin N → Bool) (hq : ∀ x, q (fun i => xor (x i) (u i)) = q x) (δ : ZMod 2) (x : Fin N → Bool) :
    let u' : Fin (N + 1) → Bool := Fin.snoc (α := fun _ => Bool) u (z2ToBool δ)
    let y : Fin (N + 1) → Bool := Fin.snoc (α := fun _ => Bool) x (q x)
    boolDiff u (fun t => G (Fin.snoc (α := fun _ => Bool) t (q t))) x =
      boolDiff u' G y + δ * boolDiff (lastDir N) G y + δ * boolDiff (lastDir N) (boolDiff u' G) y := by
  intro u' y
  have hsnoc : Fin.snoc (α := fun _ => Bool) (fun i => xor (x i) (u i)) (q (fun i => xor (x i) (u i))) =
      fun j => xor (y j) (Fin.snoc (α := fun _ => Bool) u false j) := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [y, hq x, Fin.snoc_last]
    · intro i; simp [y, Fin.snoc_castSucc]
  rcases z2_eq_zero_or_one δ with rfl | rfl
  · have hu' : u' = Fin.snoc (α := fun _ => Bool) u false := rfl
    simp only [boolDiff, zero_mul, add_zero, hsnoc, hu']; rfl
  · have hu' : u' = Fin.snoc (α := fun _ => Bool) u true := rfl
    simp only [boolDiff, one_mul, hsnoc]
    have h1 : (fun j => xor (y j) (Fin.snoc (α := fun _ => Bool) u false j)) =
        (fun j => xor (xor (y j) (lastDir N j)) (u' j)) := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [lastDir, hu', Fin.snoc_last]
      · intro i; simp [lastDir, hu', Fin.snoc_castSucc]
    rw [h1]
    set a := G (fun j => xor (xor (y j) (lastDir N j)) (u' j))
    set b := G (fun j => xor (y j) (u' j))
    set c := G (fun j => xor (y j) (lastDir N j))
    set d := G y
    ring_nf
    simp [show (2 : ZMod 2) = 0 from rfl, show (3 : ZMod 2) = 1 from rfl]

/-- Double-difference pullback identity for `z = q(x)` when `q` is invariant under both `u` and `v`. -/
private lemma boolDiff2_subst_eq_of_inv {N : ℕ} (G : F2Fun (N + 1)) (q : (Fin N → Bool) → Bool)
    (u v : Fin N → Bool)
    (hqu : ∀ x, q (fun i => xor (x i) (u i)) = q x)
    (hqv : ∀ x, q (fun i => xor (x i) (v i)) = q x)
    (δu δv : ZMod 2) (x : Fin N → Bool) :
    let u' : Fin (N + 1) → Bool := Fin.snoc (α := fun _ => Bool) u (z2ToBool δu)
    let v' : Fin (N + 1) → Bool := Fin.snoc (α := fun _ => Bool) v (z2ToBool δv)
    let E := boolDiff (lastDir N)
    let y : Fin (N + 1) → Bool := Fin.snoc (α := fun _ => Bool) x (q x)
    boolDiff u (boolDiff v (fun t => G (Fin.snoc (α := fun _ => Bool) t (q t)))) x =
      boolDiff u' (boolDiff v' G) y +
      δu * E (boolDiff v' G) y +
      δv * E (boolDiff u' G) y +
      (δu + δv) * E (boolDiff u' (boolDiff v' G)) y := by
  intro u' v' E y
  -- Expand outer boolDiff u on the function F_v := boolDiff v (G(·, q(·)))
  have hFv : boolDiff v (fun t => G (Fin.snoc (α := fun _ => Bool) t (q t))) =
      fun t =>
        let yt := Fin.snoc (α := fun _ => Bool) t (q t)
        (boolDiff v' G + δv • E G + δv • E (boolDiff v' G)) yt := by
    funext t
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, E, v'] using boolDiff_subst_eq_of_inv G q v hqv δv t
  rw [hFv]
  have h1 := boolDiff_subst_eq_of_inv (boolDiff v' G + δv • E G + δv • E (boolDiff v' G)) q u hqu δu x
  change boolDiff u (fun t => (boolDiff v' G + δv • E G + δv • E (boolDiff v' G)) (Fin.snoc (α := fun _ => Bool) t (q t))) x =
    boolDiff u' (boolDiff v' G + δv • E G + δv • E (boolDiff v' G)) y +
    δu * E (boolDiff v' G + δv • E G + δv • E (boolDiff v' G)) y +
    δu * E (boolDiff u' (boolDiff v' G + δv • E G + δv • E (boolDiff v' G))) y at h1
  rw [h1]
  simp only [E, boolDiff_add, boolDiff_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hEE : ∀ f : F2Fun (N + 1), boolDiff (lastDir N) (boolDiff (lastDir N) f) = 0 := fun f => boolDiff_self (lastDir N) f
  have hEu' : ∀ f : F2Fun (N + 1), boolDiff u' (boolDiff (lastDir N) f) = boolDiff (lastDir N) (boolDiff u' f) := fun f => boolDiff_comm u' (lastDir N) f
  rw [hEu' G, hEu' (boolDiff v' G), hEE G, hEE (boolDiff v' G), hEE (boolDiff u' G),
      hEE (boolDiff u' (boolDiff v' G))]
  simp only [Pi.zero_apply, mul_zero, add_zero]
  set A := boolDiff u' (boolDiff v' G) y
  set B := boolDiff (lastDir N) (boolDiff v' G) y
  set C := boolDiff (lastDir N) (boolDiff u' G) y
  set D0 := boolDiff (lastDir N) (boolDiff u' (boolDiff v' G)) y
  ring

/-- Embed a bivector `γ : Biv (g + 1)` into `Biv (g + 2)` by dropping row `r₀` and setting `(r₀, last) := δ`. -/
def liftBiv {g : ℕ} (r₀ : Fin (g + 1)) (γ : Biv (g + 1)) (δ : ZMod 2) : Biv (g + 2) :=
  fun a b =>
    if a < b then
      Fin.lastCases
        0
        (fun a' =>
          Fin.lastCases
            (if a' = r₀ then δ else 0)
            (fun b' => if a' ≠ r₀ ∧ b' ≠ r₀ then γ a' b' else 0)
            b)
        a
    else 0

/-- Linear map lifting `γ : Biv (g + 1)` (dropping `r₀`) into `Biv (g + 2)` with `δ = 0`. -/
def liftBivLin {g : ℕ} (r₀ : Fin (g + 1)) : Biv (g + 1) →ₗ[ZMod 2] Biv (g + 2) where
  toFun γ := liftBiv r₀ γ 0
  map_add' γ₁ γ₂ := by
    funext a b; simp only [liftBiv, Pi.add_apply]
    split_ifs
    · refine Fin.lastCases (by simp) (fun a' => ?_) a
      refine Fin.lastCases (by simp) (fun b' => ?_) b
      simp; split_ifs <;> simp
    · simp
  map_smul' c γ := by
    funext a b; simp only [liftBiv, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · refine Fin.lastCases (by simp) (fun a' => ?_) a
      refine Fin.lastCases (by simp) (fun b' => ?_) b
      simp
    · simp

/-- Pure basis bivector for pair `(r₀.castSucc, Fin.last (g + 1))` in `Biv (g + 2)`. -/
def basisBivLast {g : ℕ} (r₀ : Fin (g + 1)) : Biv (g + 2) :=
  liftBiv r₀ 0 1

lemma liftBiv_eq_add {g : ℕ} (r₀ : Fin (g + 1)) (γ : Biv (g + 1)) (δ : ZMod 2) :
    liftBiv r₀ γ δ = liftBivLin r₀ γ + δ • basisBivLast r₀ := by
  funext a b
  simp only [liftBiv, liftBivLin, basisBivLast, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · refine Fin.lastCases (by simp) (fun a' => ?_) a
    refine Fin.lastCases (by simp) (fun b' => ?_) b
    simp
  · simp

/-- Helper: substituting `z = q(x)` into `linProdOn M' s` when `M' r₀ (last) = 1`, `M' r (last) = 0` (`r ≠ r₀`),
    and `r₀ ∈ s`, matches `linProdOn L (insert last (s.image castSucc))` modulo `PolyLt N (s.card + 1)`. -/
private lemma subst_linProdOn_with_r0 {N g : ℕ}
    (M' : Fin (g + 1) → Fin (N + 1) → ZMod 2) (r₀ : Fin (g + 1))
    (hlast : ∀ r : Fin (g + 1), M' r (Fin.last N) = if r = r₀ then 1 else 0)
    (G0 : MCGate N)
    (L : Fin (g + 2) → Fin N → ZMod 2)
    (hL : L = Fin.lastCases (fun i => boolToZ2 (G0.right.mask i))
      (fun r i => if r = r₀ then boolToZ2 (G0.left.mask i) else M' r i.castSucc))
    (s : Finset (Fin (g + 1))) (hr0 : r₀ ∈ s) :
    let q : (Fin N → Bool) → Bool := fun x => G0.left.eval x && G0.right.eval x
    ((fun x => linProdOn M' s (Fin.snoc (α := fun _ => Bool) x (q x))) +
      linProdOn L (insert (Fin.last (g + 1)) (s.image Fin.castSucc))) ∈ PolyLt N (s.card + 1) := by
  intro q
  let P_rest : F2Fun N := fun x => ∏ r ∈ s.erase r₀, evalLin (fun i => M' r i.castSucc) x
  have hPrest : P_rest ∈ PolyLe N (s.card - 1) := by
    have h1 : P_rest = linProdOn (fun r i => M' r i.castSucc) (s.erase r₀) := rfl
    rw [h1, ← Finset.card_erase_of_mem hr0]
    exact linProdOn_mem_polyLe _ _
  have h1 : ∀ x : Fin N → Bool,
      linProdOn M' s (Fin.snoc (α := fun _ => Bool) x (q x)) =
        (evalLin (fun i => M' r₀ i.castSucc) x + boolToZ2 (q x)) * P_rest x := fun x => by
    simp only [linProdOn, P_rest]
    rw [← Finset.mul_prod_erase s _ hr0]
    congr 1
    · simp only [evalLin, Fin.sum_univ_castSucc, hlast r₀, ↓reduceIte, one_mul, Fin.snoc_last]
      congr 1; exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
    · refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      simp only [evalLin, Fin.sum_univ_castSucc, hlast r, hne, ↓reduceIte, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
  have h2 : ∀ x : Fin N → Bool,
      linProdOn L (insert (Fin.last (g + 1)) (s.image Fin.castSucc)) x =
        (evalLin (fun i => boolToZ2 (G0.left.mask i)) x *
         evalLin (fun i => boolToZ2 (G0.right.mask i)) x) * P_rest x := fun x => by
    simp only [linProdOn, P_rest]
    have hnot : Fin.last (g + 1) ∉ s.image Fin.castSucc := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro r _; exact Fin.castSucc_ne_last r
    rw [Finset.prod_insert hnot,
        Finset.prod_image (fun a _ b _ hab => Fin.castSucc_injective (g + 1) hab),
        ← Finset.mul_prod_erase s _ hr0]
    have hlastL : evalLin (L (Fin.last (g + 1))) x = evalLin (fun i => boolToZ2 (G0.right.mask i)) x := by
      simp [hL]
    have hr0L : evalLin (L r₀.castSucc) x = evalLin (fun i => boolToZ2 (G0.left.mask i)) x := by
      simp [hL]
    have hrestL : ∏ r ∈ s.erase r₀, evalLin (L r.castSucc) x =
        ∏ r ∈ s.erase r₀, evalLin (fun i => M' r i.castSucc) x :=
      Finset.prod_congr rfl fun r hr => by simp [hL, (Finset.mem_erase.mp hr).1]
    rw [hlastL, hr0L, hrestL]; ring
  let D_fac : F2Fun N := fun x =>
    evalLin (fun i => M' r₀ i.castSucc) x + boolToZ2 (q x) +
      evalLin (fun i => boolToZ2 (G0.left.mask i)) x * evalLin (fun i => boolToZ2 (G0.right.mask i)) x
  have hD_fac : D_fac ∈ PolyLe N 1 := by
    have heq : D_fac = evalLin (fun i => M' r₀ i.castSucc) +
        (fun _ => boolToZ2 G0.left.const * boolToZ2 G0.right.const) +
        boolToZ2 G0.left.const • evalLin (fun i => boolToZ2 (G0.right.mask i)) +
        boolToZ2 G0.right.const • evalLin (fun i => boolToZ2 (G0.left.mask i)) := by
      funext x
      simp only [D_fac, q, evalLin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, boolToZ2_and, mcAffine_eval_z2]
      set cL := boolToZ2 G0.left.const
      set cR := boolToZ2 G0.right.const
      set U := ∑ i : Fin N, boolToZ2 (G0.left.mask i) * boolToZ2 (x i)
      set V := ∑ i : Fin N, boolToZ2 (G0.right.mask i) * boolToZ2 (x i)
      set M0 := ∑ i : Fin N, M' r₀ i.castSucc * boolToZ2 (x i)
      calc M0 + (cL + U) * (cR + V) + U * V
          = M0 + cL * cR + cL * V + cR * U + (U * V + U * V) := by ring
        _ = M0 + cL * cR + cL * V + cR * U := by rw [z2_add_self, add_zero]
    rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (evalLin_mem_polyLe _) (const_mem_polyLe _)) (Submodule.smul_mem _ _ (evalLin_mem_polyLe _)))
      (Submodule.smul_mem _ _ (evalLin_mem_polyLe _))
  have hdiff : ((fun x => linProdOn M' s (Fin.snoc (α := fun _ => Bool) x (q x))) +
      linProdOn L (insert (Fin.last (g + 1)) (s.image Fin.castSucc))) = D_fac * P_rest := by
    funext x; simp only [Pi.add_apply, Pi.mul_apply, h1 x, h2 x, D_fac]; ring
  rw [hdiff]
  have hpos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨r₀, hr0⟩
  have hm := polyLe_mul hD_fac hPrest
  have heq : s.card + 1 = (1 + (s.card - 1)) + 1 := by omega
  rw [heq, mem_polyLt_succ_iff]
  exact hm

/-- Helper: `boolDiff (lastDir N)` on `linProdOn M' s` when `M' r (last) = [r = r₀]`. -/
private lemma boolDiff_lastDir_linProdOn_with_r0 {N g : ℕ}
    (M' : Fin (g + 1) → Fin (N + 1) → ZMod 2) (r₀ : Fin (g + 1))
    (hM'_last : ∀ r : Fin (g + 1), M' r (Fin.last N) = if r = r₀ then 1 else 0)
    (G0 : MCGate N)
    (L : Fin (g + 2) → Fin N → ZMod 2)
    (hL : L = Fin.lastCases (fun i => boolToZ2 (G0.right.mask i))
      (fun r i => if r = r₀ then boolToZ2 (G0.left.mask i) else M' r i.castSucc))
    (s : Finset (Fin (g + 1))) (x : Fin N → Bool) (b : Bool) :
    boolDiff (lastDir N) (linProdOn M' s) (Fin.snoc (α := fun _ => Bool) x b) =
      if r₀ ∈ s then linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1)) ∩ s.image Fin.castSucc) x
      else 0 := by
  rw [boolDiff_lastDir_indep_last]
  simp only [boolDiff, linProdOn]
  have hx1 : (fun i => xor (Fin.snoc (α := fun _ => Bool) x false i) (lastDir N i)) =
      Fin.snoc (α := fun _ => Bool) x true := by
    funext i; refine Fin.lastCases (by simp [lastDir, Fin.snoc_last]) (fun j => by simp [lastDir, Fin.snoc_castSucc]) i
  rw [hx1]
  have hrow_ne : ∀ r : Fin (g + 1), r ≠ r₀ → ∀ c : Bool,
      evalLin (M' r) (Fin.snoc (α := fun _ => Bool) x c) = evalLin (L r.castSucc) x := fun r hne c => by
    simp only [evalLin, Fin.sum_univ_castSucc, hM'_last r, hne, ↓reduceIte, zero_mul, add_zero, hL,
      Fin.lastCases_castSucc]
    exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
  by_cases hr0s : r₀ ∈ s
  · simp only [hr0s, ↓reduceIte]
    rw [← Finset.mul_prod_erase s _ hr0s, ← Finset.mul_prod_erase s _ hr0s]
    have hr0_1 : evalLin (M' r₀) (Fin.snoc (α := fun _ => Bool) x true) =
        evalLin (fun i => M' r₀ i.castSucc) x + 1 := by
      simp only [evalLin, Fin.sum_univ_castSucc, hM'_last r₀, ↓reduceIte, one_mul, Fin.snoc_last, boolToZ2_true]
      congr 1; exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
    have hr0_0 : evalLin (M' r₀) (Fin.snoc (α := fun _ => Bool) x false) =
        evalLin (fun i => M' r₀ i.castSucc) x := by
      simp only [evalLin, Fin.sum_univ_castSucc, hM'_last r₀, ↓reduceIte, one_mul, Fin.snoc_last, boolToZ2_false, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
    have hp1 : ∏ r ∈ s.erase r₀, evalLin (M' r) (Fin.snoc (α := fun _ => Bool) x true) =
        ∏ r ∈ s.erase r₀, evalLin (L r.castSucc) x :=
      Finset.prod_congr rfl fun r hr => hrow_ne r (Finset.mem_erase.mp hr).1 true
    have hp0 : ∏ r ∈ s.erase r₀, evalLin (M' r) (Fin.snoc (α := fun _ => Bool) x false) =
        ∏ r ∈ s.erase r₀, evalLin (L r.castSucc) x :=
      Finset.prod_congr rfl fun r hr => hrow_ne r (Finset.mem_erase.mp hr).1 false
    rw [hr0_1, hr0_0, hp1, hp0]
    set A := evalLin (fun i => M' r₀ i.castSucc) x
    set B := ∏ r ∈ s.erase r₀, evalLin (L r.castSucc) x
    have hAB : (A + 1) * B + A * B = B := by
      calc (A + 1) * B + A * B = (A * B + A * B) + B := by ring
        _ = B := by rw [z2_add_self, zero_add]
    rw [hAB]
    have hset : ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) ∩ s.image Fin.castSucc =
        (s.erase r₀).image Fin.castSucc := by
      ext j; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hne_r0⟩, r, hr, rfl⟩
        exact ⟨r, ⟨fun h => hne_r0 (h ▸ rfl), hr⟩, rfl⟩
      · rintro ⟨r, ⟨hne_r0, hr⟩, rfl⟩
        exact ⟨⟨Fin.castSucc_ne_last r, fun h => hne_r0 (Fin.castSucc_injective _ h)⟩, r, hr, rfl⟩
    rw [hset, Finset.prod_image (fun a _ b _ hab => Fin.castSucc_injective _ hab)]
  · simp only [hr0s, ↓reduceIte]
    have hp1 : ∏ r ∈ s, evalLin (M' r) (Fin.snoc (α := fun _ => Bool) x true) =
        ∏ r ∈ s, evalLin (L r.castSucc) x :=
      Finset.prod_congr rfl fun r hr => hrow_ne r (fun h => hr0s (h ▸ hr)) true
    have hp0 : ∏ r ∈ s, evalLin (M' r) (Fin.snoc (α := fun _ => Bool) x false) =
        ∏ r ∈ s, evalLin (L r.castSucc) x :=
      Finset.prod_congr rfl fun r hr => hrow_ne r (fun h => hr0s (h ▸ hr)) false
    rw [hp1, hp0, z2_add_self]

/-- Helper: substituting `z = q(x)` into `contractBiv2 M' γ + δ • E(linProd M')` matches `contractBiv2 L (liftBiv r₀ γ δ)` mod `PolyLt N g`. -/
private lemma contractBiv2_lift_subst_mem {N g : ℕ}
    (M' : Fin (g + 1) → Fin (N + 1) → ZMod 2) (r₀ : Fin (g + 1))
    (hM'_last : ∀ r : Fin (g + 1), M' r (Fin.last N) = if r = r₀ then 1 else 0)
    (G0 : MCGate N)
    (L : Fin (g + 2) → Fin N → ZMod 2)
    (hL : L = Fin.lastCases (fun i => boolToZ2 (G0.right.mask i))
      (fun r i => if r = r₀ then boolToZ2 (G0.left.mask i) else M' r i.castSucc))
    (γ : Biv (g + 1)) (δ : ZMod 2) :
    let q : (Fin N → Bool) → Bool := fun x => G0.left.eval x && G0.right.eval x
    ((fun x => contractBiv2 M' γ (Fin.snoc (α := fun _ => Bool) x (q x))) +
      δ • linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) +
      contractBiv2 L (liftBiv r₀ γ δ)) ∈ PolyLt N g := by
  intro q
  have hl_split : contractBiv2 L (liftBiv r₀ γ δ) =
      δ • linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) +
      ∑ p ∈ (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀),
        γ p.1 p.2 • linProdOn L (insert (Fin.last (g + 1)) (((Finset.univ.erase p.1).erase p.2).image Fin.castSucc)) := by
    unfold contractBiv2
    let p0 : Fin (g + 2) × Fin (g + 2) := (r₀.castSucc, Fin.last (g + 1))
    have hp0_mem : p0 ∈ upperPairs (g + 2) := by
      simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and, p0]
      exact Fin.castSucc_lt_last r₀
    rw [← Finset.add_sum_erase _ _ hp0_mem]
    have hterm0 : liftBiv r₀ γ δ p0.1 p0.2 • linProdOn L ((Finset.univ.erase p0.1).erase p0.2) =
        δ • linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) := by
      simp [liftBiv, p0, Fin.castSucc_lt_last r₀]
    rw [hterm0]; congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((upperPairs (g + 2)).erase p0)
      (fun p => ∃ a' b' : Fin (g + 1), p = (a'.castSucc, b'.castSucc) ∧ a' ≠ r₀ ∧ b' ≠ r₀)]
    have hrest0 : ∑ p ∈ ((upperPairs (g + 2)).erase p0).filter
        (fun p => ¬ ∃ a' b' : Fin (g + 1), p = (a'.castSucc, b'.castSucc) ∧ a' ≠ r₀ ∧ b' ≠ r₀),
        liftBiv r₀ γ δ p.1 p.2 • linProdOn L ((Finset.univ.erase p.1).erase p.2) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot := (Finset.mem_filter.mp hp).2
      have hne_p0 : p ≠ p0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2
      have hzero : liftBiv r₀ γ δ p.1 p.2 = 0 := by
        simp only [liftBiv, hlt, ↓reduceIte]
        rcases p with ⟨pa, pb⟩
        revert hne_p0 hnot hlt
        refine Fin.lastCases (fun _ _ _ => by simp) (fun a' => ?_) pa
        refine Fin.lastCases ?_ ?_ pb
        · intro _ hne_p0 _
          have ha' : a' ≠ r₀ := fun h => hne_p0 (by simp [p0, h])
          simp [ha']
        · intro b' hnot _ _
          simp only [Fin.lastCases_castSucc]
          by_cases h : a' ≠ r₀ ∧ b' ≠ r₀
          · exfalso; exact hnot ⟨a', b', rfl, h.1, h.2⟩
          · simp [h]
      rw [hzero, zero_smul]
    rw [hrest0, add_zero]
    symm
    refine Finset.sum_bij (fun p _ => (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      simp only [Finset.mem_filter, Finset.mem_erase, upperPairs, Finset.mem_univ, true_and]
      refine ⟨⟨fun he => Fin.castSucc_ne_last p.2 (congrArg Prod.snd he),
        Fin.castSucc_lt_castSucc_iff.mpr hlt⟩, p.1, p.2, rfl, h1, h2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst heq))
        (Fin.castSucc_injective _ (congrArg Prod.snd heq))
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨a', b', rfl, h1, h2⟩
      have hlt : a' < b' := Fin.castSucc_lt_castSucc_iff.mp
        (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2
      exact ⟨(a', b'), by simp [upperPairs, hlt, h1, h2], rfl⟩
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      have hval : liftBiv r₀ γ δ p.1.castSucc p.2.castSucc = γ p.1 p.2 := by
        simp [liftBiv, Fin.castSucc_lt_castSucc_iff.mpr hlt, h1, h2]
      have hset : insert (Fin.last (g + 1)) (((Finset.univ.erase p.1).erase p.2).image Fin.castSucc) =
          (Finset.univ.erase p.1.castSucc).erase p.2.castSucc := by
        ext j; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        refine Fin.lastCases (by simp [Ne.symm (Fin.castSucc_ne_last _)]) (fun r => ?_) j
        simp only [Fin.castSucc_ne_last, false_or, ne_eq, Fin.castSucc_inj]
        constructor
        · rintro ⟨r', ⟨h2', h1'⟩, rfl⟩; exact ⟨h2', h1'⟩
        · rintro ⟨h2', h1'⟩; exact ⟨r, ⟨h2', h1'⟩, rfl⟩
      rw [hval, hset]
  rw [hl_split]
  have hcancel : (fun x => contractBiv2 M' γ (Fin.snoc (α := fun _ => Bool) x (q x))) +
      δ • linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) +
      (δ • linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) +
        ∑ p ∈ (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀),
          γ p.1 p.2 • linProdOn L (insert (Fin.last (g + 1)) (((Finset.univ.erase p.1).erase p.2).image Fin.castSucc))) =
      (∑ p ∈ (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀),
        γ p.1 p.2 • ((fun x => linProdOn M' ((Finset.univ.erase p.1).erase p.2) (Fin.snoc (α := fun _ => Bool) x (q x))) +
          linProdOn L (insert (Fin.last (g + 1)) (((Finset.univ.erase p.1).erase p.2).image Fin.castSucc)))) +
      (∑ p ∈ (upperPairs (g + 1)).filter (fun p => ¬ (p.1 ≠ r₀ ∧ p.2 ≠ r₀)),
        γ p.1 p.2 • (fun x => linProdOn M' ((Finset.univ.erase p.1).erase p.2) (Fin.snoc (α := fun _ => Bool) x (q x)))) := by
    funext x
    simp only [contractBiv2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [← Finset.sum_filter_add_sum_filter_not (upperPairs (g + 1)) (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀)]
    have hsum_add : ∑ p ∈ (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀),
        γ p.1 p.2 * (linProdOn M' ((Finset.univ.erase p.1).erase p.2) (Fin.snoc (α := fun _ => Bool) x (q x)) +
          linProdOn L (insert (Fin.last (g + 1)) (((Finset.univ.erase p.1).erase p.2).image Fin.castSucc)) x) =
      (∑ p ∈ (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀),
        γ p.1 p.2 * linProdOn M' ((Finset.univ.erase p.1).erase p.2) (Fin.snoc (α := fun _ => Bool) x (q x))) +
      (∑ p ∈ (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀),
        γ p.1 p.2 * linProdOn L (insert (Fin.last (g + 1)) (((Finset.univ.erase p.1).erase p.2).image Fin.castSucc)) x) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => mul_add _ _ _
    rw [hsum_add]
    set D1 := δ * linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) x
    set A1 := ∑ p ∈ (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀),
        γ p.1 p.2 * linProdOn M' ((Finset.univ.erase p.1).erase p.2) (Fin.snoc (α := fun _ => Bool) x (q x))
    set A2 := ∑ p ∈ (upperPairs (g + 1)).filter (fun p => ¬ (p.1 ≠ r₀ ∧ p.2 ≠ r₀)),
        γ p.1 p.2 * linProdOn M' ((Finset.univ.erase p.1).erase p.2) (Fin.snoc (α := fun _ => Bool) x (q x))
    set B1 := ∑ p ∈ (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀),
        γ p.1 p.2 * linProdOn L (insert (Fin.last (g + 1)) (((Finset.univ.erase p.1).erase p.2).image Fin.castSucc)) x
    calc A1 + A2 + D1 + (D1 + B1) = (A1 + B1) + A2 + (D1 + D1) := by ring
      _ = (A1 + B1) + A2 := by rw [z2_add_self, add_zero]
  rw [hcancel]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun p hp => ?_) (Submodule.sum_mem _ fun p hp => ?_)
  · have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
    have hr0_in : r₀ ∈ (Finset.univ.erase p.1).erase p.2 := by simp [h1.symm, h2.symm]
    have hsub := subst_linProdOn_with_r0 M' r₀ hM'_last G0 L hL _ hr0_in
    have hcard := card_erase2 (ne_of_lt hlt)
    have hge1 : 1 ≤ g := by have := p.2.isLt; omega
    rw [hcard, show (g + 1 - 2) + 1 = g by omega] at hsub
    exact Submodule.smul_mem _ _ hsub
  · have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hnot := (Finset.mem_filter.mp hp).2
    have hr0_not : r₀ ∉ (Finset.univ.erase p.1).erase p.2 := by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hge1 : 1 ≤ g := by have := p.2.isLt; omega
    have hindep : (fun x => linProdOn M' ((Finset.univ.erase p.1).erase p.2) (Fin.snoc (α := fun _ => Bool) x (q x))) =
        linProdOn (fun r i => M' r i.castSucc) ((Finset.univ.erase p.1).erase p.2) := by
      funext x; simp only [linProdOn]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ r₀ := fun h => hr0_not (h ▸ hr)
      simp only [evalLin, Fin.sum_univ_castSucc, hM'_last r, hne, ↓reduceIte, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
    rw [hindep]
    have hmem := linProdOn_mem_polyLe (fun r i => M' r i.castSucc) ((Finset.univ.erase p.1).erase p.2)
    rw [card_erase2 (ne_of_lt hlt)] at hmem
    have hsub : PolyLe N (g + 1 - 2) ≤ PolyLt N g := by
      rw [show g = (g + 1 - 2) + 1 by omega]; exact le_refl _
    exact hsub (Submodule.smul_mem _ _ hmem)

/-- Helper: decompose `contractBiv4 L (liftBiv r₀ γ₁ δ₁) (liftBiv r₀ γ₂ δ₂)` into `p0`-terms and `r₀`-free pairs. -/
private lemma contractBiv4_liftBiv_eq {N g : ℕ} (r₀ : Fin (g + 1))
    (L : Fin (g + 2) → Fin N → ZMod 2) (γ₁ γ₂ : Biv (g + 1)) (δ₁ δ₂ : ZMod 2) :
    let U_free := (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀)
    contractBiv4 L (liftBiv r₀ γ₁ δ₁) (liftBiv r₀ γ₂ δ₂) =
      δ₁ • (∑ q ∈ U_free, γ₂ q.1 q.2 •
        linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase q.1.castSucc).erase q.2.castSucc)) +
      δ₂ • (∑ p ∈ U_free, γ₁ p.1 p.2 •
        linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase p.1.castSucc).erase p.2.castSucc)) +
      ∑ p ∈ U_free, ∑ q ∈ U_free,
        if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
          (γ₁ p.1 p.2 * γ₂ q.1 q.2) •
            linProdOn L (insert (Fin.last (g + 1)) (((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2).image Fin.castSucc))
        else 0 := by
  intro U_free
  let p0 : Fin (g + 2) × Fin (g + 2) := (r₀.castSucc, Fin.last (g + 1))
  have hp0_mem : p0 ∈ upperPairs (g + 2) := by
    simp [upperPairs, p0, Fin.castSucc_lt_last r₀]
  have hlift_nz : ∀ (γ : Biv (g + 1)) (δ : ZMod 2) (p : Fin (g + 2) × Fin (g + 2)),
      p ∈ upperPairs (g + 2) → liftBiv r₀ γ δ p.1 p.2 ≠ 0 →
      p = p0 ∨ ∃ p' ∈ U_free, p = (p'.1.castSucc, p'.2.castSucc) := by
    intro γ δ ⟨pa, pb⟩ hp hnz
    have hlt : pa < pb := (Finset.mem_filter.mp hp).2
    simp only [liftBiv, hlt, ↓reduceIte] at hnz
    revert hlt hnz
    refine Fin.lastCases (fun _ h => by simp at h) (fun a' => ?_) pa
    refine Fin.lastCases ?_ ?_ pb
    · intro _ hnz
      by_cases ha : a' = r₀
      · exact Or.inl (by simp [p0, ha])
      · simp [ha] at hnz
    · intro b' hlt hnz
      simp only [Fin.lastCases_castSucc] at hnz
      by_cases h : a' ≠ r₀ ∧ b' ≠ r₀
      · exact Or.inr ⟨(a', b'), by simp [U_free, upperPairs, Fin.castSucc_lt_castSucc_iff.mp hlt, h.1, h.2], rfl⟩
      · simp [h] at hnz
  let S_act : Finset (Fin (g + 2) × Fin (g + 2)) :=
    insert p0 (U_free.image fun p => (p.1.castSucc, p.2.castSucc))
  have hS_act_sub : S_act ⊆ upperPairs (g + 2) := by
    intro p hp
    simp only [S_act, Finset.mem_insert, Finset.mem_image] at hp
    rcases hp with rfl | ⟨p', hp', rfl⟩
    · exact hp0_mem
    · have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2
      simp [upperPairs, Fin.castSucc_lt_castSucc_iff.mpr hlt]
  have hp0_not_img : p0 ∉ U_free.image (fun p => (p.1.castSucc, p.2.castSucc)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro p' _ he; exact Fin.castSucc_ne_last p'.2 (congrArg Prod.snd he)
  unfold contractBiv4
  have hrestrict : ∀ (F : (Fin (g + 2) × Fin (g + 2)) → (Fin (g + 2) × Fin (g + 2)) → F2Fun N),
      (∀ p ∈ upperPairs (g + 2), ∀ q ∈ upperPairs (g + 2), p ∉ S_act ∨ q ∉ S_act → F p q = 0) →
      ∑ p ∈ upperPairs (g + 2), ∑ q ∈ upperPairs (g + 2), F p q =
        ∑ p ∈ S_act, ∑ q ∈ S_act, F p q := by
    intro F hF
    rw [← Finset.sum_subset hS_act_sub (fun p hp hpnot =>
      Finset.sum_eq_zero fun q hq => hF p hp q hq (Or.inl hpnot))]
    exact Finset.sum_congr rfl fun p hp =>
      (Finset.sum_subset hS_act_sub (fun q hq hqnot => hF p (hS_act_sub hp) q hq (Or.inr hqnot))).symm
  rw [hrestrict]
  · simp only [S_act, Finset.sum_insert hp0_not_img]
    have hdisj_self : ¬ Disjoint ({p0.1, p0.2} : Finset (Fin (g + 2))) {p0.1, p0.2} := by
      rw [Finset.not_disjoint_iff]; exact ⟨p0.1, by simp, by simp⟩
    simp only [hdisj_self, ↓reduceIte, zero_add]
    rw [Finset.sum_add_distrib, ← add_assoc]
    have hinj : Function.Injective (fun p : Fin (g + 1) × Fin (g + 1) => (p.1.castSucc, p.2.castSucc)) :=
      fun a b h => Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h))
        (Fin.castSucc_injective _ (congrArg Prod.snd h))
    rw [Finset.sum_image (fun a _ b _ h => hinj h),
        Finset.sum_image (fun a _ b _ h => hinj h),
        Finset.sum_image (fun a _ b _ h => hinj h)]
    have hdisj_p0 : ∀ p ∈ U_free, Disjoint ({p0.1, p0.2} : Finset (Fin (g + 2))) {p.1.castSucc, p.2.castSucc} := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [p0, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · exact h1 (Fin.castSucc_injective _ h).symm
      · exact h2 (Fin.castSucc_injective _ h).symm
      · exact Fin.castSucc_ne_last p.1 h.symm
      · exact Fin.castSucc_ne_last p.2 h.symm
    have hterm1 : ∑ q ∈ U_free,
        (if Disjoint ({p0.1, p0.2} : Finset (Fin (g + 2))) {q.1.castSucc, q.2.castSucc} then
          (liftBiv r₀ γ₁ δ₁ p0.1 p0.2 * liftBiv r₀ γ₂ δ₂ q.1.castSucc q.2.castSucc) •
            linProdOn L ((((Finset.univ.erase p0.1).erase p0.2).erase q.1.castSucc).erase q.2.castSucc)
         else 0) =
        δ₁ • ∑ q ∈ U_free, γ₂ q.1 q.2 •
          linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase q.1.castSucc).erase q.2.castSucc) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2⟩
      simp only [hdisj_p0 q hq, ↓reduceIte]
      simp [liftBiv, p0, Fin.castSucc_lt_last r₀, Fin.castSucc_lt_castSucc_iff.mpr hlt, h1, h2, mul_smul]
    have hterm2 : ∑ p ∈ U_free,
        (if Disjoint ({p.1.castSucc, p.2.castSucc} : Finset (Fin (g + 2))) {p0.1, p0.2} then
          (liftBiv r₀ γ₁ δ₁ p.1.castSucc p.2.castSucc * liftBiv r₀ γ₂ δ₂ p0.1 p0.2) •
            linProdOn L ((((Finset.univ.erase p.1.castSucc).erase p.2.castSucc).erase p0.1).erase p0.2)
         else 0) =
        δ₂ • ∑ p ∈ U_free, γ₁ p.1 p.2 •
          linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase p.1.castSucc).erase p.2.castSucc) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
      simp only [(hdisj_p0 p hp).symm, ↓reduceIte]
      have hset : ((((Finset.univ.erase p.1.castSucc).erase p.2.castSucc).erase p0.1).erase p0.2) =
          ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase p.1.castSucc).erase p.2.castSucc) := by
        ext z; simp only [p0, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [hset]
      simp [liftBiv, p0, Fin.castSucc_lt_last r₀, Fin.castSucc_lt_castSucc_iff.mpr hlt, h1, h2, mul_comm, mul_smul]
    have hterm3 : ∑ p ∈ U_free, ∑ q ∈ U_free.image (fun p => (p.1.castSucc, p.2.castSucc)),
        (if Disjoint ({p.1.castSucc, p.2.castSucc} : Finset (Fin (g + 2))) {q.1, q.2} then
          (liftBiv r₀ γ₁ δ₁ p.1.castSucc p.2.castSucc * liftBiv r₀ γ₂ δ₂ q.1 q.2) •
            linProdOn L ((((Finset.univ.erase p.1.castSucc).erase p.2.castSucc).erase q.1).erase q.2)
         else 0) =
        ∑ p ∈ U_free, ∑ q ∈ U_free,
          if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
            (γ₁ p.1 p.2 * γ₂ q.1 q.2) •
              linProdOn L (insert (Fin.last (g + 1)) (((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2).image Fin.castSucc))
          else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hp_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hq_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      rcases (Finset.mem_filter.mp hq).2 with ⟨hq1, hq2⟩
      have hdj_iff : Disjoint ({p.1.castSucc, p.2.castSucc} : Finset (Fin (g + 2))) {q.1.castSucc, q.2.castSucc} ↔
          Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} := by
        simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h z hz1 hz2
          have hz1' : z.castSucc = p.1.castSucc ∨ z.castSucc = p.2.castSucc :=
            hz1.imp (congrArg Fin.castSucc) (congrArg Fin.castSucc)
          have hz2' : z.castSucc = q.1.castSucc ∨ z.castSucc = q.2.castSucc :=
            hz2.imp (congrArg Fin.castSucc) (congrArg Fin.castSucc)
          exact h hz1' hz2'
        · intro h z hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h' | h'
          · exact h (Or.inl rfl) (Or.inl (Fin.castSucc_injective _ h'))
          · exact h (Or.inl rfl) (Or.inr (Fin.castSucc_injective _ h'))
          · exact h (Or.inr rfl) (Or.inl (Fin.castSucc_injective _ h'))
          · exact h (Or.inr rfl) (Or.inr (Fin.castSucc_injective _ h'))
      by_cases hdj : Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2}
      · simp only [hdj_iff.mpr hdj, hdj, ↓reduceIte]
        have hset : ((((Finset.univ.erase p.1.castSucc).erase p.2.castSucc).erase q.1.castSucc).erase q.2.castSucc) =
            insert (Fin.last (g + 1)) (((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2).image Fin.castSucc) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          refine Fin.lastCases (by simp [Ne.symm (Fin.castSucc_ne_last _)]) (fun r => ?_) j
          simp only [Fin.castSucc_ne_last, false_or, ne_eq, Fin.castSucc_inj]
          constructor
          · intro ⟨h1, h2, h3, h4⟩; exact ⟨r, ⟨h1, h2, h3, h4⟩, rfl⟩
          · rintro ⟨r', ⟨h1, h2, h3, h4⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
        rw [hset]
        simp [liftBiv, Fin.castSucc_lt_castSucc_iff.mpr hp_lt, Fin.castSucc_lt_castSucc_iff.mpr hq_lt,
          hp1, hp2, hq1, hq2]
      · simp only [mt hdj_iff.mp hdj, hdj, ↓reduceIte]
    rw [hterm1, hterm2, hterm3]
  · intro p hp q hq hnot
    split_ifs
    · rcases hnot with hpnot | hqnot
      · have hz : liftBiv r₀ γ₁ δ₁ p.1 p.2 = 0 := by
          by_contra hnz
          rcases hlift_nz γ₁ δ₁ p hp hnz with rfl | ⟨p', hp', rfl⟩
          · exact hpnot (Finset.mem_insert_self _ _)
          · exact hpnot (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp'))
        simp [hz]
      · have hz : liftBiv r₀ γ₂ δ₂ q.1 q.2 = 0 := by
          by_contra hnz
          rcases hlift_nz γ₂ δ₂ q hq hnz with rfl | ⟨q', hq', rfl⟩
          · exact hqnot (Finset.mem_insert_self _ _)
          · exact hqnot (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq'))
        simp [hz]
    · rfl

/-- Helper: double-contraction lift under substituting `z = q(x)`. -/
private lemma contractBiv4_lift_subst_mem {N g : ℕ}
    (M' : Fin (g + 1) → Fin (N + 1) → ZMod 2) (r₀ : Fin (g + 1))
    (hM'_last : ∀ r : Fin (g + 1), M' r (Fin.last N) = if r = r₀ then 1 else 0)
    (G0 : MCGate N)
    (L : Fin (g + 2) → Fin N → ZMod 2)
    (hL : L = Fin.lastCases (fun i => boolToZ2 (G0.right.mask i))
      (fun r i => if r = r₀ then boolToZ2 (G0.left.mask i) else M' r i.castSucc))
    (γ₁ γ₂ : Biv (g + 1)) (δ₁ δ₂ : ZMod 2) :
    let qf : (Fin N → Bool) → Bool := fun x => G0.left.eval x && G0.right.eval x
    ((fun x => contractBiv4 M' γ₁ γ₂ (Fin.snoc (α := fun _ => Bool) x (qf x))) +
      δ₁ • (fun x => boolDiff (lastDir N) (contractBiv2 M' γ₂) (Fin.snoc (α := fun _ => Bool) x (qf x))) +
      δ₂ • (fun x => boolDiff (lastDir N) (contractBiv2 M' γ₁) (Fin.snoc (α := fun _ => Bool) x (qf x))) +
      contractBiv4 L (liftBiv r₀ γ₁ δ₁) (liftBiv r₀ γ₂ δ₂)) ∈ PolyLt N (g - 2) := by
  intro qf
  have hE_cb2 : ∀ (γ : Biv (g + 1)),
      (fun x => boolDiff (lastDir N) (contractBiv2 M' γ) (Fin.snoc (α := fun _ => Bool) x (qf x))) =
      ∑ p ∈ (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀),
        γ p.1 p.2 • linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase p.1.castSucc).erase p.2.castSucc) := by
    intro γ
    funext x
    simp only [contractBiv2, boolDiff_sum, boolDiff_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_filter_add_sum_filter_not (upperPairs (g + 1)) (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀)]
    have h0 : ∑ p ∈ (upperPairs (g + 1)).filter (fun p => ¬ (p.1 ≠ r₀ ∧ p.2 ≠ r₀)),
        γ p.1 p.2 * boolDiff (lastDir N) (linProdOn M' ((Finset.univ.erase p.1).erase p.2))
          (Fin.snoc (α := fun _ => Bool) x (qf x)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot := (Finset.mem_filter.mp hp).2
      have hr0_not : r₀ ∉ (Finset.univ.erase p.1).erase p.2 := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      rw [boolDiff_lastDir_linProdOn_with_r0 M' r₀ hM'_last G0 L hL]
      simp only [hr0_not, ↓reduceIte, mul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
    have hr0_in : r₀ ∈ (Finset.univ.erase p.1).erase p.2 := by simp [h1.symm, h2.symm]
    rw [boolDiff_lastDir_linProdOn_with_r0 M' r₀ hM'_last G0 L hL]
    simp only [hr0_in, ↓reduceIte]
    congr 2; ext j
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun r => ?_) j
    simp only [ne_eq, Fin.castSucc_ne_last, not_false_eq_true, true_and, Fin.castSucc_inj]
    constructor
    · rintro ⟨hr0, r', ⟨hp2, hp1⟩, rfl⟩; exact ⟨hp2, hp1, hr0⟩
    · rintro ⟨hp2, hp1, hr0⟩; exact ⟨hr0, r, ⟨hp2, hp1⟩, rfl⟩
  let U_free := (upperPairs (g + 1)).filter (fun p => p.1 ≠ r₀ ∧ p.2 ≠ r₀)
  have hcb4_L_eq := contractBiv4_liftBiv_eq r₀ L γ₁ γ₂ δ₁ δ₂
  rw [hE_cb2 γ₂, hE_cb2 γ₁, hcb4_L_eq]
  have hcancel : (fun x => contractBiv4 M' γ₁ γ₂ (Fin.snoc (α := fun _ => Bool) x (qf x))) +
      δ₁ • (∑ q ∈ U_free, γ₂ q.1 q.2 • linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase q.1.castSucc).erase q.2.castSucc)) +
      δ₂ • (∑ p ∈ U_free, γ₁ p.1 p.2 • linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase p.1.castSucc).erase p.2.castSucc)) +
      (δ₁ • (∑ q ∈ U_free, γ₂ q.1 q.2 • linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase q.1.castSucc).erase q.2.castSucc)) +
       δ₂ • (∑ p ∈ U_free, γ₁ p.1 p.2 • linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase p.1.castSucc).erase p.2.castSucc)) +
       ∑ p ∈ U_free, ∑ q ∈ U_free,
         if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
           (γ₁ p.1 p.2 * γ₂ q.1 q.2) •
             linProdOn L (insert (Fin.last (g + 1)) (((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2).image Fin.castSucc))
         else 0) =
      (∑ p ∈ U_free, ∑ q ∈ U_free,
        if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
          (γ₁ p.1 p.2 * γ₂ q.1 q.2) •
            ((fun x => linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
                (Fin.snoc (α := fun _ => Bool) x (qf x))) +
             linProdOn L (insert (Fin.last (g + 1)) (((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2).image Fin.castSucc)))
        else 0) +
      (∑ p ∈ upperPairs (g + 1), ∑ q ∈ upperPairs (g + 1),
        if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} ∧ ¬ ((p.1 ≠ r₀ ∧ p.2 ≠ r₀) ∧ (q.1 ≠ r₀ ∧ q.2 ≠ r₀)) then
          (γ₁ p.1 p.2 * γ₂ q.1 q.2) •
            (fun x => linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
                (Fin.snoc (α := fun _ => Bool) x (qf x)))
        else 0) := by
    funext x
    simp only [contractBiv4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    set D1 := δ₁ * ∑ q ∈ U_free, γ₂ q.1 q.2 * linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase q.1.castSucc).erase q.2.castSucc) x
    set D2 := δ₂ * ∑ p ∈ U_free, γ₁ p.1 p.2 * linProdOn L ((((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))).erase p.1.castSucc).erase p.2.castSucc) x
    set Msum := ∑ p ∈ upperPairs (g + 1), ∑ q ∈ upperPairs (g + 1),
        (if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
          (γ₁ p.1 p.2 * γ₂ q.1 q.2) • linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
        else 0) (Fin.snoc (α := fun _ => Bool) x (qf x))
    set Lsum := ∑ p ∈ U_free, ∑ q ∈ U_free,
        (if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
          (γ₁ p.1 p.2 * γ₂ q.1 q.2) •
            linProdOn L (insert (Fin.last (g + 1)) (((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2).image Fin.castSucc))
        else 0) x
    have hstep1 : Msum + D1 + D2 + (D1 + D2 + Lsum) = Msum + Lsum := by
      calc Msum + D1 + D2 + (D1 + D2 + Lsum) = Msum + Lsum + (D1 + D1) + (D2 + D2) := by ring
        _ = Msum + Lsum := by rw [z2_add_self, z2_add_self, add_zero, add_zero]
    change Msum + D1 + D2 + (D1 + D2 + Lsum) = _
    rw [hstep1]
    have hMsplit : Msum =
        (∑ p ∈ U_free, ∑ q ∈ U_free,
          (if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
            (γ₁ p.1 p.2 * γ₂ q.1 q.2) *
              linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
                (Fin.snoc (α := fun _ => Bool) x (qf x))
           else 0)) +
        (∑ p ∈ upperPairs (g + 1), ∑ q ∈ upperPairs (g + 1),
          (if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} ∧ ¬ ((p.1 ≠ r₀ ∧ p.2 ≠ r₀) ∧ (q.1 ≠ r₀ ∧ q.2 ≠ r₀)) then
            (γ₁ p.1 p.2 * γ₂ q.1 q.2) *
              linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
                (Fin.snoc (α := fun _ => Bool) x (qf x))
           else 0)) := by
      simp only [Msum]
      have h1 : ∀ p ∈ upperPairs (g + 1),
          (∑ q ∈ upperPairs (g + 1),
            (if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
              (γ₁ p.1 p.2 * γ₂ q.1 q.2) • linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
            else 0) (Fin.snoc (α := fun _ => Bool) x (qf x))) =
          (if p.1 ≠ r₀ ∧ p.2 ≠ r₀ then
            ∑ q ∈ U_free,
              (if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
                (γ₁ p.1 p.2 * γ₂ q.1 q.2) *
                  linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
                    (Fin.snoc (α := fun _ => Bool) x (qf x))
               else 0)
           else 0) +
          (∑ q ∈ upperPairs (g + 1),
            (if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} ∧ ¬ ((p.1 ≠ r₀ ∧ p.2 ≠ r₀) ∧ (q.1 ≠ r₀ ∧ q.2 ≠ r₀)) then
              (γ₁ p.1 p.2 * γ₂ q.1 q.2) *
                linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
                  (Fin.snoc (α := fun _ => Bool) x (qf x))
             else 0)) := by
        intro p _
        by_cases hp : p.1 ≠ r₀ ∧ p.2 ≠ r₀
        · have hp_t : (p.1 ≠ r₀ ∧ p.2 ≠ r₀) ↔ True := iff_true_intro hp
          simp only [hp_t, true_and, ↓reduceIte, U_free]
          rw [← Finset.sum_filter_add_sum_filter_not (upperPairs (g + 1)) (fun q => q.1 ≠ r₀ ∧ q.2 ≠ r₀)]
          congr 1
          · refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp_all
        · have hp_f : (p.1 ≠ r₀ ∧ p.2 ≠ r₀) ↔ False := iff_false_intro hp
          simp only [hp_f, false_and, not_false_eq_true, and_true, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
    rw [hMsplit]
    have hcomb : (∑ p ∈ U_free, ∑ q ∈ U_free,
        (if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
          (γ₁ p.1 p.2 * γ₂ q.1 q.2) *
            linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
              (Fin.snoc (α := fun _ => Bool) x (qf x))
         else 0)) + Lsum =
      ∑ p ∈ U_free, ∑ q ∈ U_free,
        (if Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} then
          (γ₁ p.1 p.2 * γ₂ q.1 q.2) •
            ((fun x => linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
                (Fin.snoc (α := fun _ => Bool) x (qf x))) +
             linProdOn L (insert (Fin.last (g + 1)) (((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2).image Fin.castSucc)))
         else 0) x := by
      simp only [Lsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp [mul_add]
    rw [add_right_comm, hcomb]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [hcancel]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun q hq => ?_)
    (Submodule.sum_mem _ fun p hp => Submodule.sum_mem _ fun q hq => ?_)
  · by_cases hdj : Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2}
    · simp only [hdj, ↓reduceIte]
      have hp_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hq_lt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hp2⟩
      rcases (Finset.mem_filter.mp hq).2 with ⟨hq1, hq2⟩
      have hr0_in : r₀ ∈ ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2) := by
        simp [hp1.symm, hp2.symm, hq1.symm, hq2.symm]
      have hsub := subst_linProdOn_with_r0 M' r₀ hM'_last G0 L hL _ hr0_in
      have hcard := card_erase4 (ne_of_lt hp_lt) (ne_of_lt hq_lt) hdj
      have hge3 : 3 ≤ g := by
        have hcard4 : ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin (g + 1))).card = 4 := by
          rw [Finset.card_union_of_disjoint hdj, Finset.card_pair (ne_of_lt hp_lt), Finset.card_pair (ne_of_lt hq_lt)]
        have hle := Finset.card_le_univ ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin (g + 1)))
        simp only [Fintype.card_fin] at hle; omega
      rw [hcard, show (g + 1 - 4) + 1 = g - 2 by omega] at hsub
      exact Submodule.smul_mem _ _ hsub
    · simp only [hdj, ↓reduceIte]; exact Submodule.zero_mem _
  · by_cases hcond : Disjoint ({p.1, p.2} : Finset (Fin (g + 1))) {q.1, q.2} ∧
        ¬ ((p.1 ≠ r₀ ∧ p.2 ≠ r₀) ∧ (q.1 ≠ r₀ ∧ q.2 ≠ r₀))
    · simp only [hcond]
      have hp_lt := (Finset.mem_filter.mp hp).2
      have hq_lt := (Finset.mem_filter.mp hq).2
      have hr0_not : r₀ ∉ ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2) := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      have hge3 : 3 ≤ g := by
        have hcard4 : ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin (g + 1))).card = 4 := by
          rw [Finset.card_union_of_disjoint hcond.1, Finset.card_pair (ne_of_lt hp_lt), Finset.card_pair (ne_of_lt hq_lt)]
        have hle := Finset.card_le_univ ({p.1, p.2} ∪ {q.1, q.2} : Finset (Fin (g + 1)))
        simp only [Fintype.card_fin] at hle; omega
      have hindep : (fun x => linProdOn M' ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
          (Fin.snoc (α := fun _ => Bool) x (qf x))) =
          linProdOn (fun r i => M' r i.castSucc) ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2) := by
        funext x; simp only [linProdOn]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : r ≠ r₀ := fun h => hr0_not (h ▸ hr)
        simp only [evalLin, Fin.sum_univ_castSucc, hM'_last r, hne, ↓reduceIte, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
      rw [hindep]
      have hmem := linProdOn_mem_polyLe (fun r i => M' r i.castSucc)
        ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)
      rw [card_erase4 (ne_of_lt hp_lt) (ne_of_lt hq_lt) hcond.1] at hmem
      have hsub : PolyLe N (g + 1 - 4) ≤ PolyLt N (g - 2) := by
        rw [show g - 2 = (g + 1 - 4) + 1 by omega]; exact le_refl _
      exact hsub (Submodule.smul_mem _ _ hmem)
    · simp only [hcond, ↓reduceIte]; exact Submodule.zero_mem _

private lemma mcAffine_castLen_eval_local {k k' : ℕ} (h : k = k') (L : MCAffine k)
    (v : Fin k → Bool) (v' : Fin k' → Bool) (hv : ∀ i : Fin k, v i = v' (Fin.cast h i)) :
    (L.castLen h).eval v' = L.eval v := by
  subst h
  have hveq : v' = v := funext fun i => (hv i).symm
  subst hveq
  apply boolToZ2_injective
  rw [mcAffine_eval_z2, mcAffine_eval_z2]
  simp only [MCAffine.castLen, Fin.cast_refl, id_eq]

private lemma liftBivLin_eq_zero_of_one (r₀ : Fin 2) (γ : Biv 2) :
    liftBivLin r₀ γ = 0 := by
  funext a b
  simp only [liftBivLin, LinearMap.coe_mk, AddHom.coe_mk, liftBiv, Pi.zero_apply]
  split_ifs with hlt
  · revert hlt
    refine Fin.lastCases (fun _ => rfl) (fun a' => ?_) a
    refine Fin.lastCases (fun _ => by simp only [Fin.lastCases_castSucc, Fin.lastCases_last, ite_self]) (fun b' hlt => ?_) b
    simp only [Fin.lastCases_castSucc]
    have hab : a'.val < b'.val := Fin.castSucc_lt_castSucc_iff.mp hlt
    have hnot : ¬ (a' ≠ r₀ ∧ b' ≠ r₀) := by
      intro ⟨h1, h2⟩
      have h1' : a'.val ≠ r₀.val := fun h => h1 (Fin.ext h)
      have h2' : b'.val ≠ r₀.val := fun h => h2 (Fin.ext h)
      have ha := a'.isLt; have hb := b'.isLt; have hr := r₀.isLt
      omega
    simp [hnot]
  · rfl

/-- **UNIVERSAL MIXED-DIFFERENCE & BIVECTOR-CONTRACTION THEOREM AT THE DEGREE LIMIT (`g = D - 1`):**
For EVERY `g N : ℕ`, EVERY `g`-AND program `P : MCProgram N g`, and EVERY affine output `A : MCAffine (N + g)`
whose function `H(x) = A(P(x))` achieves full degree `g + 1` (`H ∉ PolyLe N g`), there exist a
top `(g + 1)`-blade `L : Fin (g + 1) → Fin N → ZMod 2` and a bivector family
`β : (Fin N → Bool) → Biv (g + 1)` such that:
1. `(H + linProd L) ∈ PolyLe N g` (top blade),
2. `∀ u, Annihilates L u → (boolDiff u H + contractBiv2 L (β u)) ∈ PolyLt N (g - 1)` (first difference),
3. `∀ u v, Annihilates L u → Annihilates L v → (boolDiff u (boolDiff v H) + contractBiv4 L (β u) (β v)) ∈ PolyLt N (g - 3)` (double difference),
4. `2 ≤ g → ∃ S : Finset (Biv (g + 1)), S.card ≤ g - 1 ∧ ∀ u, Annihilates L u → β u ∈ Submodule.span (ZMod 2) (S : Set _)` (`dim ℬ(H) ≤ D - 2`). -/
theorem mcProgram_mixed_diff_bivector :
    ∀ (g N : ℕ) (P : MCProgram N g) (A : MCAffine (N + g)),
      let H : F2Fun N := fun x => boolToZ2 (A.eval (P.evalWires x))
      H ∉ PolyLe N g →
      ∃ (L : Fin (g + 1) → Fin N → ZMod 2) (β : (Fin N → Bool) → Biv (g + 1)),
        (H + linProd L) ∈ PolyLe N g ∧
        (∀ u, Annihilates L u → (boolDiff u H + contractBiv2 L (β u)) ∈ PolyLt N (g - 1)) ∧
        (∀ u v, Annihilates L u → Annihilates L v →
          (boolDiff u (boolDiff v H) + contractBiv4 L (β u) (β v)) ∈ PolyLt N (g - 3)) ∧
        (2 ≤ g → ∃ S : Finset (Biv (g + 1)), S.card ≤ g - 1 ∧
          ∀ u, Annihilates L u → β u ∈ Submodule.span (ZMod 2) (S : Set _))
  | 0, N, .nil, A, _ => by
      let L : Fin 1 → Fin N → ZMod 2 := fun _ i => boolToZ2 (A.mask (Fin.cast (Nat.add_zero N).symm i))
      refine ⟨L, fun _ => 0, ?_, ?_, ?_, fun h => by omega⟩
      · have heq : (fun x : Fin N → Bool => boolToZ2 (A.eval (MCProgram.nil.evalWires x))) + linProd L =
            fun _ => boolToZ2 A.const := by
          funext x
          simp only [Pi.add_apply, mcAffine_eval_z2, linProd, Fin.prod_univ_one, L]
          have hsum : ∑ i : Fin (N + 0), boolToZ2 (A.mask i) * boolToZ2 (MCProgram.nil.evalWires x i) =
              ∑ i : Fin N, boolToZ2 (A.mask (Fin.cast (Nat.add_zero N).symm i)) * boolToZ2 (x i) :=
            Fintype.sum_equiv (finCongr (Nat.add_zero N)) _ _ fun i => by simp [MCProgram.evalWires]
          rw [hsum, add_assoc, z2_add_self, add_zero]
        rw [heq]; exact const_mem_polyLe _
      · intro u hu
        rw [Nat.zero_sub, mem_polyLt_zero_iff, contractBiv2_zero_of_lt_two (by omega : 0 + 1 < 2), add_zero]
        have hH : (fun x : Fin N → Bool => boolToZ2 (A.eval (MCProgram.nil.evalWires x))) =
            (fun _ => boolToZ2 A.const) + evalLin (L 0) := by
          funext x
          simp only [Pi.add_apply, mcAffine_eval_z2, evalLin, L, MCProgram.evalWires, Fin.cast_refl, id_eq]; rfl
        rw [hH, boolDiff_add, boolDiff_const, zero_add, boolDiff_evalLin, hu 0]; rfl
      · intro u v _ hv
        rw [Nat.zero_sub, mem_polyLt_zero_iff, contractBiv4_zero_of_lt_four (by omega : 0 + 1 < 4), add_zero]
        have hH : (fun x : Fin N → Bool => boolToZ2 (A.eval (MCProgram.nil.evalWires x))) =
            (fun _ => boolToZ2 A.const) + evalLin (L 0) := by
          funext x
          simp only [Pi.add_apply, mcAffine_eval_z2, evalLin, L, MCProgram.evalWires, Fin.cast_refl, id_eq]; rfl
        rw [hH, boolDiff_add, boolDiff_const, zero_add, boolDiff_evalLin, hv 0, boolDiff_const]
  | g + 1, N, P, A, hdeg => by
      let res := peelFirstGate P
      let G0 : MCGate N := res.1
      let q : (Fin N → Bool) → Bool := fun x => G0.left.eval x && G0.right.eval x
      have hq_mem : (fun x => boolToZ2 (q x)) ∈ PolyLe N 2 := by
        have hp : (fun x => boolToZ2 (q x)) =
            (fun x => boolToZ2 (G0.left.eval x)) * (fun x => boolToZ2 (G0.right.eval x)) := by
          funext x; exact boolToZ2_and _ _
        rw [hp]; exact polyLe_mul (mcAffine_eval_mem_polyLe G0.left) (mcAffine_eval_mem_polyLe G0.right)
      let A' : MCAffine ((N + 1) + g) := A.castLen (by omega : N + (g + 1) = (N + 1) + g)
      let G : F2Fun (N + 1) := fun y => boolToZ2 (A'.eval (res.2.evalWires y))
      let H : F2Fun N := fun x => boolToZ2 (A.eval (P.evalWires x))
      have hH_eq : ∀ x : Fin N → Bool, H x = G (Fin.snoc (α := fun _ => Bool) x (q x)) := fun x => by
        dsimp only [H, G, A', q, G0, res]
        have heq := peelFirstGate_evalWires P x
        have hc := (mcAffine_castLen_eval_local (by omega : N + (g + 1) = (N + 1) + g) A (P.evalWires x) _ heq).symm
        exact congrArg boolToZ2 hc
      have hH_fun : H = fun x => G (Fin.snoc (α := fun _ => Bool) x (q x)) := funext hH_eq
      -- G must have full degree g + 1 (otherwise substituting q gives H ∈ PolyLe N (g + 1), contradicting hdeg)!
      have hG_deg : G ∉ PolyLe (N + 1) g := by
        intro hG_le
        apply hdeg
        change H ∈ PolyLe N (g + 1)
        rw [hH_fun]
        exact polyLe_subst_quad hG_le hq_mem
      obtain ⟨M, β_G, hM_top, hM_d1, hM_d2, hM_span⟩ := mcProgram_mixed_diff_bivector g (N + 1) res.2 A' hG_deg
      -- Some row r₀ of M MUST involve Fin.last N (otherwise H ∈ PolyLe N (g + 1), contradicting hdeg)!
      have hlast : ∃ r₀ : Fin (g + 1), M r₀ (Fin.last N) = 1 := by
        by_contra hno; push Not at hno
        have hzero : ∀ r : Fin (g + 1), M r (Fin.last N) = 0 := fun r => by
          rcases z2_eq_zero_or_one (M r (Fin.last N)) with h | h
          · exact h
          · exact absurd h (hno r)
        apply hdeg
        have hsub1 := polyLe_subst_quad hM_top hq_mem
        have heq1 : (fun x => (G + linProd M) (Fin.snoc (α := fun _ => Bool) x (q x))) =
            H + linProd (fun r i => M r i.castSucc) := by
          funext x; simp only [Pi.add_apply, hH_eq x, linProd]
          congr 1; refine Finset.prod_congr rfl fun r _ => ?_
          rw [Fin.sum_univ_castSucc, hzero r, zero_mul, add_zero]
          exact Finset.sum_congr rfl fun i _ => by simp [Fin.snoc_castSucc]
        rw [heq1] at hsub1
        have hsum : H = (H + linProd (fun r i => M r i.castSucc)) + linProd (fun r i => M r i.castSucc) := by
          funext x; simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]
        change H ∈ PolyLe N (g + 1)
        rw [hsum]
        exact Submodule.add_mem _ hsub1 (linProd_mem_polyLe _)
      obtain ⟨r₀, hr₀⟩ := hlast
      let c_red : Fin (g + 1) → ZMod 2 := fun r => if r = r₀ then 0 else M r (Fin.last N)
      have hc0 : c_red r₀ = 0 := by simp [c_red]
      obtain ⟨T_red, hred_ann, hred_prod, hred_b2, hred_b4⟩ := exists_rowReduce_biv M r₀ c_red hc0
      let M' : Fin (g + 1) → Fin (N + 1) → ZMod 2 := fun r j => M r j + c_red r * M r₀ j
      have hM'_last : ∀ r : Fin (g + 1), M' r (Fin.last N) = if r = r₀ then 1 else 0 := fun r => by
        dsimp only [M', c_red]
        by_cases hr : r = r₀
        · subst hr; simp [hr₀]
        · simp [hr, hr₀]
      have hM'_top : (G + linProd M') ∈ PolyLe (N + 1) g := by
        have htri : G + linProd M' = (G + linProd M) + (linProd M + linProd M') := by
          funext y; simp only [Pi.add_apply]; rw [add_assoc, ← add_assoc (linProd M y), z2_add_self, zero_add]
        rw [htri]
        exact Submodule.add_mem _ hM_top hred_prod
      let β' : (Fin (N + 1) → Bool) → Biv (g + 1) := fun y => T_red (β_G y)
      have hM'_d1 : ∀ u', Annihilates M' u' → (boolDiff u' G + contractBiv2 M' (β' u')) ∈ PolyLt (N + 1) (g - 1) := by
        intro u' hu'
        have hu := (hred_ann u').mp hu'
        have htri : boolDiff u' G + contractBiv2 M' (β' u') =
            (boolDiff u' G + contractBiv2 M (β_G u')) +
            (contractBiv2 M (β_G u') + contractBiv2 M' (T_red (β_G u'))) := by
          funext y; simp only [Pi.add_apply]; rw [add_assoc, ← add_assoc (contractBiv2 M (β_G u') y), z2_add_self, zero_add]
        rw [htri]
        exact Submodule.add_mem _ (hM_d1 u' hu) (hred_b2 (β_G u'))
      have hM'_d2 : ∀ u' v', Annihilates M' u' → Annihilates M' v' →
          (boolDiff u' (boolDiff v' G) + contractBiv4 M' (β' u') (β' v')) ∈ PolyLt (N + 1) (g - 3) := by
        intro u' v' hu' hv'
        have hu := (hred_ann u').mp hu'
        have hv := (hred_ann v').mp hv'
        have htri : boolDiff u' (boolDiff v' G) + contractBiv4 M' (β' u') (β' v') =
            (boolDiff u' (boolDiff v' G) + contractBiv4 M (β_G u') (β_G v')) +
            (contractBiv4 M (β_G u') (β_G v') + contractBiv4 M' (T_red (β_G u')) (T_red (β_G v'))) := by
          funext y; simp only [Pi.add_apply]
          rw [add_assoc, ← add_assoc (contractBiv4 M (β_G u') (β_G v') y), z2_add_self, zero_add]
        rw [htri]
        exact Submodule.add_mem _ (hM_d2 u' v' hu hv) (hred_b4 (β_G u') (β_G v'))
      -- Define L : Fin (g + 2) → Fin N → ZMod 2
      let L : Fin (g + 2) → Fin N → ZMod 2 := Fin.lastCases
        (fun i => boolToZ2 (G0.right.mask i))
        (fun r i => if r = r₀ then boolToZ2 (G0.left.mask i) else M' r i.castSucc)
      -- Define δ_u and u' for any u : Fin N → Bool
      let δ_of : (Fin N → Bool) → ZMod 2 := fun u => evalLin (fun i => M' r₀ i.castSucc) u
      let liftU : (Fin N → Bool) → Fin (N + 1) → Bool := fun u => Fin.snoc (α := fun _ => Bool) u (z2ToBool (δ_of u))
      let β_H : (Fin N → Bool) → Biv (g + 2) := fun u => liftBiv r₀ (β' (liftU u)) (δ_of u)
      -- Helper: if u annihilates L, then q is invariant under u AND liftU u annihilates M'!
      have hq_inv : ∀ u, Annihilates L u → ∀ x, q (fun i => xor (x i) (u i)) = q x := by
        intro u hu x
        have hL_l : evalLin (fun i => boolToZ2 (G0.left.mask i)) u = 0 := by
          simpa [L] using hu r₀.castSucc
        have hL_r : evalLin (fun i => boolToZ2 (G0.right.mask i)) u = 0 := by
          simpa [L] using hu (Fin.last (g + 1))
        have hgl : G0.left.eval (fun i => xor (x i) (u i)) = G0.left.eval x := by
          apply boolToZ2_injective
          rw [mcAffine_eval_z2, mcAffine_eval_z2]
          change boolToZ2 G0.left.const + evalLin _ _ = boolToZ2 G0.left.const + evalLin _ _
          rw [evalLin_xor, hL_l, add_zero]
        have hgr : G0.right.eval (fun i => xor (x i) (u i)) = G0.right.eval x := by
          apply boolToZ2_injective
          rw [mcAffine_eval_z2, mcAffine_eval_z2]
          change boolToZ2 G0.right.const + evalLin _ _ = boolToZ2 G0.right.const + evalLin _ _
          rw [evalLin_xor, hL_r, add_zero]
        simp only [q, hgl, hgr]
      have hlift_ann : ∀ u, Annihilates L u → Annihilates M' (liftU u) := by
        intro u hu r
        simp only [evalLin, Fin.sum_univ_castSucc, hM'_last r, liftU, Fin.snoc_castSucc, Fin.snoc_last,
          boolToZ2_z2ToBool]
        by_cases hrr0 : r = r₀
        · subst hrr0; simp only [↓reduceIte, one_mul, δ_of, evalLin, z2_add_self]
        · simp only [hrr0, ↓reduceIte, zero_mul, add_zero]
          simpa [L, hrr0, evalLin] using hu r.castSucc
      -- Helper: top blade (H + linProd L) ∈ PolyLe N (g + 1)
      have hH_top : (H + linProd L) ∈ PolyLe N (g + 1) := by
        have hsub1 : (H + fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLe N (g + 1) := by
          have hs := polyLe_subst_quad hM'_top hq_mem
          have heq : (fun x => (G + linProd M') (Fin.snoc (α := fun _ => Bool) x (q x))) =
              H + fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x)) := by
            funext x; simp only [Pi.add_apply, hH_eq x]
          rwa [heq] at hs
        have hsub2 := subst_linProdOn_with_r0 M' r₀ hM'_last G0 L rfl Finset.univ (Finset.mem_univ r₀)
        have huniv_eq : insert (Fin.last (g + 1)) (Finset.univ.image (Fin.castSucc : Fin (g + 1) → Fin (g + 2))) =
            Finset.univ := by
          ext j; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          refine Fin.lastCases (Or.inl rfl) (fun r => Or.inr ⟨r, rfl⟩) j
        rw [huniv_eq, linProdOn_univ, linProdOn_univ, Finset.card_univ, Fintype.card_fin, mem_polyLt_succ_iff] at hsub2
        have htri : H + linProd L =
            (H + fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))) +
            ((fun x => linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))) + linProd L) := by
          funext x; simp only [Pi.add_apply]
          rw [add_assoc, ← add_assoc (linProd M' (Fin.snoc (α := fun _ => Bool) x (q x))), z2_add_self, zero_add]
        rw [htri]; exact Submodule.add_mem _ hsub1 hsub2
      have hE_linProdOn := boolDiff_lastDir_linProdOn_with_r0 M' r₀ hM'_last G0 L rfl
      have hcb2_lift := contractBiv2_lift_subst_mem M' r₀ hM'_last G0 L rfl
      have hcb4_lift := contractBiv4_lift_subst_mem M' r₀ hM'_last G0 L rfl
      -- Now assemble ALL FOUR conclusions of the induction step!
      refine ⟨L, β_H, hH_top, ?_, ?_, ?_⟩
      · -- (2) First difference: boolDiff u H + contractBiv2 L (β_H u) ∈ PolyLt N g
        intro u hu
        have hqu := hq_inv u hu
        have hu' := hlift_ann u hu
        have hpull : boolDiff u H =
            (fun x => boolDiff (liftU u) G (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of u • (fun x => boolDiff (lastDir N) G (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of u • (fun x => boolDiff (lastDir N) (boolDiff (liftU u) G) (Fin.snoc (α := fun _ => Bool) x (q x))) := by
          funext x
          simpa [hH_fun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftU, δ_of] using
            boolDiff_subst_eq_of_inv G q u hqu (δ_of u) x
        rw [hpull]
        -- Term 1: (boolDiff (liftU u) G + contractBiv2 M' (β' (liftU u))) ∈ PolyLt (N + 1) (g - 1) -> subst ∈ PolyLt N g
        have ht1 : (fun x => (boolDiff (liftU u) G + contractBiv2 M' (β' (liftU u)))
            (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLt N g := by
          have hsub := hM'_d1 (liftU u) hu'
          by_cases hg1 : 1 ≤ g
          · exact polyLt_mono (by omega) (polyLt_subst_quad hsub hq_mem)
          · have h0 : g - 1 = 0 := by omega
            rw [h0, mem_polyLt_zero_iff] at hsub
            have hz : (fun x => (boolDiff (liftU u) G + contractBiv2 M' (β' (liftU u)))
                (Fin.snoc (α := fun _ => Bool) x (q x))) = 0 := by
              funext x; rw [hsub]; rfl
            rw [hz]; exact Submodule.zero_mem _
        -- Term 2: δ_of u • (E (G + linProd M'))(x, q(x)) ∈ PolyLt N g!
        have ht2 : (fun x => boolDiff (lastDir N) G (Fin.snoc (α := fun _ => Bool) x (q x))) +
            linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) ∈ PolyLt N g := by
          have hE := boolDiff_lastDir_subst_mem_polyLt q (f := G + linProd M') (d := g) hM'_top
          have heq : (fun x => boolDiff (lastDir N) (G + linProd M') (Fin.snoc (α := fun _ => Bool) x (q x))) =
              (fun x => boolDiff (lastDir N) G (Fin.snoc (α := fun _ => Bool) x (q x))) +
              linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) := by
            funext x; simp only [boolDiff_add, Pi.add_apply, ← linProdOn_univ, hE_linProdOn, Finset.mem_univ, ↓reduceIte]
            congr 2; ext j
            simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
            refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun r => by simp [Fin.castSucc_ne_last]) j
          rwa [heq] at hE
        -- Term 3: E (boolDiff (liftU u) G) (x, q(x)) ∈ PolyLt N g!
        have ht3 : (fun x => boolDiff (lastDir N) (boolDiff (liftU u) G)
            (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLt N g := by
          have hdu_mem : boolDiff (liftU u) G ∈ PolyLt (N + 1) g := by
            have hsum : boolDiff (liftU u) G =
                (boolDiff (liftU u) G + contractBiv2 M' (β' (liftU u))) + contractBiv2 M' (β' (liftU u)) := by
              funext y; simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]
            rw [hsum]
            exact Submodule.add_mem _ (polyLt_mono (by omega) (hM'_d1 (liftU u) hu'))
              (by simpa using contractBiv2_mem_polyLt M' (β' (liftU u)))
          by_cases hg1 : 1 ≤ g
          · have heq : g = (g - 1) + 1 := by omega
            rw [heq] at hdu_mem
            exact polyLt_mono (by omega) (boolDiff_lastDir_subst_mem_polyLt q hdu_mem)
          · have h0 : g = 0 := by omega
            rw [h0, mem_polyLt_zero_iff] at hdu_mem
            rw [hdu_mem, boolDiff_zero_fun]; exact Submodule.zero_mem _
        -- Combine ht1 + δ•ht2 + δ•ht3 + hcb2_lift!
        have htot : (fun x => boolDiff (liftU u) G (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of u • (fun x => boolDiff (lastDir N) G (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of u • (fun x => boolDiff (lastDir N) (boolDiff (liftU u) G) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            contractBiv2 L (β_H u) =
            (fun x => (boolDiff (liftU u) G + contractBiv2 M' (β' (liftU u))) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of u • ((fun x => boolDiff (lastDir N) G (Fin.snoc (α := fun _ => Bool) x (q x))) +
              linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1)))) +
            δ_of u • (fun x => boolDiff (lastDir N) (boolDiff (liftU u) G) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            ((fun x => contractBiv2 M' (β' (liftU u)) (Fin.snoc (α := fun _ => Bool) x (q x))) +
              δ_of u • linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) +
              contractBiv2 L (liftBiv r₀ (β' (liftU u)) (δ_of u))) := by
          funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, β_H]
          set A := boolDiff (liftU u) G (Fin.snoc (α := fun _ => Bool) x (q x))
          set B := boolDiff (lastDir N) G (Fin.snoc (α := fun _ => Bool) x (q x))
          set C := boolDiff (lastDir N) (boolDiff (liftU u) G) (Fin.snoc (α := fun _ => Bool) x (q x))
          set K := contractBiv2 M' (β' (liftU u)) (Fin.snoc (α := fun _ => Bool) x (q x))
          set P0 := linProdOn L ((Finset.univ.erase r₀.castSucc).erase (Fin.last (g + 1))) x
          set CL := contractBiv2 L (liftBiv r₀ (β' (liftU u)) (δ_of u)) x
          ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
        rw [htot]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ht1 (Submodule.smul_mem _ _ ht2))
          (Submodule.smul_mem _ _ ht3)) (hcb2_lift (β' (liftU u)) (δ_of u))
      · -- (3) Double difference: boolDiff u (boolDiff v H) + contractBiv4 L (β_H u) (β_H v) ∈ PolyLt N (g - 2)
        intro u v hu hv
        have hqu := hq_inv u hu
        have hqv := hq_inv v hv
        have hu' := hlift_ann u hu
        have hv' := hlift_ann v hv
        have hpull2 : boolDiff u (boolDiff v H) =
            (fun x => boolDiff (liftU u) (boolDiff (liftU v) G) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of u • (fun x => boolDiff (lastDir N) (boolDiff (liftU v) G) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of v • (fun x => boolDiff (lastDir N) (boolDiff (liftU u) G) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            (δ_of u + δ_of v) •
              (fun x => boolDiff (lastDir N) (boolDiff (liftU u) (boolDiff (liftU v) G)) (Fin.snoc (α := fun _ => Bool) x (q x))) := by
          funext x
          simpa [hH_fun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftU, δ_of] using
            boolDiff2_subst_eq_of_inv G q u v hqu hqv (δ_of u) (δ_of v) x
        rw [hpull2]
        -- Handle g ≤ 2 cleanly (where g - 2 = 0, PolyLt N 0 = ⊥)!
        have ht1 : (fun x => (boolDiff (liftU u) (boolDiff (liftU v) G) +
              contractBiv4 M' (β' (liftU u)) (β' (liftU v))) (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLt N (g - 2) := by
          have hsub := hM'_d2 (liftU u) (liftU v) hu' hv'
          by_cases hg3 : 3 ≤ g
          · have h1 := polyLt_subst_quad hsub hq_mem
            exact polyLt_mono (by omega) h1
          · have h0 : g - 3 = 0 := by omega
            rw [h0, mem_polyLt_zero_iff] at hsub
            have hz : (fun x => (boolDiff (liftU u) (boolDiff (liftU v) G) +
                contractBiv4 M' (β' (liftU u)) (β' (liftU v))) (Fin.snoc (α := fun _ => Bool) x (q x))) = 0 := by
              funext x; rw [hsub]; rfl
            rw [hz]; exact Submodule.zero_mem _
        have ht2 : (fun x => boolDiff (lastDir N) (boolDiff (liftU v) G + contractBiv2 M' (β' (liftU v)))
              (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLt N (g - 2) := by
          have hsub := hM'_d1 (liftU v) hv'
          by_cases hg2 : 2 ≤ g
          · have heq : g - 1 = (g - 2) + 1 := by omega
            rw [heq] at hsub
            exact boolDiff_lastDir_subst_mem_polyLt q hsub
          · have h0 : g - 1 = 0 := by omega
            rw [h0, mem_polyLt_zero_iff] at hsub
            rw [hsub, boolDiff_zero_fun]; exact Submodule.zero_mem _
        have ht3 : (fun x => boolDiff (lastDir N) (boolDiff (liftU u) G + contractBiv2 M' (β' (liftU u)))
              (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLt N (g - 2) := by
          have hsub := hM'_d1 (liftU u) hu'
          by_cases hg2 : 2 ≤ g
          · have heq : g - 1 = (g - 2) + 1 := by omega
            rw [heq] at hsub
            exact boolDiff_lastDir_subst_mem_polyLt q hsub
          · have h0 : g - 1 = 0 := by omega
            rw [h0, mem_polyLt_zero_iff] at hsub
            rw [hsub, boolDiff_zero_fun]; exact Submodule.zero_mem _
        have ht4 : (fun x => boolDiff (lastDir N) (boolDiff (liftU u) (boolDiff (liftU v) G))
              (Fin.snoc (α := fun _ => Bool) x (q x))) ∈ PolyLt N (g - 2) := by
          have hduv : boolDiff (liftU u) (boolDiff (liftU v) G) ∈ PolyLt (N + 1) (g - 2) := by
            have hsum : boolDiff (liftU u) (boolDiff (liftU v) G) =
                (boolDiff (liftU u) (boolDiff (liftU v) G) + contractBiv4 M' (β' (liftU u)) (β' (liftU v))) +
                contractBiv4 M' (β' (liftU u)) (β' (liftU v)) := by
              funext y; simp only [Pi.add_apply, add_assoc, z2_add_self, add_zero]
            rw [hsum]
            exact Submodule.add_mem _ (polyLt_mono (by omega) (hM'_d2 (liftU u) (liftU v) hu' hv'))
              (by simpa using contractBiv4_mem_polyLt M' (β' (liftU u)) (β' (liftU v)))
          by_cases hg3 : 3 ≤ g
          · have heq : g - 2 = (g - 3) + 1 := by omega
            rw [heq] at hduv
            exact polyLt_mono (by omega) (boolDiff_lastDir_subst_mem_polyLt q hduv)
          · have h0 : g - 2 = 0 := by omega
            rw [h0, mem_polyLt_zero_iff] at hduv
            rw [hduv, boolDiff_zero_fun]; exact Submodule.zero_mem _
        have htot : (fun x => boolDiff (liftU u) (boolDiff (liftU v) G) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of u • (fun x => boolDiff (lastDir N) (boolDiff (liftU v) G) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of v • (fun x => boolDiff (lastDir N) (boolDiff (liftU u) G) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            (δ_of u + δ_of v) •
              (fun x => boolDiff (lastDir N) (boolDiff (liftU u) (boolDiff (liftU v) G)) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            contractBiv4 L (β_H u) (β_H v) =
            (fun x => (boolDiff (liftU u) (boolDiff (liftU v) G) +
              contractBiv4 M' (β' (liftU u)) (β' (liftU v))) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of u • (fun x => boolDiff (lastDir N) (boolDiff (liftU v) G + contractBiv2 M' (β' (liftU v)))
              (Fin.snoc (α := fun _ => Bool) x (q x))) +
            δ_of v • (fun x => boolDiff (lastDir N) (boolDiff (liftU u) G + contractBiv2 M' (β' (liftU u)))
              (Fin.snoc (α := fun _ => Bool) x (q x))) +
            (δ_of u + δ_of v) •
              (fun x => boolDiff (lastDir N) (boolDiff (liftU u) (boolDiff (liftU v) G)) (Fin.snoc (α := fun _ => Bool) x (q x))) +
            ((fun x => contractBiv4 M' (β' (liftU u)) (β' (liftU v)) (Fin.snoc (α := fun _ => Bool) x (q x))) +
              δ_of u • (fun x => boolDiff (lastDir N) (contractBiv2 M' (β' (liftU v))) (Fin.snoc (α := fun _ => Bool) x (q x))) +
              δ_of v • (fun x => boolDiff (lastDir N) (contractBiv2 M' (β' (liftU u))) (Fin.snoc (α := fun _ => Bool) x (q x))) +
              contractBiv4 L (liftBiv r₀ (β' (liftU u)) (δ_of u)) (liftBiv r₀ (β' (liftU v)) (δ_of v))) := by
          funext x
          simp only [boolDiff_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, β_H]
          set A := boolDiff (liftU u) (boolDiff (liftU v) G) (Fin.snoc (α := fun _ => Bool) x (q x))
          set Bv := boolDiff (lastDir N) (boolDiff (liftU v) G) (Fin.snoc (α := fun _ => Bool) x (q x))
          set Bu := boolDiff (lastDir N) (boolDiff (liftU u) G) (Fin.snoc (α := fun _ => Bool) x (q x))
          set D0 := boolDiff (lastDir N) (boolDiff (liftU u) (boolDiff (liftU v) G)) (Fin.snoc (α := fun _ => Bool) x (q x))
          set K4 := contractBiv4 M' (β' (liftU u)) (β' (liftU v)) (Fin.snoc (α := fun _ => Bool) x (q x))
          set Kv := boolDiff (lastDir N) (contractBiv2 M' (β' (liftU v))) (Fin.snoc (α := fun _ => Bool) x (q x))
          set Ku := boolDiff (lastDir N) (contractBiv2 M' (β' (liftU u))) (Fin.snoc (α := fun _ => Bool) x (q x))
          set CL := contractBiv4 L (liftBiv r₀ (β' (liftU u)) (δ_of u)) (liftBiv r₀ (β' (liftU v)) (δ_of v)) x
          ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
        rw [htot]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          ht1 (Submodule.smul_mem _ _ ht2)) (Submodule.smul_mem _ _ ht3)) (Submodule.smul_mem _ _ ht4))
          (hcb4_lift (β' (liftU u)) (β' (liftU v)) (δ_of u) (δ_of v))
      · -- (4) Bivector-space dimension bound: for 2 ≤ g + 1 (i.e. 1 ≤ g), dim ℬ(H) ≤ g!
        intro hge2
        by_cases hg1 : g = 1
        · subst hg1
          -- When g = 1 (D = 3): liftBivLin r₀ kills EVERY pair because Fin 2 has only 1 element ≠ r₀!
          refine ⟨{basisBivLast r₀}, by simp, fun u _ => ?_⟩
          have heq : β_H u = δ_of u • basisBivLast r₀ := by
            dsimp only [β_H]; rw [liftBiv_eq_add, liftBivLin_eq_zero_of_one, zero_add]
          rw [heq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
        · have hg2 : 2 ≤ g := by omega
          obtain ⟨S_G, hS_card, hS_mem⟩ := hM_span hg2
          let φ : Biv (g + 1) →ₗ[ZMod 2] Biv (g + 2) := (liftBivLin r₀).comp T_red
          let S_H : Finset (Biv (g + 2)) := insert (basisBivLast r₀) (S_G.image φ)
          refine ⟨S_H, ?_, ?_⟩
          · calc S_H.card ≤ (S_G.image φ).card + 1 := Finset.card_insert_le _ _
              _ ≤ S_G.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
              _ ≤ (g - 1) + 1 := Nat.add_le_add_right hS_card 1
              _ = g := by omega
          · intro u hu
            have hmemG := hS_mem (liftU u) ((hred_ann (liftU u)).mp (hlift_ann u hu))
            have hφ_mem : φ (β_G (liftU u)) ∈ Submodule.span (ZMod 2) (S_H : Set _) := by
              have hmap : φ (β_G (liftU u)) ∈ Submodule.map φ (Submodule.span (ZMod 2) (S_G : Set _)) :=
                Submodule.mem_map_of_mem hmemG
              rw [Submodule.map_span] at hmap
              refine Submodule.span_mono ?_ hmap
              rintro _ ⟨b, hb, rfl⟩
              exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ hb))
            have heq : β_H u = φ (β_G (liftU u)) + δ_of u • basisBivLast r₀ := by
              dsimp only [β_H, β', φ]; exact liftBiv_eq_add r₀ (T_red (β_G (liftU u))) (δ_of u)
            rw [heq]
            exact Submodule.add_mem _ hφ_mem
              (Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))

/-- `MCCircuit` interface for the degree-limit mixed-difference & bivector-contraction theorem. -/
theorem mcCircuit_mixed_diff_bivector {N D : ℕ} (hD : 1 ≤ D) (C : MCCircuit N 1)
    (hsize : C.mcSize ≤ D - 1)
    (hdeg : (fun x => boolToZ2 (C.eval x 0)) ∉ PolyLe N (D - 1)) :
    ∃ (L : Fin D → Fin N → ZMod 2) (β : (Fin N → Bool) → Biv D),
      let H : F2Fun N := fun x => boolToZ2 (C.eval x 0)
      (H + linProd L) ∈ PolyLe N (D - 1) ∧
      (∀ u, Annihilates L u → (boolDiff u H + contractBiv2 L (β u)) ∈ PolyLt N (D - 2)) ∧
      (∀ u v, Annihilates L u → Annihilates L v →
        (boolDiff u (boolDiff v H) + contractBiv4 L (β u) (β v)) ∈ PolyLt N (D - 4)) ∧
      (3 ≤ D → ∃ S : Finset (Biv D), S.card ≤ D - 2 ∧
        ∀ u, Annihilates L u → β u ∈ Submodule.span (ZMod 2) (S : Set _)) := by
  have hlt : ¬ C.mcSize < D - 1 := by
    intro hlt
    apply hdeg
    have hout : (fun x => boolToZ2 (C.eval x 0)) =
        (fun _ => boolToZ2 (C.outputs 0).const) +
          ∑ i : Fin (N + C.mcSize), boolToZ2 ((C.outputs 0).mask i) •
            (fun x => boolToZ2 (C.prog.evalWires x i)) := by
      funext x; simp only [MCCircuit.eval, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact mcAffine_eval_z2 (C.outputs 0) (C.prog.evalWires x)
    rw [hout]
    refine polyLe_mono (by omega : C.mcSize + 1 ≤ D - 1) (Submodule.add_mem _ (const_mem_polyLe _)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mcProgram_wire_mem_polyLe C.mcSize N C.prog i)))
  have hEq : C.mcSize + 1 = D := by omega
  subst hEq
  simpa [MCCircuit.eval] using mcProgram_mixed_diff_bivector C.mcSize N C.prog (C.outputs 0) hdeg

/-- Full-`B₂` interface for the degree-limit mixed-difference & bivector-contraction theorem. -/
theorem b2Circuit_mixed_diff_bivector {N D : ℕ} (hD : 1 ≤ D) (B : B2Circuit N 1)
    (hsize : B.nonlinearGateCount ≤ D - 1)
    (hdeg : (fun x => boolToZ2 (B.eval x 0)) ∉ PolyLe N (D - 1)) :
    ∃ (L : Fin D → Fin N → ZMod 2) (β : (Fin N → Bool) → Biv D),
      let H : F2Fun N := fun x => boolToZ2 (B.eval x 0)
      (H + linProd L) ∈ PolyLe N (D - 1) ∧
      (∀ u, Annihilates L u → (boolDiff u H + contractBiv2 L (β u)) ∈ PolyLt N (D - 2)) ∧
      (∀ u v, Annihilates L u → Annihilates L v →
        (boolDiff u (boolDiff v H) + contractBiv4 L (β u) (β v)) ∈ PolyLt N (D - 4)) ∧
      (3 ≤ D → ∃ S : Finset (Biv D), S.card ≤ D - 2 ∧
        ∀ u, Annihilates L u → β u ∈ Submodule.span (ZMod 2) (S : Set _)) := by
  let C := b2Circuit_to_mcCircuit B
  have hev : (fun x => boolToZ2 (C.eval x 0)) = (fun x => boolToZ2 (B.eval x 0)) := by
    funext x; rw [b2Circuit_to_mcCircuit_eval]
  have hsz : C.mcSize ≤ D - 1 := by rwa [b2Circuit_to_mcCircuit_mcSize]
  have hdeg' : (fun x => boolToZ2 (C.eval x 0)) ∉ PolyLe N (D - 1) := by rwa [hev]
  simpa [hev] using mcCircuit_mixed_diff_bivector hD C hsz hdeg'

end MasterMixedDiff

end RhoFloor.Frontier.Track43
