module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track38.BeyondDegreeCore
public import RhoFloor.Frontier.Track43.MixedDiffEngine

/-!
# Track 43 (Module 2): Pure-Blade Single-Output Infinite Families Past Degree

Using `mcCircuit_mixed_diff_bivector` from `Track43.MixedDiffEngine`, we prove
exact single-output multiplicative complexity lower bounds `MC(f_D) ≥ D` and
full-`B₂` nonlinear gate bounds `B₂ NL(f_D) ≥ D` on TWO explicit infinite families
whose top degree-`D` homogeneous part is a **SINGLE pure `D`-blade** `x_0 ⋯ x_{D-1}`
(making Track 38's Plücker / Hodge top-degree obstructions 100% blind):

1. **`pureBladeTarget D` (`∀ D ≥ 4`, `N = D + 2`):**
   `f_D(x_0,…,x_{D-1}, y_0, y_1) = x_0⋯x_{D-1} + y_0·x_2⋯x_{D-1} + y_1·x_0 x_1 x_4⋯x_{D-1}`.
   - Proves `MC(f_D) ≥ D` and `B₂ NL(f_D) ≥ D` via the degree-`D - 4` double-difference
     bivector-contraction obstruction (`β_{y_0} ∧ β_{y_1} ≠ 0` while `Δ_{y_0} Δ_{y_1} f_D = 0`).
   - Exhibits an explicit `D`-AND circuit (`pureBladeTarget_mc_le`) ⇒ **EXACT `MC = B₂ NL = D`**!

2. **`bivDimTarget D` (`∀ D ≥ 3`, `N = 2D - 1`):**
   `g_D(x_0,…,x_{D-1}, y_0,…,y_{D-2}) = x_0⋯x_{D-1} + ∑_{j=0}^{D-2} y_j · ∏_{k ∉ {0, j+1}} x_k`.
   - Top degree-`D` part is a pure `D`-blade AND every double contraction `β_i ∧ β_j = 0`,
     yet `dim ℬ(g_D) = D - 1 > D - 2`, forcing **`MC(g_D), B₂ NL(g_D) ≥ D`** for all `D ≥ 3`!
   - At `D = 3` (`N = 5`), exhibits an explicit `3`-AND witness ⇒ **EXACT `MC = B₂ NL = 3`**!
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track43

open scoped BigOperators Matrix
open Finset
open RhoFloor.Frontier.Track38

/-! ## Section 2.1: Coordinate Faces, Matrix-Identity Gaussian Reduction, and Bivector Extraction -/

section BivectorExtraction

/-- The coordinate face fixing all variables outside `S` to `false` and leaving `S` free. -/
def zeroFace {N : ℕ} (S : Finset (Fin N)) : CoordFace N :=
  ⟨fun _ => false, S⟩

lemma faceSum_zeroFace_monom_self {N : ℕ} (S : Finset (Fin N)) :
    faceSum (zeroFace S) (monom S) = 1 :=
  faceSum_monom_self (zeroFace S)

lemma faceSum_zeroFace_monom_eq_zero_of_not_subset {N : ℕ} (S T : Finset (Fin N)) (h : ¬ S ⊆ T) :
    faceSum (zeroFace S) (monom T) = 0 :=
  faceSum_monom_eq_zero_of_not_subset (zeroFace S) T h

/-- Standard unit direction flipping coordinate `j : Fin N`. -/
def unitDir {N : ℕ} (j : Fin N) : Fin N → Bool :=
  fun i => decide (i = j)

/-- Restrict a function `f : F2Fun (D + K)` to the first `D` coordinates (fixing the last `K` to `false`). -/
def restrictFirst {D K : ℕ} (f : F2Fun (D + K)) : F2Fun D :=
  fun x => f (Fin.addCases x (fun _ => false))

/-- Embed a subset `S ⊆ Fin D` into `Fin (D + K)` via `Fin.castAdd K`. -/
def embedFinset {D K : ℕ} (S : Finset (Fin D)) : Finset (Fin (D + K)) :=
  S.image (Fin.castAdd K)

lemma evalLin_unitDir {N : ℕ} (a : Fin N → ZMod 2) (j : Fin N) :
    evalLin a (unitDir j) = a j := by
  unfold evalLin unitDir
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma restrictFirst_add {D K : ℕ} (f g : F2Fun (D + K)) :
    restrictFirst (f + g) = restrictFirst f + restrictFirst g := rfl

lemma restrictFirst_smul {D K : ℕ} (c : ZMod 2) (f : F2Fun (D + K)) :
    restrictFirst (c • f) = c • restrictFirst f := rfl

lemma restrictFirst_monom {D K : ℕ} (S : Finset (Fin (D + K))) :
    restrictFirst (K := K) (monom S) =
      if h : ∀ j ∈ S, j.1 < D then
        monom (S.attach.image fun j => (⟨j.1.1, h j.1 j.2⟩ : Fin D))
      else 0 := by
  funext x
  split_ifs with h
  · simp only [restrictFirst, monom]
    symm
    refine Finset.prod_bij (fun (i : Fin D) _ => Fin.castAdd K i) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨⟨j, hj⟩, _, rfl⟩
      have hjeq : Fin.castAdd K (⟨j.1, h j hj⟩ : Fin D) = j := Fin.ext rfl
      rw [hjeq]; exact hj
    · intro a _ b _ hab; exact Fin.castAdd_injective D K hab
    · intro j hj
      refine ⟨⟨j.1, h j hj⟩, ?_, Fin.ext rfl⟩
      exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
    · intro i _; simp [Fin.addCases_left]
  · simp only [restrictFirst, monom, Pi.zero_apply]
    push Not at h
    obtain ⟨j, hj, hge⟩ := h
    refine Finset.prod_eq_zero hj ?_
    have hj_eq : j = Fin.natAdd D ⟨j.1 - D, by omega⟩ := by ext; simp; omega
    rw [hj_eq, Fin.addCases_right]; rfl

lemma boolDiff_unitDir_monom {N : ℕ} (j : Fin N) (S : Finset (Fin N)) :
    boolDiff (unitDir j) (monom S) = if j ∈ S then monom (S.erase j) else 0 := by
  funext x
  simp only [boolDiff, monom, unitDir]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    rw [← Finset.mul_prod_erase S _ hj, ← Finset.mul_prod_erase S (fun i => boolToZ2 (x i)) hj]
    have hrest : ∏ i ∈ S.erase j, boolToZ2 (xor (x i) (decide (i = j))) = ∏ i ∈ S.erase j, boolToZ2 (x i) :=
      Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest]
    have hjx : boolToZ2 (xor (x j) (decide (j = j))) = boolToZ2 (x j) + 1 := by
      simp only [decide_true]; cases x j <;> decide
    rw [hjx]
    set A := boolToZ2 (x j); set B := ∏ i ∈ S.erase j, boolToZ2 (x i)
    calc (A + 1) * B + A * B = (A * B + A * B) + B := by ring
      _ = B := by rw [z2_add_self, zero_add]
  · simp only [hj, ↓reduceIte, Pi.zero_apply]
    have hrest : ∏ i ∈ S, boolToZ2 (xor (x i) (decide (i = j))) = ∏ i ∈ S, boolToZ2 (x i) :=
      Finset.prod_congr rfl fun i hi => by
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [hne]
    rw [hrest, z2_add_self]

lemma restrictFirst_mem_polyLe {D K d : ℕ} {f : F2Fun (D + K)} (hf : f ∈ PolyLe (D + K) d) :
    restrictFirst f ∈ PolyLe D d := by
  refine Submodule.span_induction (p := fun g _ => restrictFirst g ∈ PolyLe D d) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    rw [restrictFirst_monom]
    split_ifs with hall
    · refine monom_mem_polyLe _ ?_
      calc (S.attach.image fun j => (⟨j.1.1, hall j.1 j.2⟩ : Fin D)).card
          ≤ S.attach.card := Finset.card_image_le
        _ = S.card := Finset.card_attach
        _ ≤ d := hS
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; exact Submodule.smul_mem _ c ha

lemma restrictFirst_mem_polyLt {D K d : ℕ} {f : F2Fun (D + K)} (hf : f ∈ PolyLt (D + K) d) :
    restrictFirst f ∈ PolyLt D d := by
  cases d with
  | zero =>
      rw [mem_polyLt_zero_iff] at hf ⊢
      funext x; simp [restrictFirst, hf]
  | succ d => exact restrictFirst_mem_polyLe hf

lemma restrictFirst_linProdOn {D K R : ℕ} (M : Fin R → Fin (D + K) → ZMod 2)
    (s : Finset (Fin R)) :
    restrictFirst (K := K) (linProdOn M s) = linProdOn (fun r i => M r (Fin.castAdd K i)) s := by
  funext x
  simp only [restrictFirst, linProdOn, evalLin]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fin.sum_univ_add]
  have h0 : ∑ j : Fin K, M r (Fin.natAdd D j) * boolToZ2 (Fin.addCases x (fun _ => false) (Fin.natAdd D j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [Fin.addCases_right]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i _ => by simp [Fin.addCases_left]

lemma restrictFirst_contractBiv2 {D K : ℕ} (M : Fin D → Fin (D + K) → ZMod 2) (β : Biv D) :
    restrictFirst (K := K) (contractBiv2 M β) =
      contractBiv2 (fun r i => M r (Fin.castAdd K i)) β := by
  funext x
  simp only [restrictFirst, contractBiv2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact congrFun (restrictFirst_linProdOn M ((Finset.univ.erase p.1).erase p.2)) x

lemma restrictFirst_contractBiv4 {D K : ℕ} (M : Fin D → Fin (D + K) → ZMod 2) (β₁ β₂ : Biv D) :
    restrictFirst (K := K) (contractBiv4 M β₁ β₂) =
      contractBiv4 (fun r i => M r (Fin.castAdd K i)) β₁ β₂ := by
  funext x
  simp only [restrictFirst, contractBiv4, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    exact congrFun (restrictFirst_linProdOn M ((((Finset.univ.erase p.1).erase p.2).erase q.1).erase q.2)) x
  · rfl

/-- If `L : Fin D → Fin (D + K) → ZMod 2` matches a function `f` modulo `PolyLe (D + K) (D - 1)`,
    where `faceSum` on the first `D` variables is `1` and `faceSum` on every other `D`-subset is `0`,
    then EVERY extra coordinate `Fin.natAdd D k` annihilates `L`, and the leading `D × D` block has `det = 1`! -/
lemma annihilates_extra_and_det_one {D K : ℕ} (hD : 1 ≤ D) (f : F2Fun (D + K))
    (L : Fin D → Fin (D + K) → ZMod 2)
    (htop : (f + linProd L) ∈ PolyLe (D + K) (D - 1))
    (hface0 : faceSum (zeroFace (embedFinset (K := K) Finset.univ)) f = 1)
    (hface_other : ∀ S : Finset (Fin (D + K)), S.card = D →
      S ≠ embedFinset (K := K) Finset.univ → faceSum (zeroFace S) f = 0) :
    Matrix.det (Matrix.of fun r c : Fin D => L r (Fin.castAdd K c)) = 1 ∧
    (∀ k : Fin K, Annihilates L (unitDir (Fin.natAdd D k))) := by
  let S₀ : Finset (Fin (D + K)) := embedFinset (K := K) Finset.univ
  have hface_eq : ∀ S : Finset (Fin (D + K)), S.card = D →
      faceSum (zeroFace S) (linProd L) = faceSum (zeroFace S) f := fun S hSc => by
    have h0 := faceSum_eq_zero_of_mem_polyLe (zeroFace S) htop (by simp [zeroFace, CoordFace.dim, hSc]; omega)
    rw [faceSum_add] at h0
    have h := congrArg (· + faceSum (zeroFace S) f) h0
    simp only [zero_add] at h
    rw [add_comm (faceSum (zeroFace S) f), add_assoc, z2_add_self, add_zero] at h
    exact h
  let e₀ : Fin D ≃ (zeroFace S₀).free :=
    { toFun := fun c => ⟨Fin.castAdd K c, Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩⟩
      invFun := fun y =>
        ⟨y.1.1, by
          have hy := y.2
          simp only [zeroFace, S₀, embedFinset, Finset.mem_image, Finset.mem_univ, true_and] at hy
          rcases hy with ⟨c, hc⟩; rw [← hc]; exact c.isLt⟩
      left_inv := fun c => Fin.ext rfl
      right_inv := fun y => by
        ext; rfl }
  have hS₀_card : S₀.card = D := by
    simp only [S₀, embedFinset]
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective D K), Finset.card_univ, Fintype.card_fin]
  have hdet0 : Matrix.det (Matrix.of fun r c : Fin D => L r (Fin.castAdd K c)) = 1 := by
    have h1 := faceSum_linProd_eq_det L (zeroFace S₀) e₀
    rw [hface_eq S₀ hS₀_card, hface0] at h1
    exact h1.symm
  refine ⟨hdet0, fun k r => ?_⟩
  rw [evalLin_unitDir]
  by_contra hnz
  -- Let M₀ be the invertible D × D leading block, and v be column (Fin.natAdd D k).
  let M₀ : Matrix (Fin D) (Fin D) (ZMod 2) := Matrix.of fun a b => L a (Fin.castAdd K b)
  have hunit : IsUnit M₀.det := by rw [hdet0]; exact isUnit_one
  let v : Fin D → ZMod 2 := fun a => L a (Fin.natAdd D k)
  let w : Fin D → ZMod 2 := (M₀⁻¹).mulVec v
  have hMw : M₀.mulVec w = v := by
    simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₀ hunit, Matrix.one_mulVec]
  have hw_nz : ∃ c₀ : Fin D, w c₀ = 1 := by
    by_contra hall; push Not at hall
    have hw0 : w = 0 := funext fun c => by
      rcases z2_eq_zero_or_one (w c) with h | h
      · exact h
      · exact absurd h (hall c)
    have hv0 : v = 0 := by rw [← hMw, hw0, Matrix.mulVec_zero]
    exact hnz (congrFun hv0 r)
  obtain ⟨c₀, hc₀⟩ := hw_nz
  -- Build the D-subset S' = insert (Fin.natAdd D k) (S₀.erase (Fin.castAdd K c₀)).
  let j_new : Fin (D + K) := Fin.natAdd D k
  let S' : Finset (Fin (D + K)) := insert j_new (S₀.erase (Fin.castAdd K c₀))
  have hj_not : j_new ∉ S₀ := by
    simp only [S₀, embedFinset, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro c he
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd, j_new, Fin.val_natAdd] at this
    omega
  have hc0_in : Fin.castAdd K c₀ ∈ S₀ := Finset.mem_image.mpr ⟨c₀, Finset.mem_univ _, rfl⟩
  have hS'_card : S'.card = D := by
    rw [Finset.card_insert_of_notMem (fun h => hj_not (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem hc0_in, hS₀_card]
    omega
  have hS'_ne : S' ≠ S₀ := fun h => hj_not (h ▸ Finset.mem_insert_self j_new _)
  -- Define bijection e' : Fin D ≃ (zeroFace S').free sending c₀ ↦ j_new and c ≠ c₀ ↦ castAdd c!
  let f' : Fin D → Fin (D + K) := fun c => if c = c₀ then j_new else Fin.castAdd K c
  have hf'_mem : ∀ c : Fin D, f' c ∈ S' := fun c => by
    dsimp only [f', S']
    by_cases hc : c = c₀
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩)
      intro he; exact hc (Fin.castAdd_injective D K he)
  have hf'_inj : Function.Injective f' := fun a b hab => by
    dsimp only [f'] at hab
    by_cases ha : a = c₀ <;> by_cases hb : b = c₀
    · exact ha.trans hb.symm
    · simp only [ha, hb, ↓reduceIte] at hab
      exact absurd (hab ▸ Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩) hj_not
    · simp only [ha, hb, ↓reduceIte] at hab
      exact absurd (hab.symm ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩) hj_not
    · simp only [ha, hb, ↓reduceIte] at hab
      exact Fin.castAdd_injective D K hab
  let e' : Fin D ≃ (zeroFace S').free :=
    Equiv.ofBijective (fun c => ⟨f' c, hf'_mem c⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h => hf'_inj (congrArg Subtype.val h), by
          change Fintype.card (Fin D) = Fintype.card S'
          rw [Fintype.card_fin, Fintype.card_coe, hS'_card]⟩)
  -- The matrix for e' is M₀.updateCol c₀ v!
  have hmat : (Matrix.of fun a b : Fin D => L a (e' b).1) = M₀.updateCol c₀ v := by
    ext a b
    simp only [Matrix.of_apply, Matrix.updateCol_apply, e', Equiv.ofBijective_apply, f', M₀, v, j_new]
    by_cases hb : b = c₀ <;> simp [hb]
  -- Compute det(M₀.updateCol c₀ v) = w c₀ * det M₀ = 1!
  have hdet_upd : (M₀.updateCol c₀ v).det = 1 := by
    have hv_sum : v = fun a => ∑ c : Fin D, w c • M₀ a c := by
      funext a
      have ha := congrFun hMw a
      simp only [Matrix.mulVec, dotProduct, smul_eq_mul] at ha ⊢
      rw [← ha]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hv_sum, Matrix.det_updateCol_sum, hc₀, one_smul, hdet0]
  have hface_S' := faceSum_linProd_eq_det L (zeroFace S') e'
  rw [hface_eq S' hS'_card, hface_other S' hS'_card hS'_ne, hmat, hdet_upd] at hface_S'
  exact zero_ne_one hface_S'

/-- Swap rows `a` and `b` of a `D × N` matrix. -/
def rowSwap {N D : ℕ} (M : Fin D → Fin N → ZMod 2) (a b : Fin D) : Fin D → Fin N → ZMod 2 :=
  fun r => M (Equiv.swap a b r)

/-- Matching dual bivector transform under `rowSwap M a b`. -/
def bivRowSwap {D : ℕ} (a b : Fin D) (β : Biv D) : Biv D :=
  fun x y => if x < y then bivGet β (Equiv.swap a b x) (Equiv.swap a b y) else 0

def bivRowSwap_linear {D : ℕ} (a b : Fin D) : Biv D →ₗ[ZMod 2] Biv D where
  toFun := bivRowSwap a b
  map_add' β₁ β₂ := by
    funext x y; simp only [bivRowSwap, bivGet, Pi.add_apply]; split_ifs <;> ring
  map_smul' c β := by
    funext x y; simp only [bivRowSwap, bivGet, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma linProd_rowSwap {N D : ℕ} (M : Fin D → Fin N → ZMod 2) (a b : Fin D) :
    linProd (rowSwap M a b) = linProd M := by
  funext x
  simp only [linProd, rowSwap]
  exact Fintype.prod_equiv (Equiv.swap a b) _ _ fun r => rfl

lemma linProdOn_rowSwap {N D : ℕ} (M : Fin D → Fin N → ZMod 2) (a b : Fin D) (s : Finset (Fin D)) :
    linProdOn (rowSwap M a b) s = linProdOn M (s.image (Equiv.swap a b)) := by
  funext x
  simp only [linProdOn, rowSwap]
  rw [Finset.prod_image (fun u _ v _ h => (Equiv.swap a b).injective h)]

lemma contractBiv2_rowSwap {N D : ℕ} (M : Fin D → Fin N → ZMod 2) (a b : Fin D) (β : Biv D) :
    contractBiv2 (rowSwap M a b) (bivRowSwap a b β) = contractBiv2 M β := by
  unfold contractBiv2
  let σ := Equiv.swap a b
  let mapP : Fin D × Fin D → Fin D × Fin D := fun p =>
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hmap_mem : ∀ p ∈ upperPairs D, mapP p ∈ upperPairs D := fun p hp => by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt hlt (σ.injective h)
    simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and, mapP]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  have hmap_invol : ∀ p ∈ upperPairs D, mapP (mapP p) = p := fun p hp => by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    dsimp only [mapP]
    split_ifs with h1 h2 h3
    · simp [σ]
    · exfalso; simp [σ] at h2; exact not_lt_of_ge h2 hlt
    · exfalso; simp [σ] at h3; exact not_lt_of_gt hlt h3
    · simp [σ]
  refine Finset.sum_bij (fun p _ => mapP p) hmap_mem
    (fun p₁ hp₁ p₂ hp₂ heq => by rw [← hmap_invol p₁ hp₁, ← hmap_invol p₂ hp₂, heq])
    (fun q hq => ⟨mapP q, hmap_mem q hq, hmap_invol q hq⟩) ?_
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt hlt (σ.injective h)
  rw [linProdOn_rowSwap]
  have hset : ((Finset.univ.erase p.1).erase p.2).image σ =
      (Finset.univ.erase (mapP p).1).erase (mapP p).2 := by
    ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨r, ⟨hr2, hr1⟩, rfl⟩
      dsimp only [mapP]; split_ifs
      · exact ⟨fun h => hr2 (σ.injective h), fun h => hr1 (σ.injective h)⟩
      · exact ⟨fun h => hr1 (σ.injective h), fun h => hr2 (σ.injective h)⟩
    · intro ⟨h2, h1⟩
      refine ⟨σ z, ?_, by simp [σ]⟩
      dsimp only [mapP] at h1 h2; split_ifs at h1 h2
      · exact ⟨fun h => h2 (by have := congrArg σ h; simpa [σ] using this),
               fun h => h1 (by have := congrArg σ h; simpa [σ] using this)⟩
      · exact ⟨fun h => h1 (by have := congrArg σ h; simpa [σ] using this),
               fun h => h2 (by have := congrArg σ h; simpa [σ] using this)⟩
  rw [hset]
  congr 1
  simp only [bivRowSwap, hlt, ↓reduceIte, mapP]
  by_cases hσ : σ p.1 < σ p.2
  · simp only [hσ, ↓reduceIte]; exact bivGet_of_lt β hσ
  · have hσ' : σ p.2 < σ p.1 := lt_of_le_of_ne (not_lt.mp hσ) hne.symm
    simp only [hσ, ↓reduceIte]; rw [bivGet_symm β (σ p.1) (σ p.2), bivGet_of_lt β hσ']

lemma contractBiv4_rowSwap {N D : ℕ} (M : Fin D → Fin N → ZMod 2) (a b : Fin D) (β₁ β₂ : Biv D) :
    contractBiv4 (rowSwap M a b) (bivRowSwap a b β₁) (bivRowSwap a b β₂) =
      contractBiv4 M β₁ β₂ := by
  unfold contractBiv4
  let σ := Equiv.swap a b
  let mapP : Fin D × Fin D → Fin D × Fin D := fun p =>
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hmap_mem : ∀ p ∈ upperPairs D, mapP p ∈ upperPairs D := fun p hp => by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt hlt (σ.injective h)
    simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and, mapP]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  have hmap_invol : ∀ p ∈ upperPairs D, mapP (mapP p) = p := fun p hp => by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    dsimp only [mapP]
    split_ifs with h1 h2 h3
    · simp [σ]
    · exfalso; simp [σ] at h2; exact not_lt_of_ge h2 hlt
    · exfalso; simp [σ] at h3; exact not_lt_of_gt hlt h3
    · simp [σ]
  have hmap_val : ∀ (f : Biv D) (p : Fin D × Fin D), p ∈ upperPairs D →
      bivRowSwap a b f p.1 p.2 = f (mapP p).1 (mapP p).2 := fun f p hp => by
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt hlt (σ.injective h)
    simp only [bivRowSwap, hlt, ↓reduceIte, mapP]
    by_cases hσ : σ p.1 < σ p.2
    · simp only [hσ, ↓reduceIte]; exact bivGet_of_lt f hσ
    · have hσ' : σ p.2 < σ p.1 := lt_of_le_of_ne (not_lt.mp hσ) hne.symm
      simp only [hσ, ↓reduceIte]; rw [bivGet_symm f (σ p.1) (σ p.2), bivGet_of_lt f hσ']
  have hmap_pair : ∀ p : Fin D × Fin D,
      ({(mapP p).1, (mapP p).2} : Finset (Fin D)) = ({p.1, p.2} : Finset (Fin D)).image σ := fun p => by
    dsimp only [mapP]; split_ifs
    · ext z; simp
    · ext z; simp [or_comm]
  refine Finset.sum_bij (fun p _ => mapP p) hmap_mem
    (fun p₁ hp₁ p₂ hp₂ heq => by rw [← hmap_invol p₁ hp₁, ← hmap_invol p₂ hp₂, heq])
    (fun q hq => ⟨mapP q, hmap_mem q hq, hmap_invol q hq⟩) fun p hp => ?_
  refine Finset.sum_bij (fun q _ => mapP q) hmap_mem
    (fun q₁ hq₁ q₂ hq₂ heq => by rw [← hmap_invol q₁ hq₁, ← hmap_invol q₂ hq₂, heq])
    (fun q hq => ⟨mapP q, hmap_mem q hq, hmap_invol q hq⟩) fun q hq => ?_
  have hdj_iff : Disjoint ({p.1, p.2} : Finset (Fin D)) {q.1, q.2} ↔
      Disjoint ({(mapP p).1, (mapP p).2} : Finset (Fin D)) {(mapP q).1, (mapP q).2} := by
    rw [hmap_pair p, hmap_pair q, Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨v, hv, huv⟩
      exact h hu (σ.injective huv ▸ hv)
    · intro h z hz1 hz2
      exact h (Finset.mem_image_of_mem σ hz1) (Finset.mem_image_of_mem σ hz2)
  by_cases hdj : Disjoint ({p.1, p.2} : Finset (Fin D)) {q.1, q.2}
  · simp only [hdj, hdj_iff.mp hdj, ↓reduceIte, hmap_val β₁ p hp, hmap_val β₂ q hq, linProdOn_rowSwap]
    congr 2
    ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨r, ⟨hq2, hq1, hp2, hp1⟩, rfl⟩
      have hnot_p : σ r ∉ ({(mapP p).1, (mapP p).2} : Finset (Fin D)) := by
        rw [hmap_pair p]; simp [σ.injective.eq_iff, hp1, hp2]
      have hnot_q : σ r ∉ ({(mapP q).1, (mapP q).2} : Finset (Fin D)) := by
        rw [hmap_pair q]; simp [σ.injective.eq_iff, hq1, hq2]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot_p hnot_q
      exact ⟨hnot_q.2, hnot_q.1, hnot_p.2, hnot_p.1⟩
    · intro ⟨hq2, hq1, hp2, hp1⟩
      refine ⟨σ z, ?_, by simp [σ]⟩
      have hnot_p : z ∉ ({p.1, p.2} : Finset (Fin D)).image σ := by
        rw [← hmap_pair p]; simp [hp1, hp2]
      have hnot_q : z ∉ ({q.1, q.2} : Finset (Fin D)).image σ := by
        rw [← hmap_pair q]; simp [hq1, hq2]
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, not_exists, not_and] at hnot_p hnot_q
      exact ⟨fun h => hnot_q (σ z) (Or.inr h) (by simp [σ]),
             fun h => hnot_q (σ z) (Or.inl h) (by simp [σ]),
             fun h => hnot_p (σ z) (Or.inr h) (by simp [σ]),
             fun h => hnot_p (σ z) (Or.inl h) (by simp [σ])⟩
  · simp only [hdj, mt hdj_iff.mpr hdj, ↓reduceIte]

/-- Identity `D × D` matrix over `ZMod 2`. -/
def idMat (D : ℕ) : Fin D → Fin D → ZMod 2 :=
  fun r c => if r = c then 1 else 0

lemma evalLin_idMat {D : ℕ} (r : Fin D) (x : Fin D → Bool) :
    evalLin (idMat D r) x = boolToZ2 (x r) := by
  unfold evalLin idMat
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hir; simp [hir.symm]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma linProdOn_idMat {D : ℕ} (s : Finset (Fin D)) :
    linProdOn (idMat D) s = monom s := by
  funext x; simp only [linProdOn, monom]
  exact Finset.prod_congr rfl fun r _ => evalLin_idMat r x

/-- **Gaussian elimination to the identity matrix preserving `contractBiv2` and `contractBiv4`:**
    For EVERY invertible `D × D` matrix `M` over `ZMod 2` (`det M = 1`), there exists a linear map
    `T : Biv D →ₗ[ZMod 2] Biv D` reducing `M` to `idMat D` modulo `PolyLt`! -/
theorem exists_biv_to_identity {D : ℕ} (M : Fin D → Fin D → ZMod 2)
    (hdet : Matrix.det (Matrix.of M) = 1) :
    ∃ T : Biv D →ₗ[ZMod 2] Biv D,
      (∀ β, contractBiv2 M β + contractBiv2 (idMat D) (T β) ∈ PolyLt D (D - 2)) ∧
      (∀ β₁ β₂, contractBiv4 M β₁ β₂ + contractBiv4 (idMat D) (T β₁) (T β₂) ∈ PolyLt D (D - 4)) := by
  -- Prove by induction on k ≤ D: there exist M_k, T_k matching idMat D on all columns < k, with det M_k = 1!
  have hstep : ∀ k : ℕ, k ≤ D →
      ∃ (Mk : Fin D → Fin D → ZMod 2) (Tk : Biv D →ₗ[ZMod 2] Biv D),
        (∀ r c : Fin D, c.1 < k → Mk r c = if r = c then 1 else 0) ∧
        Matrix.det (Matrix.of Mk) = 1 ∧
        (∀ β, contractBiv2 M β + contractBiv2 Mk (Tk β) ∈ PolyLt D (D - 2)) ∧
        (∀ β₁ β₂, contractBiv4 M β₁ β₂ + contractBiv4 Mk (Tk β₁) (Tk β₂) ∈ PolyLt D (D - 4)) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨M, LinearMap.id, fun _ _ hc => by omega, hdet, ?_, ?_⟩
        · intro β
          have hz : contractBiv2 M β + contractBiv2 M β = 0 := by funext x; simp [z2_add_self]
          rw [LinearMap.id_apply, hz]; exact Submodule.zero_mem _
        · intro β₁ β₂
          have hz : contractBiv4 M β₁ β₂ + contractBiv4 M β₁ β₂ = 0 := by funext x; simp [z2_add_self]
          rw [LinearMap.id_apply, LinearMap.id_apply, hz]; exact Submodule.zero_mem _
    | succ k ih =>
        intro hk
        obtain ⟨Mk, Tk, hcols, hdet_k, hb2_k, hb4_k⟩ := ih (by omega)
        let ck : Fin D := ⟨k, hk⟩
        -- Some row r₀ ≥ k MUST have Mk r₀ ck = 1 (otherwise column ck lies in span of columns < k, det = 0)!
        have hpivot : ∃ r₀ : Fin D, k ≤ r₀.1 ∧ Mk r₀ ck = 1 := by
          by_contra hno; push Not at hno
          have h0_below : ∀ r : Fin D, k ≤ r.1 → Mk r ck = 0 := fun r hr => by
            rcases z2_eq_zero_or_one (Mk r ck) with h | h
            · exact h
            · exact absurd h (hno r hr)
          -- Then column ck = ∑ j, (if j < k then Mk j ck else 0) • col_j(Mk), so det Mk = 0!
          let A : Matrix (Fin D) (Fin D) (ZMod 2) := Matrix.of Mk
          let coeff : Fin D → ZMod 2 := fun j => if j.1 < k then Mk j ck else 0
          have hcol_lin : (fun r => A r ck) = fun r => ∑ j : Fin D, coeff j • A r j := by
            funext r
            simp only [A, Matrix.of_apply, smul_eq_mul, coeff]
            by_cases hr : r.1 < k
            · rw [Finset.sum_eq_single r]
              · simp [hr, hcols r r hr]
              · intro j _ hjr
                by_cases hjlt : j.1 < k
                · simp [hjlt, hcols r j hjlt, Ne.symm hjr]
                · simp [hjlt]
              · intro h; exact absurd (Finset.mem_univ r) h
            · rw [h0_below r (by omega)]
              symm; refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hjlt : j.1 < k
              · have hne : r ≠ j := fun h => hr (h ▸ hjlt)
                simp [hjlt, hcols r j hjlt, hne]
              · simp [hjlt]
          have hA_eq : A = A.updateCol ck (fun r => A r ck) := by
            ext r c; by_cases hc : c = ck <;> simp [hc]
          have hdet0 : A.det = 0 := by
            conv_lhs => rw [hA_eq, hcol_lin]
            rw [Matrix.det_updateCol_sum]
            have hck : coeff ck = 0 := by simp [coeff, ck]
            rw [hck, zero_smul]
          exact zero_ne_one (hdet0.symm.trans hdet_k)
        obtain ⟨r₀, hr₀_ge, hr₀_val⟩ := hpivot
        -- Step 1: swap row r₀ and row ck!
        let Ms := rowSwap Mk r₀ ck
        let Ts : Biv D →ₗ[ZMod 2] Biv D := (bivRowSwap_linear r₀ ck).comp Tk
        have hMs_cols : ∀ r c : Fin D, c.1 < k → Ms r c = if r = c then 1 else 0 := fun r c hc => by
          simp only [Ms, rowSwap, hcols _ c hc]
          have hcr0 : c ≠ r₀ := fun h => by have := congrArg Fin.val h; omega
          have hcck : c ≠ ck := fun h => by have := congrArg Fin.val h; simp [ck] at this; omega
          have hiff : Equiv.swap r₀ ck r = c ↔ r = c := by
            constructor
            · intro h; have := congrArg (Equiv.swap r₀ ck) h
              simpa [Equiv.swap_apply_of_ne_of_ne hcr0 hcck] using this
            · intro h; rw [h, Equiv.swap_apply_of_ne_of_ne hcr0 hcck]
          simp [hiff]
        have hMs_piv : Ms ck ck = 1 := by simp [Ms, rowSwap, hr₀_val]
        -- Step 2: row-reduce column ck using row ck!
        let c_red : Fin D → ZMod 2 := fun r => if r = ck then 0 else Ms r ck
        have hc0 : c_red ck = 0 := by simp [c_red]
        obtain ⟨T_red, _, hred_prod, hred_b2, hred_b4⟩ := exists_rowReduce_biv Ms ck c_red hc0
        let M_next : Fin D → Fin D → ZMod 2 := fun r j => Ms r j + c_red r * Ms ck j
        let T_next : Biv D →ₗ[ZMod 2] Biv D := T_red.comp Ts
        refine ⟨M_next, T_next, ?_, ?_, ?_, ?_⟩
        · intro r c hc
          by_cases hlt : c.1 < k
          · have hck_c : Ms ck c = 0 := by
              rw [hMs_cols ck c hlt]
              have hne : ck ≠ c := fun h => by have := congrArg Fin.val h; simp [ck] at this; omega
              simp [hne]
            simp only [M_next, hck_c, mul_zero, add_zero, hMs_cols r c hlt]
          · have hce : c = ck := Fin.ext (by simp [ck]; omega)
            rw [hce]
            dsimp only [M_next, c_red]
            by_cases hr : r = ck
            · simp [hr, hMs_piv]
            · simp [hr, hMs_piv, z2_add_self]
        · -- Determinant stays 1 because linProd M_next + linProd Ms ∈ PolyLt D D = PolyLe D (D - 1)!
          have hface : faceSum (zeroFace Finset.univ) (linProd M_next) =
              faceSum (zeroFace Finset.univ) (linProd Ms) := by
            have h0 : faceSum (zeroFace Finset.univ) (linProd Ms + linProd M_next) = 0 := by
              cases D with
              | zero => exact absurd hk (by omega)
              | succ D' =>
                  exact faceSum_eq_zero_of_mem_polyLe (zeroFace Finset.univ) hred_prod
                    (by simp [zeroFace, CoordFace.dim])
            rw [faceSum_add] at h0
            have h := congrArg (· + faceSum (zeroFace Finset.univ) (linProd Ms)) h0
            simp only [zero_add] at h
            rw [add_comm (faceSum (zeroFace Finset.univ) (linProd Ms)), add_assoc, z2_add_self, add_zero] at h
            exact h
          let eU : Fin D ≃ (zeroFace (Finset.univ : Finset (Fin D))).free :=
            { toFun := fun i => ⟨i, Finset.mem_univ i⟩
              invFun := fun y => y.1
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          have h1 := faceSum_linProd_eq_det M_next (zeroFace Finset.univ) eU
          have h3 := faceSum_linProd_eq_det Mk (zeroFace Finset.univ) eU
          rw [linProd_rowSwap] at hface
          calc Matrix.det (Matrix.of M_next) = faceSum (zeroFace Finset.univ) (linProd M_next) := h1.symm
            _ = faceSum (zeroFace Finset.univ) (linProd Mk) := hface
            _ = Matrix.det (Matrix.of Mk) := h3
            _ = 1 := hdet_k
        · intro β
          change contractBiv2 M β + contractBiv2 M_next (T_red (bivRowSwap r₀ ck (Tk β))) ∈ PolyLt D (D - 2)
          have htri : contractBiv2 M β + contractBiv2 M_next (T_red (bivRowSwap r₀ ck (Tk β))) =
              (contractBiv2 M β + contractBiv2 Mk (Tk β)) +
              (contractBiv2 Ms (bivRowSwap r₀ ck (Tk β)) + contractBiv2 M_next (T_red (bivRowSwap r₀ ck (Tk β)))) := by
            rw [contractBiv2_rowSwap Mk r₀ ck (Tk β)]
            funext x; simp only [Pi.add_apply]; rw [add_assoc, ← add_assoc (contractBiv2 Mk (Tk β) x), z2_add_self, zero_add]
          rw [htri]; exact Submodule.add_mem _ (hb2_k β) (hred_b2 (bivRowSwap r₀ ck (Tk β)))
        · intro β₁ β₂
          change contractBiv4 M β₁ β₂ +
            contractBiv4 M_next (T_red (bivRowSwap r₀ ck (Tk β₁))) (T_red (bivRowSwap r₀ ck (Tk β₂))) ∈ PolyLt D (D - 4)
          have htri : contractBiv4 M β₁ β₂ +
                contractBiv4 M_next (T_red (bivRowSwap r₀ ck (Tk β₁))) (T_red (bivRowSwap r₀ ck (Tk β₂))) =
              (contractBiv4 M β₁ β₂ + contractBiv4 Mk (Tk β₁) (Tk β₂)) +
              (contractBiv4 Ms (bivRowSwap r₀ ck (Tk β₁)) (bivRowSwap r₀ ck (Tk β₂)) +
                contractBiv4 M_next (T_red (bivRowSwap r₀ ck (Tk β₁))) (T_red (bivRowSwap r₀ ck (Tk β₂)))) := by
            rw [contractBiv4_rowSwap Mk r₀ ck (Tk β₁) (Tk β₂)]
            funext x; simp only [Pi.add_apply]
            rw [add_assoc, ← add_assoc (contractBiv4 Mk (Tk β₁) (Tk β₂) x), z2_add_self, zero_add]
          rw [htri]; exact Submodule.add_mem _ (hb4_k β₁ β₂) (hred_b4 (bivRowSwap r₀ ck (Tk β₁)) (bivRowSwap r₀ ck (Tk β₂)))
  obtain ⟨MD, TD, hcols, _, hb2, hb4⟩ := hstep D (le_refl D)
  have hMD : MD = idMat D := by funext r c; exact hcols r c c.isLt
  rw [hMD] at hb2 hb4
  exact ⟨TD, hb2, hb4⟩

/-- Extract `β a b` (`a < b`) directly from `contractBiv2 (idMat D) β` by taking `faceSum` on `(univ.erase a).erase b`! -/
lemma faceSum_contractBiv2_idMat {D : ℕ} (β : Biv D) {a b : Fin D} (hab : a < b) :
    faceSum (zeroFace ((Finset.univ.erase a).erase b)) (contractBiv2 (idMat D) β) = β a b := by
  unfold contractBiv2
  rw [faceSum_sum]
  rw [Finset.sum_eq_single (a, b)]
  · rw [faceSum_smul, linProdOn_idMat, faceSum_zeroFace_monom_self, mul_one]
  · intro p hp hne
    rw [faceSum_smul, linProdOn_idMat]
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hnot_sub : ¬ ((Finset.univ.erase a).erase b ⊆ (Finset.univ.erase p.1).erase p.2) := by
      intro hsub
      have hcard_eq : ((Finset.univ.erase a).erase b).card = ((Finset.univ.erase p.1).erase p.2).card := by
        rw [card_erase2 (ne_of_lt hab), card_erase2 (ne_of_lt hlt)]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have ha_not : a ∉ (Finset.univ.erase p.1).erase p.2 := heq ▸ by simp
      have hb_not : b ∉ (Finset.univ.erase p.1).erase p.2 := heq ▸ by simp
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at ha_not hb_not
      by_cases hap2 : a = p.2
      · have hbp1 : b ≠ p.1 := fun h => lt_asymm (hap2 ▸ hab) (h ▸ hlt)
        have hbp2 : b = p.2 := by by_contra h; exact hbp1 (hb_not h)
        exact ne_of_lt hab (hap2.trans hbp2.symm)
      · have hap1 : a = p.1 := ha_not hap2
        by_cases hbp2 : b = p.2
        · exact hne (Prod.ext hap1.symm hbp2.symm)
        · exact ne_of_lt hab (hap1.trans (hb_not hbp2).symm)
    rw [faceSum_zeroFace_monom_eq_zero_of_not_subset _ _ hnot_sub, mul_zero]
  · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩ : (a, b) ∈ upperPairs D) h

/-- Basis bivector supported on a single pair `(a, b)` with `a < b`. -/
def singleBiv {D : ℕ} (a b : Fin D) : Biv D :=
  fun x y => if x = a ∧ y = b then 1 else 0

lemma biv_eq_singleBiv_of_contractBiv2_idMat {D : ℕ} (hD : 3 ≤ D) (β : Biv D)
    {a b : Fin D} (hab : a < b)
    (hmem : monom ((Finset.univ.erase a).erase b) + contractBiv2 (idMat D) β ∈ PolyLt D (D - 2)) :
    ∀ x y : Fin D, x < y → β x y = singleBiv a b x y := by
  intro x y hxy
  have hface0 : faceSum (zeroFace ((Finset.univ.erase x).erase y))
      (monom ((Finset.univ.erase a).erase b) + contractBiv2 (idMat D) β) = 0 := by
    have hlt_eq : D - 2 = (D - 3) + 1 := by omega
    rw [hlt_eq, mem_polyLt_succ_iff] at hmem
    refine faceSum_eq_zero_of_mem_polyLe _ hmem ?_
    simp only [zeroFace, CoordFace.dim, card_erase2 (ne_of_lt hxy)]; omega
  rw [faceSum_add, faceSum_contractBiv2_idMat β hxy] at hface0
  have heq : β x y = faceSum (zeroFace ((Finset.univ.erase x).erase y)) (monom ((Finset.univ.erase a).erase b)) := by
    have h := congrArg (· + β x y) hface0
    simp only [zero_add, add_assoc, z2_add_self, add_zero] at h
    exact h.symm
  rw [heq]
  by_cases hxy_ab : x = a ∧ y = b
  · rcases hxy_ab with ⟨rfl, rfl⟩
    rw [faceSum_zeroFace_monom_self]
    simp [singleBiv]
  · simp only [singleBiv, hxy_ab, ↓reduceIte]
    refine faceSum_zeroFace_monom_eq_zero_of_not_subset _ _ ?_
    intro hsub
    have hcard_eq : ((Finset.univ.erase x).erase y).card = ((Finset.univ.erase a).erase b).card := by
      rw [card_erase2 (ne_of_lt hxy), card_erase2 (ne_of_lt hab)]
    have hset := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hx_not : x ∉ (Finset.univ.erase a).erase b := hset ▸ by simp
    have hy_not : y ∉ (Finset.univ.erase a).erase b := hset ▸ by simp
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hx_not hy_not
    by_cases hxb : x = b
    · have hya : y ≠ a := fun h => lt_asymm (hxb ▸ hxy) (h ▸ hab)
      have hyb : y = b := by by_contra h; exact hya (hy_not h)
      exact ne_of_lt hxy (hxb.trans hyb.symm)
    · have hxa : x = a := hx_not hxb
      by_cases hyb : y = b
      · exact hxy_ab ⟨hxa, hyb⟩
      · exact ne_of_lt hxy (hxa.trans (hy_not hyb).symm)

end BivectorExtraction

/-! ## Section 2.2: Flagship 2 — `pureBladeTarget D` (`∀ D ≥ 4`, `N = D + 2`, EXACT `MC = B₂ NL = D`) -/

section PureBladeTarget

/-- Explicit single-output pure-`D`-blade target on `N = D + 2` variables (`D ≥ 4`):
    `f_D(x_0,…,x_{D-1}, y_0, y_1) = x_0⋯x_{D-1} ⊕ y_0·x_2⋯x_{D-1} ⊕ y_1·x_0 x_1 x_4⋯x_{D-1}`. -/
def pureBladeTarget (D : ℕ) (hD : 4 ≤ D) (x : Fin (D + 2) → Bool) : Fin 1 → Bool :=
  fun _ =>
    z2ToBool
      (monom (embedFinset (K := 2) Finset.univ) x +
       monom (insert (Fin.natAdd D 0) (embedFinset (K := 2) ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩))) x +
       monom (insert (Fin.natAdd D 1) (embedFinset (K := 2) ((Finset.univ.erase ⟨2, by omega⟩).erase ⟨3, by omega⟩))) x)

lemma pureBladeTarget_z2 (D : ℕ) (hD : 4 ≤ D) :
    (fun x => boolToZ2 (pureBladeTarget D hD x 0)) =
      monom (embedFinset (K := 2) Finset.univ) +
      monom (insert (Fin.natAdd D 0) (embedFinset (K := 2) ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩))) +
      monom (insert (Fin.natAdd D 1) (embedFinset (K := 2) ((Finset.univ.erase ⟨2, by omega⟩).erase ⟨3, by omega⟩))) := by
  funext x
  simp only [pureBladeTarget, boolToZ2_z2ToBool, Pi.add_apply]

/-- **FLAGSHIP 2A (Pure-`D`-Blade Single-Output Lower Bound, `MCCircuit`):**
    For EVERY `D ≥ 4`, EVERY unrestricted `MCCircuit` computing `pureBladeTarget D hD`
    (whose top degree-`D` form is a SINGLE pure `D`-blade `x_0⋯x_{D-1}`) requires **`MC ≥ D`**! -/
theorem pureBladeTarget_mc_ge (D : ℕ) (hD : 4 ≤ D) (C : MCCircuit (D + 2) 1)
    (hC : C.computes (pureBladeTarget D hD)) :
    D ≤ C.mcSize := by
  by_contra hlt; push Not at hlt
  have hsize : C.mcSize ≤ D - 1 := by omega
  let H : F2Fun (D + 2) := fun x => boolToZ2 (C.eval x 0)
  let S₀ : Finset (Fin (D + 2)) := embedFinset (K := 2) Finset.univ
  let S_a : Finset (Fin (D + 2)) := insert (Fin.natAdd D 0)
    (embedFinset (K := 2) ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩))
  let S_b : Finset (Fin (D + 2)) := insert (Fin.natAdd D 1)
    (embedFinset (K := 2) ((Finset.univ.erase ⟨2, by omega⟩).erase ⟨3, by omega⟩))
  have hH_eq : H = monom S₀ + monom S_a + monom S_b := by
    have h1 : H = fun x => boolToZ2 (pureBladeTarget D hD x 0) :=
      funext fun x => congrArg boolToZ2 (congrFun (hC x) 0)
    rw [h1]; exact pureBladeTarget_z2 D hD
  have hS₀_card : S₀.card = D := by
    simp only [S₀, embedFinset]
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective D 2), Finset.card_univ, Fintype.card_fin]
  have hSa_card : S_a.card = D - 1 := by
    have hnot : Fin.natAdd D 0 ∉ embedFinset (K := 2) ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨1, by omega⟩) := by
      simp only [embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
      have := congrArg Fin.val he; simp at this; omega
    simp only [S_a]
    rw [Finset.card_insert_of_notMem hnot]
    simp only [embedFinset]
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective D 2),
        card_erase2 (by intro h; have := congrArg Fin.val h; simp at this)]; omega
  have hSb_card : S_b.card = D - 1 := by
    have hnot : Fin.natAdd D 1 ∉ embedFinset (K := 2) ((Finset.univ.erase (⟨2, by omega⟩ : Fin D)).erase ⟨3, by omega⟩) := by
      simp only [embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
      have := congrArg Fin.val he; simp at this; omega
    simp only [S_b]
    rw [Finset.card_insert_of_notMem hnot]
    simp only [embedFinset]
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective D 2),
        card_erase2 (by intro h; have := congrArg Fin.val h; simp at this)]; omega
  -- Face sums on all D-element subsets: 1 on S₀, 0 on all S ≠ S₀!
  have hface0 : faceSum (zeroFace S₀) H = 1 := by
    rw [hH_eq, faceSum_add, faceSum_add, faceSum_zeroFace_monom_self S₀,
        faceSum_monom_eq_zero (zeroFace S₀) S_a (by simp [zeroFace, CoordFace.dim, hS₀_card, hSa_card]; omega),
        faceSum_monom_eq_zero (zeroFace S₀) S_b (by simp [zeroFace, CoordFace.dim, hS₀_card, hSb_card]; omega),
        add_zero, add_zero]
  have hface_other : ∀ S : Finset (Fin (D + 2)), S.card = D → S ≠ S₀ → faceSum (zeroFace S) H = 0 := by
    intro S hSc hne
    rw [hH_eq, faceSum_add, faceSum_add,
        faceSum_monom_eq_zero (zeroFace S) S_a (by simp [zeroFace, CoordFace.dim, hSc, hSa_card]; omega),
        faceSum_monom_eq_zero (zeroFace S) S_b (by simp [zeroFace, CoordFace.dim, hSc, hSb_card]; omega),
        add_zero, add_zero]
    refine faceSum_monom_eq_zero_of_not_subset (zeroFace S) S₀ ?_
    intro hsub; exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hS₀_card, hSc]))
  -- Hence H ∉ PolyLe (D + 2) (D - 1)!
  have hdeg : H ∉ PolyLe (D + 2) (D - 1) := by
    intro hle
    have h0 := faceSum_eq_zero_of_mem_polyLe (zeroFace S₀) hle (by simp [zeroFace, CoordFace.dim, hS₀_card]; omega)
    exact zero_ne_one (h0.symm.trans hface0)
  -- Invoke the Master Mixed-Difference & Bivector-Contraction Theorem!
  obtain ⟨L, β, hL_top, hL_d1, hL_d2, _⟩ := mcCircuit_mixed_diff_bivector (by omega : 1 ≤ D) C hsize hdeg
  obtain ⟨hdet, hann_extra⟩ := annihilates_extra_and_det_one (by omega : 1 ≤ D) H L hL_top hface0 hface_other
  have hu0 : Annihilates L (unitDir (Fin.natAdd D 0)) := hann_extra 0
  have hu1 : Annihilates L (unitDir (Fin.natAdd D 1)) := hann_extra 1
  -- Compute boolDiff (unitDir (natAdd D 0)) H, boolDiff (unitDir (natAdd D 1)) H, and double boolDiff!
  have hj0_not_S₀ : Fin.natAdd D 0 ∉ S₀ := by
    simp only [S₀, embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
    have := congrArg Fin.val he; simp at this; omega
  have hj1_not_S₀ : Fin.natAdd D 1 ∉ S₀ := by
    simp only [S₀, embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
    have := congrArg Fin.val he; simp at this; omega
  have hj0_not_Sb : Fin.natAdd D 0 ∉ S_b := by
    simp only [S_b, embedFinset, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨by intro h; have := congrArg Fin.val h; simp at this, fun a _ he => by have := congrArg Fin.val he; simp at this; omega⟩
  have hj1_not_Sa : Fin.natAdd D 1 ∉ S_a := by
    simp only [S_a, embedFinset, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨by intro h; have := congrArg Fin.val h; simp at this, fun a _ he => by have := congrArg Fin.val he; simp at this; omega⟩
  have hnot0_emb : Fin.natAdd D 0 ∉ embedFinset (K := 2) ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨1, by omega⟩) := by
    simp only [embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
    have := congrArg Fin.val he; simp at this; omega
  have hnot1_emb : Fin.natAdd D 1 ∉ embedFinset (K := 2) ((Finset.univ.erase (⟨2, by omega⟩ : Fin D)).erase ⟨3, by omega⟩) := by
    simp only [embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
    have := congrArg Fin.val he; simp at this; omega
  have hd0 : boolDiff (unitDir (Fin.natAdd D 0)) H =
      monom (embedFinset (K := 2) ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩)) := by
    rw [hH_eq, boolDiff_add, boolDiff_add, boolDiff_unitDir_monom, boolDiff_unitDir_monom, boolDiff_unitDir_monom]
    simp only [hj0_not_S₀, hj0_not_Sb, S_a, Finset.mem_insert_self, ↓reduceIte, zero_add, add_zero,
      Finset.erase_insert hnot0_emb]
  have hd1 : boolDiff (unitDir (Fin.natAdd D 1)) H =
      monom (embedFinset (K := 2) ((Finset.univ.erase ⟨2, by omega⟩).erase ⟨3, by omega⟩)) := by
    rw [hH_eq, boolDiff_add, boolDiff_add, boolDiff_unitDir_monom, boolDiff_unitDir_monom, boolDiff_unitDir_monom]
    simp only [hj1_not_S₀, hj1_not_Sa, S_b, Finset.mem_insert_self, ↓reduceIte, zero_add,
      Finset.erase_insert hnot1_emb]
  have hd01 : boolDiff (unitDir (Fin.natAdd D 0)) (boolDiff (unitDir (Fin.natAdd D 1)) H) = 0 := by
    rw [hd1, boolDiff_unitDir_monom]
    have hnot : Fin.natAdd D 0 ∉ embedFinset (K := 2) ((Finset.univ.erase (⟨2, by omega⟩ : Fin D)).erase ⟨3, by omega⟩) := by
      simp only [embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
      have := congrArg Fin.val he; simp at this; omega
    simp [hnot]
  -- Restrict all 3 congruences to the first D variables and reduce L|_{first D} to idMat D!
  let L0 : Fin D → Fin D → ZMod 2 := fun r c => L r (Fin.castAdd 2 c)
  obtain ⟨T, hT2, hT4⟩ := exists_biv_to_identity L0 hdet
  have hrestr_emb : ∀ s : Finset (Fin D), restrictFirst (K := 2) (monom (embedFinset (K := 2) s)) = monom s := fun s => by
    funext x; simp only [restrictFirst, monom, embedFinset]
    rw [Finset.prod_image (fun a _ b _ h => Fin.castAdd_injective D 2 h)]
    exact Finset.prod_congr rfl fun i _ => by simp [Fin.addCases_left]
  let β0 := T (β (unitDir (Fin.natAdd D 0)))
  let β1 := T (β (unitDir (Fin.natAdd D 1)))
  have hβ0_mem : monom ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩) + contractBiv2 (idMat D) β0 ∈ PolyLt D (D - 2) := by
    have h1 := restrictFirst_mem_polyLt (hL_d1 (unitDir (Fin.natAdd D 0)) hu0)
    rw [hd0, restrictFirst_add, hrestr_emb, restrictFirst_contractBiv2] at h1
    have h2 := hT2 (β (unitDir (Fin.natAdd D 0)))
    have htri : monom ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨1, by omega⟩) + contractBiv2 (idMat D) β0 =
        (monom ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩) + contractBiv2 L0 (β (unitDir (Fin.natAdd D 0)))) +
        (contractBiv2 L0 (β (unitDir (Fin.natAdd D 0))) + contractBiv2 (idMat D) β0) := by
      funext x; simp only [Pi.add_apply]
      rw [add_assoc, ← add_assoc (contractBiv2 L0 (β (unitDir (Fin.natAdd D 0))) x), z2_add_self, zero_add]
    rw [htri]; exact Submodule.add_mem _ h1 h2
  have hβ1_mem : monom ((Finset.univ.erase ⟨2, by omega⟩).erase ⟨3, by omega⟩) + contractBiv2 (idMat D) β1 ∈ PolyLt D (D - 2) := by
    have h1 := restrictFirst_mem_polyLt (hL_d1 (unitDir (Fin.natAdd D 1)) hu1)
    rw [hd1, restrictFirst_add, hrestr_emb, restrictFirst_contractBiv2] at h1
    have h2 := hT2 (β (unitDir (Fin.natAdd D 1)))
    have htri : monom ((Finset.univ.erase (⟨2, by omega⟩ : Fin D)).erase ⟨3, by omega⟩) + contractBiv2 (idMat D) β1 =
        (monom ((Finset.univ.erase ⟨2, by omega⟩).erase ⟨3, by omega⟩) + contractBiv2 L0 (β (unitDir (Fin.natAdd D 1)))) +
        (contractBiv2 L0 (β (unitDir (Fin.natAdd D 1))) + contractBiv2 (idMat D) β1) := by
      funext x; simp only [Pi.add_apply]
      rw [add_assoc, ← add_assoc (contractBiv2 L0 (β (unitDir (Fin.natAdd D 1))) x), z2_add_self, zero_add]
    rw [htri]; exact Submodule.add_mem _ h1 h2
  have hβ0_eq := biv_eq_singleBiv_of_contractBiv2_idMat (by omega) β0 (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin D) < ⟨1, by omega⟩) hβ0_mem
  have hβ1_eq := biv_eq_singleBiv_of_contractBiv2_idMat (by omega) β1 (Fin.mk_lt_mk.mpr (by omega) : (⟨2, by omega⟩ : Fin D) < ⟨3, by omega⟩) hβ1_mem
  -- Therefore contractBiv4 (idMat D) β0 β1 = monom ((((univ.erase 0).erase 1).erase 2).erase 3),
  -- contradicting contractBiv4 (idMat D) β0 β1 ∈ PolyLt D (D - 4)!
  have hcb4_mem : contractBiv4 (idMat D) β0 β1 ∈ PolyLt D (D - 4) := by
    have h1 := restrictFirst_mem_polyLt (hL_d2 (unitDir (Fin.natAdd D 0)) (unitDir (Fin.natAdd D 1)) hu0 hu1)
    rw [hd01, zero_add, restrictFirst_contractBiv4] at h1
    have h2 := hT4 (β (unitDir (Fin.natAdd D 0))) (β (unitDir (Fin.natAdd D 1)))
    have htri : contractBiv4 (idMat D) β0 β1 =
        contractBiv4 L0 (β (unitDir (Fin.natAdd D 0))) (β (unitDir (Fin.natAdd D 1))) +
        (contractBiv4 L0 (β (unitDir (Fin.natAdd D 0))) (β (unitDir (Fin.natAdd D 1))) +
          contractBiv4 (idMat D) β0 β1) := by
      funext x; simp only [Pi.add_apply, ← add_assoc, z2_add_self, zero_add]
    rw [htri]; exact Submodule.add_mem _ h1 h2
  let p01 : Fin D × Fin D := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p23 : Fin D × Fin D := (⟨2, by omega⟩, ⟨3, by omega⟩)
  have hcb4_eq : contractBiv4 (idMat D) β0 β1 =
      monom ((((Finset.univ.erase p01.1).erase p01.2).erase p23.1).erase p23.2) := by
    unfold contractBiv4
    rw [Finset.sum_eq_single p01]
    · rw [Finset.sum_eq_single p23]
      · have hdj : Disjoint ({p01.1, p01.2} : Finset (Fin D)) {p23.1, p23.2} := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> (have := congrArg Fin.val h; simp [p01, p23] at this)
        simp only [hdj, ↓reduceIte, hβ0_eq p01.1 p01.2 (by simp [p01]), hβ1_eq p23.1 p23.2 (by simp [p23])]
        simp [singleBiv, p01, p23, linProdOn_idMat]
      · intro q hq hne
        have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        rw [hβ1_eq q.1 q.2 hlt]
        have hz : singleBiv p23.1 p23.2 q.1 q.2 = 0 := by
          simp only [singleBiv]; split_ifs with h
          · exact absurd (Prod.ext h.1 h.2) hne
          · rfl
        change (if Disjoint ({p01.1, p01.2} : Finset (Fin D)) {q.1, q.2} then
          (β0 p01.1 p01.2 * singleBiv p23.1 p23.2 q.1 q.2) • _ else 0) = 0
        rw [hz]; simp
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩ : p23 ∈ upperPairs D) h
    · intro p hp hne
      refine Finset.sum_eq_zero fun q _ => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [hβ0_eq p.1 p.2 hlt]
      have hz : singleBiv p01.1 p01.2 p.1 p.2 = 0 := by
        simp only [singleBiv]; split_ifs with h
        · exact absurd (Prod.ext h.1 h.2) hne
        · rfl
      change (if Disjoint ({p.1, p.2} : Finset (Fin D)) {q.1, q.2} then
        (singleBiv p01.1 p01.2 p.1 p.2 * β1 q.1 q.2) • _ else 0) = 0
      rw [hz]; simp
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩ : p01 ∈ upperPairs D) h
  rw [hcb4_eq] at hcb4_mem
  have hS4_card : ((((Finset.univ.erase p01.1).erase p01.2).erase p23.1).erase p23.2).card = D - 4 := by
    refine card_erase4 (by intro h; have := congrArg Fin.val h; simp [p01] at this)
      (by intro h; have := congrArg Fin.val h; simp [p23] at this) ?_
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> (have := congrArg Fin.val h; simp [p01, p23] at this)
  by_cases hD4 : D = 4
  · subst hD4
    rw [Nat.sub_self, mem_polyLt_zero_iff] at hcb4_mem
    have h1 := congrFun hcb4_mem (fun _ => true)
    simp [monom] at h1
  · have hlt_eq : D - 4 = (D - 5) + 1 := by omega
    rw [hlt_eq, mem_polyLt_succ_iff] at hcb4_mem
    have h0 := faceSum_eq_zero_of_mem_polyLe
      (zeroFace ((((Finset.univ.erase p01.1).erase p01.2).erase p23.1).erase p23.2)) hcb4_mem
      (by simp [zeroFace, CoordFace.dim, hS4_card]; omega)
    rw [faceSum_zeroFace_monom_self] at h0
    exact zero_ne_one h0.symm

/-- **FLAGSHIP 2B (Full-`B₂` Transfer for `pureBladeTarget D`):**
    For EVERY `D ≥ 4`, EVERY unrestricted 16-gate `B2Circuit` computing `pureBladeTarget D hD`
    requires **`nonlinearGateCount ≥ D`**! -/
theorem pureBladeTarget_b2_nl_ge (D : ℕ) (hD : 4 ≤ D) (B : B2Circuit (D + 2) 1)
    (hB : B.computes (pureBladeTarget D hD)) :
    D ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  refine pureBladeTarget_mc_ge D hD (b2Circuit_to_mcCircuit B) fun x => ?_
  rw [b2Circuit_to_mcCircuit_eval, hB x]

/-- Helper: append `k` AND-gates multiplying a running wire by inputs `x_{start}, …, x_{start + k - 1}`. -/
private def mulTailOut {N : ℕ} (headAff : MCAffine (N + 4)) : ∀ (k : ℕ), MCAffine (N + (4 + k))
  | 0 => headAff
  | k' + 1 => mcAffVar (Fin.last (N + (4 + k')))

private def mulTailProg {N : ℕ} (base : MCProgram N 4) (start : ℕ) (headAff : MCAffine (N + 4)) :
    ∀ (k : ℕ) (_hk : start + k ≤ N), MCProgram N (4 + k)
  | 0, _ => base
  | k + 1, hk =>
      let prev := mulTailProg base start headAff k (by omega)
      let leftAff : MCAffine (N + (4 + k)) := mulTailOut headAff k
      let rightAff : MCAffine (N + (4 + k)) := mcAffVar ⟨start + k, by omega⟩
      MCProgram.snoc prev ⟨leftAff, rightAff⟩

private lemma mulTailProg_eval {N : ℕ} (base : MCProgram N 4) (start : ℕ) (headAff : MCAffine (N + 4)) :
    ∀ (k : ℕ) (hk : start + k ≤ N) (x : Fin N → Bool),
      boolToZ2 ((mulTailOut headAff k).eval ((mulTailProg base start headAff k hk).evalWires x)) =
        boolToZ2 (headAff.eval (base.evalWires x)) *
          ∏ i : Fin k, boolToZ2 (x ⟨start + i.1, by omega⟩)
  | 0, _, x => by simp [mulTailProg, mulTailOut]
  | k + 1, hk, x => by
      have ih := mulTailProg_eval base start headAff k (by omega) x
      let prev := mulTailProg base start headAff k (by omega)
      let leftAff : MCAffine (N + (4 + k)) := mulTailOut headAff k
      let rightAff : MCAffine (N + (4 + k)) := mcAffVar ⟨start + k, by omega⟩
      have hlast : (mcAffVar (Fin.last (N + (4 + k)))).eval
          ((MCProgram.snoc prev ⟨leftAff, rightAff⟩).evalWires x) =
          (leftAff.eval (prev.evalWires x) && rightAff.eval (prev.evalWires x)) := by
        apply boolToZ2_injective
        rw [mcAffine_eval_z2]
        simp only [mcAffVar, boolToZ2_false, zero_add]
        rw [Finset.sum_eq_single (Fin.last (N + (4 + k)))]
        · simp only [beq_self_eq_true, boolToZ2_true, one_mul, MCProgram.evalWires]
          exact congrArg boolToZ2 (Fin.snoc_last (α := fun _ => Bool)
            (leftAff.eval (prev.evalWires x) && rightAff.eval (prev.evalWires x)) (prev.evalWires x))
        · intro i _ hi
          simp [beq_false_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hright : rightAff.eval (prev.evalWires x) = x ⟨start + k, by omega⟩ := by
        apply boolToZ2_injective
        rw [mcAffine_eval_z2]
        simp only [rightAff, mcAffVar, boolToZ2_false, zero_add]
        rw [Finset.sum_eq_single (⟨start + k, by omega⟩ : Fin (N + (4 + k)))]
        · simp only [beq_self_eq_true, boolToZ2_true, one_mul]
          have hcast : (⟨start + k, by omega⟩ : Fin (N + (4 + k))) = Fin.castAdd (4 + k) ⟨start + k, by omega⟩ := rfl
          rw [hcast, mcProgram_input_wire]
        · intro i _ hi
          simp [beq_false_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      change boolToZ2 ((mcAffVar (Fin.last (N + (4 + k)))).eval
        ((MCProgram.snoc prev ⟨leftAff, rightAff⟩).evalWires x)) = _
      rw [hlast, boolToZ2_and, ih, hright, Fin.prod_univ_castSucc, mul_assoc]
      rfl

/-- **FLAGSHIP 2C (Exact Matching `D`-AND Upper Bound for `pureBladeTarget D`):**
    For EVERY `D ≥ 4`, there exists an explicit `D`-AND circuit computing `pureBladeTarget D hD`:
    `g_1 = x_0 x_1`, `g_2 = x_2 x_3`, `g_3 = (g_1 ⊕ y_0)(g_2 ⊕ y_1)`, `g_4 = y_0 y_1`,
    then multiply `g_3 ⊕ g_4` by `x_4, …, x_{D-1}` (`D - 4` gates, total `D` AND gates)!
    Combined with `pureBladeTarget_mc_ge`, this pins down **`MC(pureBladeTarget D) = D` EXACTLY**! -/
theorem pureBladeTarget_mc_le (D : ℕ) (hD : 4 ≤ D) :
    ∃ C : MCCircuit (D + 2) 1, C.mcSize = D ∧ C.computes (pureBladeTarget D hD) := by
  let N := D + 2
  -- Gate 0: g₀ = x₀ x₁ (wire N)
  let g0 : MCGate N := ⟨mcAffVar ⟨0, by omega⟩, mcAffVar ⟨1, by omega⟩⟩
  let P1 : MCProgram N 1 := MCProgram.snoc MCProgram.nil g0
  -- Gate 1: g₁ = x₂ x₃ (wire N + 1)
  let g1 : MCGate (N + 1) := ⟨mcAffVar ⟨2, by omega⟩, mcAffVar ⟨3, by omega⟩⟩
  let P2 : MCProgram N 2 := MCProgram.snoc P1 g1
  -- Gate 2: g₂ = (g₀ ⊕ y₀)(g₁ ⊕ y₁) (wire N + 2)
  let g2 : MCGate (N + 2) :=
    ⟨mcAffAdd (mcAffVar ⟨N, by omega⟩) (mcAffVar ⟨D, by omega⟩),
     mcAffAdd (mcAffVar ⟨N + 1, by omega⟩) (mcAffVar ⟨D + 1, by omega⟩)⟩
  let P3 : MCProgram N 3 := MCProgram.snoc P2 g2
  -- Gate 3: g₃ = y₀ y₁ (wire N + 3)
  let g3 : MCGate (N + 3) := ⟨mcAffVar ⟨D, by omega⟩, mcAffVar ⟨D + 1, by omega⟩⟩
  let P4 : MCProgram N 4 := MCProgram.snoc P3 g3
  -- Head linear combination: g₂ ⊕ g₃ (wires N + 2 and N + 3)!
  let headAff : MCAffine (N + 4) := mcAffAdd (mcAffVar ⟨N + 2, by omega⟩) (mcAffVar ⟨N + 3, by omega⟩)
  let k := D - 4
  let Pfull : MCProgram N (4 + k) := mulTailProg P4 4 headAff k (by omega)
  let outAff : MCAffine (N + (4 + k)) := mulTailOut headAff k
  refine ⟨⟨4 + k, Pfull, fun _ => outAff⟩, by dsimp only [k]; omega, fun x => funext fun _ => ?_⟩
  apply boolToZ2_injective
  have hmul := mulTailProg_eval P4 4 headAff k (by omega) x
  change boolToZ2 (outAff.eval (Pfull.evalWires x)) = boolToZ2 (pureBladeTarget D hD x 0)
  rw [hmul, congrFun (pureBladeTarget_z2 D hD) x]
  -- Evaluate headAff on P4.evalWires x!
  have heval_var : ∀ (m : ℕ) (v : Fin m → Bool) (i : Fin m),
      boolToZ2 ((mcAffVar i).eval v) = boolToZ2 (v i) := fun m v i => by
    rw [mcAffine_eval_z2]; simp only [mcAffVar, boolToZ2_false, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [beq_false_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have heval_add : ∀ (m : ℕ) (v : Fin m → Bool) (a b : MCAffine m),
      boolToZ2 ((mcAffAdd a b).eval v) = boolToZ2 (a.eval v) + boolToZ2 (b.eval v) := fun m v a b => by
    simp only [mcAffine_eval_z2, mcAffAdd, boolToZ2_xor]
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  have hP4_head : boolToZ2 (headAff.eval (P4.evalWires x)) =
      boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨1, by omega⟩) *
        boolToZ2 (x ⟨2, by omega⟩) * boolToZ2 (x ⟨3, by omega⟩) +
      boolToZ2 (x ⟨D, by omega⟩) * boolToZ2 (x ⟨2, by omega⟩) * boolToZ2 (x ⟨3, by omega⟩) +
      boolToZ2 (x ⟨D + 1, by omega⟩) * boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨1, by omega⟩) := by
    have hw_g0 : P1.evalWires x (Fin.last N) = (x ⟨0, by omega⟩ && x ⟨1, by omega⟩) := by
      apply boolToZ2_injective
      simp only [P1, MCProgram.evalWires, g0]
      rw [Fin.snoc_last (α := fun _ => Bool), boolToZ2_and, boolToZ2_and, heval_var, heval_var]; rfl
    have hw_g1 : P2.evalWires x (Fin.last (N + 1)) = (x ⟨2, by omega⟩ && x ⟨3, by omega⟩) := by
      apply boolToZ2_injective
      simp only [P2, MCProgram.evalWires, Fin.snoc_last, boolToZ2_and, g1]
      rw [heval_var, heval_var]
      have h2 : (⟨2, by omega⟩ : Fin (N + 1)) = Fin.castAdd 1 ⟨2, by omega⟩ := rfl
      have h3 : (⟨3, by omega⟩ : Fin (N + 1)) = Fin.castAdd 1 ⟨3, by omega⟩ := rfl
      rw [h2, h3, mcProgram_input_wire, mcProgram_input_wire]
    have hw_g2 : boolToZ2 (P3.evalWires x (Fin.last (N + 2))) =
        (boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨1, by omega⟩) + boolToZ2 (x ⟨D, by omega⟩)) *
        (boolToZ2 (x ⟨2, by omega⟩) * boolToZ2 (x ⟨3, by omega⟩) + boolToZ2 (x ⟨D + 1, by omega⟩)) := by
      simp only [P3, MCProgram.evalWires, Fin.snoc_last, boolToZ2_and, g2]
      rw [heval_add, heval_add, heval_var, heval_var, heval_var, heval_var]
      have hN : (⟨N, by omega⟩ : Fin (N + 2)) = (Fin.last N).castSucc := by ext; simp [Fin.last]
      have hN1 : (⟨N + 1, by omega⟩ : Fin (N + 2)) = Fin.last (N + 1) := by ext; simp [Fin.last]
      have hD0 : (⟨D, by omega⟩ : Fin (N + 2)) = Fin.castAdd 2 ⟨D, by omega⟩ := rfl
      have hD1 : (⟨D + 1, by omega⟩ : Fin (N + 2)) = Fin.castAdd 2 ⟨D + 1, by omega⟩ := rfl
      rw [hN, hN1, hD0, hD1, mcProgram_input_wire, mcProgram_input_wire, hw_g1]
      simp only [P2, MCProgram.evalWires, Fin.snoc_castSucc, hw_g0, boolToZ2_and]
    have hw_g3 : boolToZ2 (P4.evalWires x (Fin.last (N + 3))) =
        boolToZ2 (x ⟨D, by omega⟩) * boolToZ2 (x ⟨D + 1, by omega⟩) := by
      simp only [P4, MCProgram.evalWires, Fin.snoc_last, boolToZ2_and, g3]
      rw [heval_var, heval_var]
      have hD0 : (⟨D, by omega⟩ : Fin (N + 3)) = Fin.castAdd 3 ⟨D, by omega⟩ := rfl
      have hD1 : (⟨D + 1, by omega⟩ : Fin (N + 3)) = Fin.castAdd 3 ⟨D + 1, by omega⟩ := rfl
      rw [hD0, hD1, mcProgram_input_wire, mcProgram_input_wire]
    rw [heval_add, heval_var, heval_var]
    have hN2 : (⟨N + 2, by omega⟩ : Fin (N + 4)) = (Fin.last (N + 2)).castSucc := by ext; simp [Fin.last]
    have hN3 : (⟨N + 3, by omega⟩ : Fin (N + 4)) = Fin.last (N + 3) := by ext; simp [Fin.last]
    rw [hN2, hN3, hw_g3]
    simp only [P4, MCProgram.evalWires, Fin.snoc_castSucc, hw_g2]
    ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
  rw [hP4_head]
  -- Now compare with pureBladeTarget_z2 by factoring out the tail product ∏_{i=4}^{D-1} x_i!
  set T := ∏ i : Fin k, boolToZ2 (x ⟨4 + i.1, by omega⟩)
  have hT_eq : T = ∏ j ∈ Finset.univ.filter (fun j : Fin D => 4 ≤ j.1), boolToZ2 (x (Fin.castAdd 2 j)) := by
    refine Finset.prod_bij (fun (i : Fin k) _ => (⟨4 + i.1, by omega⟩ : Fin D))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      (fun j hj => ⟨⟨j.1 - 4, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; simp; omega)⟩)
      (fun i _ => rfl)
  have hS0_prod : monom (embedFinset (K := 2) Finset.univ) x =
      boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨1, by omega⟩) *
        boolToZ2 (x ⟨2, by omega⟩) * boolToZ2 (x ⟨3, by omega⟩) * T := by
    simp only [monom, embedFinset]
    rw [Finset.prod_image (fun a _ b _ h => Fin.castAdd_injective D 2 h), hT_eq]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin D => j.1 < 4)]
    have hnot_lt : Finset.univ.filter (fun j : Fin D => ¬ j.1 < 4) =
        Finset.univ.filter (fun j : Fin D => 4 ≤ j.1) := by ext j; simp
    have hlt4 : Finset.univ.filter (fun j : Fin D => j.1 < 4) =
        ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin D)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hnot_lt, hlt4, Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]
    simp only [Fin.castAdd_mk]; ring
  have hSa_prod : monom (insert (Fin.natAdd D 0)
        (embedFinset (K := 2) ((Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩))) x =
      boolToZ2 (x ⟨D, by omega⟩) * boolToZ2 (x ⟨2, by omega⟩) * boolToZ2 (x ⟨3, by omega⟩) * T := by
    have hnot0 : Fin.natAdd D 0 ∉ embedFinset (K := 2) ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨1, by omega⟩) := by
      simp only [embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
      have := congrArg Fin.val he; simp at this; omega
    simp only [monom]
    rw [Finset.prod_insert hnot0]
    simp only [embedFinset]
    rw [Finset.prod_image (fun a _ b _ h => Fin.castAdd_injective D 2 h), hT_eq]
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨1, by omega⟩)
        (fun j : Fin D => j.1 < 4)]
    have hnot_lt : ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨1, by omega⟩).filter (fun j : Fin D => ¬ j.1 < 4) =
        Finset.univ.filter (fun j : Fin D => 4 ≤ j.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, ne_eq, Fin.ext_iff]; omega
    have hlt4 : ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨1, by omega⟩).filter (fun j : Fin D => j.1 < 4) =
        ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin D)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Fin.ext_iff]; omega
    rw [hnot_lt, hlt4, Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]
    have hD0 : Fin.natAdd D 0 = (⟨D, by omega⟩ : Fin (D + 2)) := Fin.ext (by simp)
    rw [hD0]; simp only [Fin.castAdd_mk]; ring
  have hSb_prod : monom (insert (Fin.natAdd D 1)
        (embedFinset (K := 2) ((Finset.univ.erase ⟨2, by omega⟩).erase ⟨3, by omega⟩))) x =
      boolToZ2 (x ⟨D + 1, by omega⟩) * boolToZ2 (x ⟨0, by omega⟩) * boolToZ2 (x ⟨1, by omega⟩) * T := by
    have hnot1 : Fin.natAdd D 1 ∉ embedFinset (K := 2) ((Finset.univ.erase (⟨2, by omega⟩ : Fin D)).erase ⟨3, by omega⟩) := by
      simp only [embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
      have := congrArg Fin.val he; simp at this; omega
    simp only [monom]
    rw [Finset.prod_insert hnot1]
    simp only [embedFinset]
    rw [Finset.prod_image (fun a _ b _ h => Fin.castAdd_injective D 2 h), hT_eq]
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ.erase (⟨2, by omega⟩ : Fin D)).erase ⟨3, by omega⟩)
        (fun j : Fin D => j.1 < 4)]
    have hnot_lt : ((Finset.univ.erase (⟨2, by omega⟩ : Fin D)).erase ⟨3, by omega⟩).filter (fun j : Fin D => ¬ j.1 < 4) =
        Finset.univ.filter (fun j : Fin D => 4 ≤ j.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, ne_eq, Fin.ext_iff]; omega
    have hlt4 : ((Finset.univ.erase (⟨2, by omega⟩ : Fin D)).erase ⟨3, by omega⟩).filter (fun j : Fin D => j.1 < 4) =
        ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin D)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, Finset.mem_singleton, ne_eq, Fin.ext_iff]; omega
    rw [hnot_lt, hlt4, Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_singleton]
    have hD1 : Fin.natAdd D 1 = (⟨D + 1, by omega⟩ : Fin (D + 2)) := Fin.ext (by simp)
    rw [hD1]; simp only [Fin.castAdd_mk]; ring
  simp only [Pi.add_apply, hS0_prod, hSa_prod, hSb_prod]; ring

end PureBladeTarget

/-! ## Section 2.3: Flagship 3 — `bivDimTarget D` (`∀ D ≥ 3`, `N = 2D - 1`, Pure `D`-Blade & All Double Contractions Zero!) -/

section BivDimTarget

/-- Explicit single-output pure-`D`-blade target on `D + (D - 1)` variables (`D ≥ 3`):
    `g_D(x_0,…,x_{D-1}, y_0,…,y_{D-2}) = x_0⋯x_{D-1} + ∑_{j=0}^{D-2} y_j · ∏_{k ∉ {0, j+1}} x_k`.
    Notice that EVERY bivector `β_{y_j} = e_0^* ∧ e_{j+1}^*` shares index `0`, so ALL double
    contractions `β_i ∧ β_j` vanish identically — YET `dim ℬ(g_D) = D - 1 > D - 2` forces `MC, B₂ NL ≥ D`! -/
def bivDimTarget (D : ℕ) (hD : 3 ≤ D) (x : Fin (D + (D - 1)) → Bool) : Fin 1 → Bool :=
  fun _ =>
    z2ToBool
      (monom (embedFinset (K := D - 1) Finset.univ) x +
        ∑ j : Fin (D - 1),
          monom (insert (Fin.natAdd D j)
            (embedFinset (K := D - 1)
              ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨j.1 + 1, by omega⟩))) x)

lemma bivDimTarget_z2 (D : ℕ) (hD : 3 ≤ D) :
    (fun x => boolToZ2 (bivDimTarget D hD x 0)) =
      monom (embedFinset (K := D - 1) Finset.univ) +
      ∑ j : Fin (D - 1),
        monom (insert (Fin.natAdd D j)
          (embedFinset (K := D - 1)
            ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨j.1 + 1, by omega⟩))) := by
  funext x
  simp only [bivDimTarget, boolToZ2_z2ToBool, Pi.add_apply, Finset.sum_apply]

/-- **FLAGSHIP 3A (Bivector-Dimension Single-Output Lower Bound, `MCCircuit`):**
    For EVERY `D ≥ 3`, EVERY unrestricted `MCCircuit` computing `bivDimTarget D hD`
    (pure `D`-blade, ZERO double contractions!) requires **`MC ≥ D`** via `dim ℬ(H) ≤ D - 2`! -/
theorem bivDimTarget_mc_ge (D : ℕ) (hD : 3 ≤ D) (C : MCCircuit (D + (D - 1)) 1)
    (hC : C.computes (bivDimTarget D hD)) :
    D ≤ C.mcSize := by
  by_contra hlt; push Not at hlt
  have hsize : C.mcSize ≤ D - 1 := by omega
  let H : F2Fun (D + (D - 1)) := fun x => boolToZ2 (C.eval x 0)
  let S₀ : Finset (Fin (D + (D - 1))) := embedFinset (K := D - 1) Finset.univ
  let T_j (j : Fin (D - 1)) : Finset (Fin (D + (D - 1))) :=
    insert (Fin.natAdd D j)
      (embedFinset (K := D - 1) ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨j.1 + 1, by omega⟩))
  have hH_eq : H = monom S₀ + ∑ j : Fin (D - 1), monom (T_j j) := by
    have h1 : H = fun x => boolToZ2 (bivDimTarget D hD x 0) :=
      funext fun x => congrArg boolToZ2 (congrFun (hC x) 0)
    rw [h1]; exact bivDimTarget_z2 D hD
  have hS₀_card : S₀.card = D := by
    simp only [S₀, embedFinset]
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective D (D - 1)), Finset.card_univ, Fintype.card_fin]
  have hTj_card : ∀ j : Fin (D - 1), (T_j j).card = D - 1 := fun j => by
    have hnot : Fin.natAdd D j ∉ embedFinset (K := D - 1)
        ((Finset.univ.erase (⟨0, by omega⟩ : Fin D)).erase ⟨j.1 + 1, by omega⟩) := by
      simp only [embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
      have := congrArg Fin.val he; simp at this; omega
    simp only [T_j]
    rw [Finset.card_insert_of_notMem hnot]
    simp only [embedFinset]
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective D (D - 1)),
        card_erase2 (by intro h; have := congrArg Fin.val h; simp at this)]
    omega
  have hface0 : faceSum (zeroFace S₀) H = 1 := by
    rw [hH_eq, faceSum_add, faceSum_sum, faceSum_zeroFace_monom_self S₀]
    have h0 : ∑ j : Fin (D - 1), faceSum (zeroFace S₀) (monom (T_j j)) = 0 :=
      Finset.sum_eq_zero fun j _ =>
        faceSum_monom_eq_zero (zeroFace S₀) (T_j j) (by simp [zeroFace, CoordFace.dim, hS₀_card, hTj_card j]; omega)
    rw [h0, add_zero]
  have hface_other : ∀ S : Finset (Fin (D + (D - 1))), S.card = D → S ≠ S₀ → faceSum (zeroFace S) H = 0 := by
    intro S hSc hne
    rw [hH_eq, faceSum_add, faceSum_sum]
    have h0 : ∑ j : Fin (D - 1), faceSum (zeroFace S) (monom (T_j j)) = 0 :=
      Finset.sum_eq_zero fun j _ =>
        faceSum_monom_eq_zero (zeroFace S) (T_j j) (by simp [zeroFace, CoordFace.dim, hSc, hTj_card j]; omega)
    rw [h0, add_zero]
    refine faceSum_monom_eq_zero_of_not_subset (zeroFace S) S₀ ?_
    intro hsub; exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hS₀_card, hSc]))
  have hdeg : H ∉ PolyLe (D + (D - 1)) (D - 1) := by
    intro hle
    have h0 := faceSum_eq_zero_of_mem_polyLe (zeroFace S₀) hle (by simp [zeroFace, CoordFace.dim, hS₀_card]; omega)
    exact zero_ne_one (h0.symm.trans hface0)
  obtain ⟨L, β, hL_top, hL_d1, _, hL_span⟩ := mcCircuit_mixed_diff_bivector (by omega : 1 ≤ D) C hsize hdeg
  obtain ⟨hdet, hann_extra⟩ := annihilates_extra_and_det_one (by omega : 1 ≤ D) H L hL_top hface0 hface_other
  obtain ⟨S_span, hS_card, hS_mem⟩ := hL_span hD
  -- Reduce L|_{first D} to idMat D via linear map T!
  let L0 : Fin D → Fin D → ZMod 2 := fun r c => L r (Fin.castAdd (D - 1) c)
  obtain ⟨T, hT2, _⟩ := exists_biv_to_identity L0 hdet
  have hrestr_emb : ∀ s : Finset (Fin D),
      restrictFirst (K := D - 1) (monom (embedFinset (K := D - 1) s)) = monom s := fun s => by
    funext x; simp only [restrictFirst, monom, embedFinset]
    rw [Finset.prod_image (fun a _ b _ h => Fin.castAdd_injective D (D - 1) h)]
    exact Finset.prod_congr rfl fun i _ => by simp [Fin.addCases_left]
  let z0 : Fin D := ⟨0, by omega⟩
  let idxS : Fin (D - 1) → Fin D := fun j => ⟨j.1 + 1, by omega⟩
  have hz0_lt : ∀ j : Fin (D - 1), z0 < idxS j := fun j => Fin.mk_lt_mk.mpr (Nat.succ_pos j.1)
  -- For each j : Fin (D - 1), T (β (unitDir (natAdd D j))) agrees on upperPairs D with singleBiv 0 (j + 1)!
  have hTβ_val : ∀ j k : Fin (D - 1),
      T (β (unitDir (Fin.natAdd D j))) z0 (idxS k) = if j = k then 1 else 0 := by
    intro j k
    have hj_not_S₀ : Fin.natAdd D j ∉ S₀ := by
      simp only [S₀, embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
      have := congrArg Fin.val he; simp at this; omega
    have hdj : boolDiff (unitDir (Fin.natAdd D j)) H =
        monom (embedFinset (K := D - 1) ((Finset.univ.erase z0).erase (idxS j))) := by
      rw [hH_eq, boolDiff_add, boolDiff_sum, boolDiff_unitDir_monom]
      simp only [hj_not_S₀, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [boolDiff_unitDir_monom]
        have hnot : Fin.natAdd D j ∉ embedFinset (K := D - 1)
            ((Finset.univ.erase z0).erase (idxS j)) := by
          simp only [embedFinset, Finset.mem_image, not_exists, not_and]; intro a _ he
          have := congrArg Fin.val he; simp at this; omega
        simp only [T_j, z0, idxS, Finset.mem_insert_self, ↓reduceIte, Finset.erase_insert hnot]
      · intro i _ hij
        rw [boolDiff_unitDir_monom]
        have hnot : Fin.natAdd D j ∉ T_j i := by
          simp only [T_j, embedFinset, Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
          refine ⟨fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
            fun a _ he => by have := congrArg Fin.val he; simp at this; omega⟩
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h1 := restrictFirst_mem_polyLt (hL_d1 (unitDir (Fin.natAdd D j)) (hann_extra j))
    rw [hdj, restrictFirst_add, hrestr_emb, restrictFirst_contractBiv2] at h1
    have h2 := hT2 (β (unitDir (Fin.natAdd D j)))
    have hmem : monom ((Finset.univ.erase z0).erase (idxS j)) +
        contractBiv2 (idMat D) (T (β (unitDir (Fin.natAdd D j)))) ∈ PolyLt D (D - 2) := by
      have htri : monom ((Finset.univ.erase z0).erase (idxS j)) +
            contractBiv2 (idMat D) (T (β (unitDir (Fin.natAdd D j)))) =
          (monom ((Finset.univ.erase z0).erase (idxS j)) +
            contractBiv2 L0 (β (unitDir (Fin.natAdd D j)))) +
          (contractBiv2 L0 (β (unitDir (Fin.natAdd D j))) +
            contractBiv2 (idMat D) (T (β (unitDir (Fin.natAdd D j))))) := by
        funext x; simp only [Pi.add_apply]
        rw [add_assoc, ← add_assoc (contractBiv2 L0 (β (unitDir (Fin.natAdd D j))) x), z2_add_self, zero_add]
      rw [htri]; exact Submodule.add_mem _ h1 h2
    have hsb := biv_eq_singleBiv_of_contractBiv2_idMat hD (T (β (unitDir (Fin.natAdd D j)))) (hz0_lt j) hmem
    rw [hsb z0 (idxS k) (hz0_lt k)]
    simp only [singleBiv, true_and]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : idxS k ≠ idxS j := fun h =>
        hjk (Fin.ext (by have := congrArg Fin.val h; simp [idxS] at this; omega))
      simp [hjk, hne]
  -- Project Biv D → (Fin (D - 1) → ZMod 2) via π(b) k := b 0 (k + 1)!
  let π : Biv D →ₗ[ZMod 2] (Fin (D - 1) → ZMod 2) :=
    { toFun := fun b k => b z0 (idxS k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : Biv D →ₗ[ZMod 2] (Fin (D - 1) → ZMod 2) := π.comp T
  let V : Submodule (ZMod 2) (Fin (D - 1) → ZMod 2) :=
    Submodule.map φ (Submodule.span (ZMod 2) (S_span : Set (Biv D)))
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_eq : v = ∑ j : Fin (D - 1), v j • φ (β (unitDir (Fin.natAdd D j))) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ, π, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single k]
      · rw [hTβ_val k k]; simp
      · intro j _ hjk; rw [hTβ_val j k]; simp [hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hv_eq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.mem_map_of_mem (hS_mem (unitDir (Fin.natAdd D j)) (hann_extra j))
  have hfin_top : Module.finrank (ZMod 2) V = D - 1 := by
    rw [hV_top, finrank_top, Module.finrank_pi]; simp
  have hfin_le : Module.finrank (ZMod 2) V ≤ D - 2 := by
    let imgS : Finset (Fin (D - 1) → ZMod 2) := S_span.image φ
    let imgSet : Set (Fin (D - 1) → ZMod 2) := imgS
    have hV_span : V = Submodule.span (ZMod 2) imgSet := by
      simp only [V, imgSet, imgS, Submodule.map_span, Finset.coe_image]
    rw [hV_span]
    have hle1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) imgSet) ≤ imgS.card := by
      have h := finrank_span_le_card (R := ZMod 2) imgSet
      simpa [imgSet, Nat.card_coe_set_eq, Set.ncard_coe_finset] using h
    exact le_trans hle1 (le_trans Finset.card_image_le hS_card)
  omega

/-- **FLAGSHIP 3B (Full-`B₂` Transfer for `bivDimTarget D`):**
    For EVERY `D ≥ 3`, EVERY unrestricted 16-gate `B2Circuit` computing `bivDimTarget D hD`
    requires **`nonlinearGateCount ≥ D`**! -/
theorem bivDimTarget_b2_nl_ge (D : ℕ) (hD : 3 ≤ D) (B : B2Circuit (D + (D - 1)) 1)
    (hB : B.computes (bivDimTarget D hD)) :
    D ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  refine bivDimTarget_mc_ge D hD (b2Circuit_to_mcCircuit B) fun x => ?_
  rw [b2Circuit_to_mcCircuit_eval, hB x]

/-- **FLAGSHIP 3C (Exact `3`-AND Upper Bound for `bivDimTarget 3` on `5` Variables):**
    At `D = 3` (`N = 5`, `g_3(x_0, x_1, x_2, y_0, y_1) = x_0 x_1 x_2 + y_0 x_2 + y_1 x_1`),
    the explicit 3-AND circuit `g_0 = x_0 x_1`, `g_1 = (g_0 ⊕ y_0) x_2`, `g_2 = y_1 x_1`, `out = g_1 ⊕ g_2`
    computes `bivDimTarget 3`, pinning down **`MC(bivDimTarget 3) = B₂ NL(bivDimTarget 3) = 3` EXACTLY**! -/
theorem bivDimTarget3_mc_le :
    ∃ C : MCCircuit (3 + (3 - 1)) 1, C.mcSize = 3 ∧ C.computes (bivDimTarget 3 (le_refl 3)) := by
  -- Gate 0: g₀ = x₀ x₁ (wire 5)
  let g0 : MCGate 5 := ⟨mcAffVar 0, mcAffVar 1⟩
  let P1 : MCProgram 5 1 := MCProgram.snoc MCProgram.nil g0
  -- Gate 1: g₁ = (g₀ ⊕ y₀) x₂ (wire 6), where y₀ = wire 3
  let g1 : MCGate 6 := ⟨mcAffAdd (mcAffVar 5) (mcAffVar 3), mcAffVar 2⟩
  let P2 : MCProgram 5 2 := MCProgram.snoc P1 g1
  -- Gate 2: g₂ = y₁ x₁ (wire 7), where y₁ = wire 4
  let g2 : MCGate 7 := ⟨mcAffVar 4, mcAffVar 1⟩
  let P3 : MCProgram 5 3 := MCProgram.snoc P2 g2
  -- Output: g₁ ⊕ g₂ (wires 6 and 7)
  let outAff : MCAffine 8 := mcAffAdd (mcAffVar 6) (mcAffVar 7)
  refine ⟨⟨3, P3, fun _ => outAff⟩, rfl, fun x => funext fun _ => ?_⟩
  apply boolToZ2_injective
  have heval_var : ∀ (m : ℕ) (v : Fin m → Bool) (i : Fin m),
      boolToZ2 ((mcAffVar i).eval v) = boolToZ2 (v i) := fun m v i => by
    rw [mcAffine_eval_z2]; simp only [mcAffVar, boolToZ2_false, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [beq_false_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have heval_add : ∀ (m : ℕ) (v : Fin m → Bool) (a b : MCAffine m),
      boolToZ2 ((mcAffAdd a b).eval v) = boolToZ2 (a.eval v) + boolToZ2 (b.eval v) := fun m v a b => by
    simp only [mcAffine_eval_z2, mcAffAdd, boolToZ2_xor]
    simp_rw [add_mul, Finset.sum_add_distrib]; ring
  change boolToZ2 (outAff.eval (P3.evalWires x)) = boolToZ2 (bivDimTarget 3 (le_refl 3) x 0)
  rw [congrFun (bivDimTarget_z2 3 (le_refl 3)) x]
  simp only [outAff, heval_add, heval_var]
  have hw5 : boolToZ2 (P1.evalWires x 5) = boolToZ2 (x 0) * boolToZ2 (x 1) := by
    have h5 : (5 : Fin 6) = Fin.last 5 := rfl
    rw [h5]; simp only [P1, MCProgram.evalWires, Fin.snoc_last, boolToZ2_and, g0, heval_var]; rfl
  have hw6 : boolToZ2 (P2.evalWires x 6) =
      (boolToZ2 (x 0) * boolToZ2 (x 1) + boolToZ2 (x 3)) * boolToZ2 (x 2) := by
    have h6 : (6 : Fin 7) = Fin.last 6 := rfl
    rw [h6]; simp only [P2, MCProgram.evalWires, Fin.snoc_last, boolToZ2_and, g1, heval_add, heval_var]
    have h5' : (5 : Fin 6) = Fin.last 5 := rfl
    have h3' : (3 : Fin 6) = Fin.castAdd 1 3 := rfl
    have h2' : (2 : Fin 6) = Fin.castAdd 1 2 := rfl
    rw [h3', h2', mcProgram_input_wire, mcProgram_input_wire, hw5]
  have hw7 : boolToZ2 (P3.evalWires x 7) = boolToZ2 (x 4) * boolToZ2 (x 1) := by
    have h7 : (7 : Fin 8) = Fin.last 7 := rfl
    rw [h7]; simp only [P3, MCProgram.evalWires, Fin.snoc_last, boolToZ2_and, g2, heval_var]
    have h4' : (4 : Fin 7) = Fin.castAdd 2 4 := rfl
    have h1' : (1 : Fin 7) = Fin.castAdd 2 1 := rfl
    rw [h4', h1', mcProgram_input_wire, mcProgram_input_wire]
  have h6' : (6 : Fin 8) = (6 : Fin 7).castSucc := rfl
  rw [hw7, h6']
  simp only [P3, MCProgram.evalWires, Fin.snoc_castSucc, hw6]
  simp only [Pi.add_apply, Finset.sum_apply, monom, embedFinset]
  have h012 : (Finset.univ.image (Fin.castAdd 2) : Finset (Fin 5)) = {0, 1, 2} := by decide
  have h32 : insert (Fin.natAdd 3 (0 : Fin 2))
      (((Finset.univ.erase (0 : Fin 3)).erase 1).image (Fin.castAdd 2)) = ({3, 2} : Finset (Fin 5)) := by decide
  have h41 : insert (Fin.natAdd 3 (1 : Fin 2))
      (((Finset.univ.erase (0 : Fin 3)).erase 2).image (Fin.castAdd 2)) = ({4, 1} : Finset (Fin 5)) := by decide
  change (boolToZ2 (x 0) * boolToZ2 (x 1) + boolToZ2 (x 3)) * boolToZ2 (x 2) + boolToZ2 (x 4) * boolToZ2 (x 1) =
    (∏ i ∈ Finset.univ.image (Fin.castAdd 2), boolToZ2 (x i)) +
    ∑ c : Fin 2, ∏ i ∈ insert (Fin.natAdd 3 c)
      (((Finset.univ.erase (0 : Fin 3)).erase ⟨c.1 + 1, by omega⟩).image (Fin.castAdd 2)), boolToZ2 (x i)
  rw [Fin.sum_univ_two, h012]
  have h0 : insert (Fin.natAdd 3 (0 : Fin 2))
      (((Finset.univ.erase (0 : Fin 3)).erase ⟨(0 : Fin 2).1 + 1, by omega⟩).image (Fin.castAdd 2)) = ({3, 2} : Finset (Fin 5)) := h32
  have h1 : insert (Fin.natAdd 3 (1 : Fin 2))
      (((Finset.univ.erase (0 : Fin 3)).erase ⟨(1 : Fin 2).1 + 1, by omega⟩).image (Fin.castAdd 2)) = ({4, 1} : Finset (Fin 5)) := h41
  rw [h0, h1]
  simp [Finset.prod_insert, Finset.prod_singleton]
  ring

end BivDimTarget

end RhoFloor.Frontier.Track43
