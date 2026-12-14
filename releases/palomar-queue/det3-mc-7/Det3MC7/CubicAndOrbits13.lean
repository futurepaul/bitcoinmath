module

public import Det3MC7.Foundation

/-!
# General Cubic Machinery, Penultimate-Gate Kernel Dichotomy, Orbit 3 (`tr = 0`) & Orbit 1 (`a = 0`)

Proves:
- General 8-variable cubic derivative machinery, `mcSize_ge_half_of_noLinStruct`,
  6-variable `MC ≤ 3` obstruction (`mc3_6var_obstruction`), and the 5-way
  `penultimate_gate_kernel_dichotomy`.
- Shared Stage 4 utilities (`Fin 256 ↔ Vec 8`, padding, submatrix rank, symmetry transport).
- Orbit 3 lower bound `Internal.mc_det3_rk3_tr0_ge_6`: `MC(det₃|_{tr=0}) ≥ 6`.
- Orbit 1 exact lower bound `Internal.mc_det3_rk1_a0_ge_6`: `MC(det₃|_{a=0}) ≥ 6`
  (matching `mc_det3_rk1_a0_le_6` for exact `MC(det₃|_{a=0}) = 6`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Det3MC7

open scoped BigOperators Matrix

/-! ## Section 3: General Cubic Circuit & Derivative Machinery (`f2Deriv`, Prefix Kernel, `MC ≤ 3` Obstruction, Penultimate-Gate Dichotomy) -/

/-- Directional invariance `f(x + h) = f(x)` for all `x`. -/
def Invariant {n : ℕ} (f : BFun n) (h : Vec n) : Prop :=
  ∀ x : Vec n, f (x + h) = f x

/-- Semantic degree `≤ 3`: every directional derivative is quadratic. -/
def IsCubic {n : ℕ} (f : BFun n) : Prop :=
  ∀ h : Vec n, IsQuad (f2Deriv h f)

/-- Absence of nonzero linear structures: no nonzero direction has affine derivative. -/
def HasNoLinStruct {n : ℕ} (f : BFun n) : Prop :=
  ∀ h : Vec n, h ≠ 0 → ¬ IsAffine (f2Deriv h f)

lemma invariant_iff_f2Deriv_eq_zero {n : ℕ} (f : BFun n) (h : Vec n) :
    Invariant f h ↔ f2Deriv h f = 0 := by
  constructor
  · intro hi; ext x; simp only [f2Deriv, Pi.zero_apply, hi x, zmod2_add_self]
  · intro hz x
    have h0 : f (x + h) + f x = 0 := congr_fun hz x
    calc f (x + h) = f (x + h) + (f x + f x) := by rw [zmod2_add_self, add_zero]
      _ = (f (x + h) + f x) + f x := by ring
      _ = 0 + f x := by rw [h0]
      _ = f x := zero_add _

lemma f2Deriv_add {n : ℕ} (h : Vec n) (f g : BFun n) :
    f2Deriv h (f + g) = f2Deriv h f + f2Deriv h g := by
  ext x; simp only [f2Deriv, Pi.add_apply]; ring

lemma f2Deriv_smul {n : ℕ} (h : Vec n) (c : ZMod 2) (f : BFun n) :
    f2Deriv h (c • f) = c • f2Deriv h f := by
  ext x; simp only [f2Deriv, Pi.smul_apply, smul_eq_mul]; ring

lemma f2Deriv_const {n : ℕ} (h : Vec n) (c : ZMod 2) :
    f2Deriv h (fun _ : Vec n => c) = 0 := by
  ext x; simp only [f2Deriv, Pi.zero_apply, zmod2_add_self]

lemma f2Deriv_zero_dir {n : ℕ} (f : BFun n) : f2Deriv 0 f = 0 := by
  ext x; simp only [f2Deriv, add_zero, Pi.zero_apply, zmod2_add_self]

lemma f2Deriv_mul {n : ℕ} (h : Vec n) (f g : BFun n) (x : Vec n) :
    f2Deriv h (f * g) x =
      f2Deriv h f x * g x + f x * f2Deriv h g x + f2Deriv h f x * f2Deriv h g x := by
  simp only [f2Deriv, Pi.mul_apply]
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  calc f (x + h) * g (x + h) + f x * g x
      = f (x + h) * g (x + h) + f x * g x +
        2 * (f x * g x + f x * g (x + h) + f (x + h) * g x) := by rw [h2, zero_mul, add_zero]
    _ = (f (x + h) + f x) * g x + f x * (g (x + h) + g x) +
        (f (x + h) + f x) * (g (x + h) + g x) := by ring

lemma f2Deriv_comm {n : ℕ} (h₁ h₂ : Vec n) (f : BFun n) :
    f2Deriv h₁ (f2Deriv h₂ f) = f2Deriv h₂ (f2Deriv h₁ f) := by
  ext x; simp only [f2Deriv, add_assoc, add_comm h₁ h₂]; ring

lemma f2Deriv_add_dir {n : ℕ} (h₁ h₂ : Vec n) (f : BFun n) (x : Vec n) :
    f2Deriv (h₁ + h₂) f x = f2Deriv h₁ f x + f2Deriv h₂ f x + f2Deriv h₁ (f2Deriv h₂ f) x := by
  simp only [f2Deriv]
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  have hxa : x + (h₁ + h₂) = x + h₁ + h₂ := (add_assoc x h₁ h₂).symm
  rw [hxa]
  calc f (x + h₁ + h₂) + f x
      = f (x + h₁ + h₂) + f x + 2 * (f x + f (x + h₁) + f (x + h₂)) := by rw [h2, zero_mul, add_zero]
    _ = (f (x + h₁) + f x) + (f (x + h₂) + f x) +
        ((f (x + h₁ + h₂) + f (x + h₁)) + (f (x + h₂) + f x)) := by ring

lemma f2Deriv_of_isAffine {n : ℕ} {f : BFun n} (hf : IsAffine f) (h : Vec n) :
    ∃ c : ZMod 2, f2Deriv h f = fun _ => c := by
  rcases hf with ⟨c₀, u, hfu⟩
  refine ⟨dotProduct u h, ?_⟩
  ext x
  simp only [f2Deriv, hfu, dotProduct_add]
  calc c₀ + (dotProduct u x + dotProduct u h) + (c₀ + dotProduct u x)
      = (c₀ + c₀) + (dotProduct u x + dotProduct u x) + dotProduct u h := by ring
    _ = dotProduct u h := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]

lemma f2Deriv_comp_affine {n m : ℕ} (f : BFun n) (x₀ : Vec n) (A : Vec m →ₗ[ZMod 2] Vec n)
    (h x : Vec m) :
    f2Deriv h (fun y => f (x₀ + A y)) x = f2Deriv (A h) f (x₀ + A x) := by
  simp only [f2Deriv, map_add, add_assoc]

lemma isQuad_f2Deriv_isAffine {n : ℕ} {f : BFun n} (hf : IsQuad f) (h : Vec n) :
    IsAffine (f2Deriv h f) := by
  rw [isAffine_iff_isQuad_polarMat_zero]
  refine ⟨?_, ?_⟩
  · intro a b c
    have hcomm : f2Deriv a (f2Deriv b (f2Deriv c (f2Deriv h f))) =
        f2Deriv c (f2Deriv a (f2Deriv b (f2Deriv h f))) := by
      rw [f2Deriv_comm b c, f2Deriv_comm a c]
    rw [hcomm, hf a b h]; ext x; simp [f2Deriv]
  · ext i j
    simp only [polarMat, polarForm, Matrix.zero_apply]
    have := congr_fun (hf (Pi.single i 1) (Pi.single j 1) h) 0
    simpa [f2Deriv, add_comm, add_left_comm, add_assoc] using this

lemma isCubic_isQuad_second_deriv_isAffine {n : ℕ} {f : BFun n} (hf : IsCubic f) (h₁ h₂ : Vec n) :
    IsAffine (f2Deriv h₂ (f2Deriv h₁ f)) :=
  isQuad_f2Deriv_isAffine (hf h₁) h₂

lemma isCubic_add {n : ℕ} {f g : BFun n} (hf : IsCubic f) (hg : IsCubic g) :
    IsCubic (f + g) := fun h => by rw [f2Deriv_add]; exact isQuad_add (hf h) (hg h)

lemma isCubic_of_isQuad {n : ℕ} {f : BFun n} (hf : IsQuad f) : IsCubic f :=
  fun h => isQuad_of_isAffine (isQuad_f2Deriv_isAffine hf h)

lemma isCubic_comp_affine {n m : ℕ} {f : BFun n} (hf : IsCubic f)
    (x₀ : Vec n) (A : Vec m →ₗ[ZMod 2] Vec n) :
    IsCubic (fun y => f (x₀ + A y)) := by
  intro h
  have heq : f2Deriv h (fun y => f (x₀ + A y)) = fun y => f2Deriv (A h) f (x₀ + A y) :=
    funext fun y => f2Deriv_comp_affine f x₀ A h y
  rw [heq]
  exact isQuad_comp_affine x₀ A (hf (A h))

lemma invariant_add {n : ℕ} {f g : BFun n} {h : Vec n}
    (hf : Invariant f h) (hg : Invariant g h) : Invariant (f + g) h :=
  fun x => by simp only [Pi.add_apply, hf x, hg x]

lemma invariant_smul {n : ℕ} (c : ZMod 2) {f : BFun n} {h : Vec n}
    (hf : Invariant f h) : Invariant (c • f) h :=
  fun x => by simp only [Pi.smul_apply, hf x]

lemma invariant_mul {n : ℕ} {f g : BFun n} {h : Vec n}
    (hf : Invariant f h) (hg : Invariant g h) : Invariant (f * g) h :=
  fun x => by simp only [Pi.mul_apply, hf x, hg x]

lemma invariant_const {n : ℕ} (c : ZMod 2) (h : Vec n) :
    Invariant (fun _ : Vec n => c) h := fun _ => rfl

lemma invariant_add_dir {n : ℕ} {f : BFun n} {h₁ h₂ : Vec n}
    (h1 : Invariant f h₁) (h2 : Invariant f h₂) : Invariant f (h₁ + h₂) :=
  fun x => by rw [← add_assoc, h2, h1]

lemma invariant_wireSpan_deriv_const {n g : ℕ} {P : MCProgram n g} {s : ℕ} {h : Vec n}
    (hinv : ∀ t : Fin g, t.val < s → Invariant (P.gateFun t) h)
    {f : BFun n} (hf : f ∈ wireSpan P s) :
    ∃ c : ZMod 2, f2Deriv h f = fun _ => c := by
  rw [wireSpan, Submodule.mem_sup] at hf
  rcases hf with ⟨a, ha, b, hb, rfl⟩
  have hbinv : Invariant b h := by
    refine Submodule.span_induction ?_ (fun _ => rfl) (fun _ _ _ _ => invariant_add)
      (fun c _ _ => invariant_smul c) hb
    rintro _ ⟨i, hi, rfl⟩
    exact hinv i hi
  rcases f2Deriv_of_isAffine ha h with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [f2Deriv_add, hc, (invariant_iff_f2Deriv_eq_zero b h).mp hbinv, add_zero]

lemma wireSpan_mem_iff_exists_comb {n g : ℕ} (P : MCProgram n g) (s : ℕ) (f : BFun n) :
    f ∈ wireSpan P s ↔
      ∃ (a : BFun n) (c : Fin g → ZMod 2), IsAffine a ∧
        (∀ t : Fin g, s ≤ t.val → c t = 0) ∧
        f = a + ∑ t : Fin g, c t • P.gateFun t := by
  constructor
  · intro hf
    rw [wireSpan, Submodule.mem_sup] at hf
    rcases hf with ⟨a, ha, b, hb, rfl⟩
    have hb' : ∃ c : Fin g → ZMod 2, (∀ t : Fin g, s ≤ t.val → c t = 0) ∧
        b = ∑ t : Fin g, c t • P.gateFun t := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨i, hi, rfl⟩
        refine ⟨Pi.single i 1, fun t ht => ?_, ?_⟩
        · have hne : t ≠ i := fun h => by subst h; omega
          simp [hne]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro t _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · exact ⟨0, fun _ _ => rfl, by simp⟩
      · rintro x y _ _ ⟨cx, hcx, rfl⟩ ⟨cy, hcy, rfl⟩
        refine ⟨cx + cy, fun t ht => by simp [hcx t ht, hcy t ht], ?_⟩
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => by simp [add_smul]
      · rintro r x _ ⟨cx, hcx, rfl⟩
        refine ⟨r • cx, fun t ht => by simp [hcx t ht], ?_⟩
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => by simp [smul_smul]
    rcases hb' with ⟨c, hc, rfl⟩
    exact ⟨a, c, ha, hc, rfl⟩
  · rintro ⟨a, c, ha, hc, rfl⟩
    refine Submodule.add_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right ?_)
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases ht : t.val < s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
    · rw [hc t (by omega), zero_smul]; exact Submodule.zero_mem _

lemma wireSpan_mono {n g : ℕ} (P : MCProgram n g) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    wireSpan P s₁ ≤ wireSpan P s₂ := by
  refine sup_le le_sup_left ?_
  rw [Submodule.span_le]
  rintro f ⟨i, hi, rfl⟩
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, lt_of_lt_of_le hi h, rfl⟩)

lemma gateFun_mem_wireSpan_succ {n g : ℕ} (P : MCProgram n g) (t : Fin g) :
    P.gateFun t ∈ wireSpan P (t.val + 1) :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨t, Nat.lt_succ_self _, rfl⟩)

/-- **Nuclear Lemma (`aff_mul_eq_quad_rank_le_2`):**
If `ℓ` is a nonconstant affine function, `R` is an *arbitrary* Boolean function (any degree!),
and `ℓ * R` is quadratic, then `quadRank (ℓ * R) ≤ 2`! -/
theorem aff_mul_eq_quad_rank_le_2 {n : ℕ} {L R : BFun n}
    (hL : IsAffine L) (hnc : ∀ c : ZMod 2, L ≠ fun _ => c) (hQ : IsQuad (L * R)) :
    quadRank (L * R) ≤ 2 := by
  rcases hL with ⟨c₀, u, hLu⟩
  have hu : u ≠ 0 := by
    intro h0; apply hnc c₀; ext x; simp [hLu x, h0]
  have hx0 : ∃ x₀ : Vec n, L x₀ = 0 := by
    have hex : ∃ i : Fin n, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    rcases hex with ⟨i, hi⟩
    have hi1 : u i = 1 := by rcases zmod2_eq_zero_or_one (u i) with h | h; exact (hi h).elim; exact h
    by_cases hc : c₀ = 0
    · exact ⟨0, by simp [hLu, hc]⟩
    · have hc1 : c₀ = 1 := by rcases zmod2_eq_zero_or_one c₀ with h | h; exact (hc h).elim; exact h
      refine ⟨Pi.single i 1, ?_⟩
      simp [hLu, hc1, dotProduct, Pi.single_apply, hi1, zmod2_add_self]
  rcases hx0 with ⟨x₀, hx0⟩
  let φ : Vec n →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => dotProduct u v
      map_add' := fun x y => dotProduct_add u x y
      map_smul' := fun r x => by simp [dotProduct_smul] }
  -- For any v, w ∈ ker φ, polarForm (L * R) v w = 0!
  have hvanish : ∀ v w : Vec n, φ v = 0 → φ w = 0 → polarForm (L * R) v w = 0 := by
    intro v w hv hw
    rw [polarForm_eq_dotProduct_polarMat hQ, ← quad_second_diff_eq_polar hQ x₀ v w]
    have hL0 : L x₀ = 0 := hx0
    have hLv : L (x₀ + v) = 0 := by
      rw [hLu, dotProduct_add, show dotProduct u v = 0 from hv, add_zero]; exact hLu x₀ ▸ hL0
    have hLw : L (x₀ + w) = 0 := by
      rw [hLu, dotProduct_add, show dotProduct u w = 0 from hw, add_zero]; exact hLu x₀ ▸ hL0
    have hLvw : L (x₀ + v + w) = 0 := by
      rw [hLu, dotProduct_add, dotProduct_add, show dotProduct u v = 0 from hv,
          show dotProduct u w = 0 from hw, add_zero, add_zero]; exact hLu x₀ ▸ hL0
    simp only [Pi.mul_apply, hL0, hLv, hLw, hLvw, zero_mul, add_zero]
  -- Hence for every v ∈ ker φ, (polarMat (L * R)).mulVec v ∈ span {u}!
  set M := polarMat (L * R)
  have hMv_orth : ∀ v : Vec n, φ v = 0 → ∀ w : Vec n, φ w = 0 → dotProduct w (M.mulVec v) = 0 := by
    intro v hv w hw
    have h1 := polarForm_eq_dotProduct_polarMat hQ w v
    rw [hvanish w v hw hv] at h1
    exact h1.symm
  -- Any vector z orthogonal to ker φ lies in span {u} (dim ≤ 1)!
  have horth_span : ∀ z : Vec n, (∀ w : Vec n, φ w = 0 → dotProduct w z = 0) →
      z ∈ Submodule.span (ZMod 2) ({u} : Set (Vec n)) := by
    intro z hz
    -- Pick e with φ e = 1!
    have hex : ∃ e : Vec n, φ e = 1 := by
      have : ∃ i : Fin n, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
      rcases this with ⟨i, hi⟩
      have hi1 : u i = 1 := by rcases zmod2_eq_zero_or_one (u i) with h | h; exact (hi h).elim; exact h
      exact ⟨Pi.single i 1, by simp [φ, dotProduct, Pi.single_apply, hi1]⟩
    rcases hex with ⟨e, he⟩
    let c := dotProduct e z
    have hzeq : z = c • u := by
      ext j
      -- w_j = e_j + (u j) • e lies in ker φ!
      let w : Vec n := Pi.single j 1 + (u j) • e
      have hw : φ w = 0 := by
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, w, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        have h1 : dotProduct u (Pi.single j 1) = u j := by simp [dotProduct, Pi.single_apply]
        have h2 : dotProduct u e = 1 := he
        rw [h1, h2, mul_one, zmod2_add_self]
      have h0 := hz w hw
      simp only [w, add_dotProduct, smul_dotProduct, smul_eq_mul, single_dotProduct, one_mul] at h0
      simp only [Pi.smul_apply, smul_eq_mul, c]
      calc z j = z j + (u j * dotProduct e z + u j * dotProduct e z) := by rw [zmod2_add_self, add_zero]
        _ = (z j + u j * dotProduct e z) + u j * dotProduct e z := by ring
        _ = 0 + u j * dotProduct e z := by rw [h0]
        _ = dotProduct e z * u j := by rw [zero_add, mul_comm]
    rw [hzeq]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u))
  -- Now range M.mulVecLin ≤ span {u} ⊔ span {M.mulVec e}!
  have hex : ∃ e : Vec n, φ e = 1 := by
    have : ∃ i : Fin n, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    rcases this with ⟨i, hi⟩
    have hi1 : u i = 1 := by rcases zmod2_eq_zero_or_one (u i) with h | h; exact (hi h).elim; exact h
    exact ⟨Pi.single i 1, by simp [φ, dotProduct, Pi.single_apply, hi1]⟩
  rcases hex with ⟨e, he⟩
  have hle : LinearMap.range M.mulVecLin ≤
      Submodule.span (ZMod 2) ({u, M.mulVec e} : Set (Vec n)) := by
    rintro _ ⟨x, rfl⟩
    let v : Vec n := x + (φ x) • e
    have hv : φ v = 0 := by
      simp only [v, map_add, map_smul, smul_eq_mul, he, mul_one, zmod2_add_self]
    have hx : x = v + (φ x) • e := by
      ext i; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc x i = x i + (φ x * e i + φ x * e i) := by rw [zmod2_add_self, add_zero]
        _ = x i + φ x * e i + φ x * e i := by ring
    rw [Matrix.mulVecLin_apply, hx, Matrix.mulVec_add, Matrix.mulVec_smul]
    refine Submodule.add_mem _ ?_ ?_
    · have h1 := horth_span (M.mulVec v) (hMv_orth v hv)
      exact Submodule.span_mono (by intro y hy; simp_all) h1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  calc M.rank
      ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, M.mulVec e} : Set (Vec n))) :=
        Submodule.finrank_mono hle
    _ ≤ ({u, M.mulVec e} : Finset (Vec n)).card := by
        simpa [Set.toFinset_insert, Set.toFinset_singleton] using
          finrank_span_le_card (R := ZMod 2) ({u, M.mulVec e} : Set (Vec n))
    _ ≤ 2 := Finset.card_le_two

/-- Any linear combination of three pairwise wedges `u₁∧u₂, u₁∧u₃, u₂∧u₃` on 3 vectors
factors as a SINGLE wedge and hence has rank `≤ 2`! -/
lemma span3_wedge_rank_le_two {n : ℕ} (u₁ u₂ u₃ : Vec n) (c₁₂ c₁₃ c₂₃ : ZMod 2) :
    (c₁₂ • wedgeMat u₁ u₂ + c₁₃ • wedgeMat u₁ u₃ + c₂₃ • wedgeMat u₂ u₃).rank ≤ 2 := by
  have heq : ∃ p q : Vec n,
      c₁₂ • wedgeMat u₁ u₂ + c₁₃ • wedgeMat u₁ u₃ + c₂₃ • wedgeMat u₂ u₃ = wedgeMat p q := by
    rcases zmod2_eq_zero_or_one c₁₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₁₃ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂₃ with rfl | rfl
    · exact ⟨0, 0, by ext i j; simp [wedgeMat]⟩
    · exact ⟨u₂, u₃, by ext i j; simp [wedgeMat]⟩
    · exact ⟨u₁, u₃, by ext i j; simp [wedgeMat]⟩
    · exact ⟨u₁ + u₂, u₃, by ext i j; simp [wedgeMat]; ring⟩
    · exact ⟨u₁, u₂, by ext i j; simp [wedgeMat]⟩
    · exact ⟨u₁ + u₃, u₂, by ext i j; simp [wedgeMat]; ring⟩
    · exact ⟨u₁, u₂ + u₃, by ext i j; simp [wedgeMat]; ring⟩
    · refine ⟨u₁ + u₂, u₂ + u₃, ?_⟩
      ext i j; simp only [Matrix.add_apply, one_smul, wedgeMat, Pi.add_apply]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc u₁ i * u₂ j + u₂ i * u₁ j + (u₁ i * u₃ j + u₃ i * u₁ j) + (u₂ i * u₃ j + u₃ i * u₂ j)
          = u₁ i * u₂ j + u₂ i * u₁ j + (u₁ i * u₃ j + u₃ i * u₁ j) + (u₂ i * u₃ j + u₃ i * u₂ j) +
            2 * (u₂ i * u₂ j) := by rw [h2, zero_mul, add_zero]
        _ = (u₁ i + u₂ i) * (u₂ j + u₃ j) + (u₂ i + u₃ i) * (u₁ j + u₂ j) := by ring
  rcases heq with ⟨p, q, hpq⟩
  rw [hpq]
  exact wedgeMat_rank_le_two p q

/-- **2-AND Derivative Rank Bound:** Every directional derivative of a 2-AND Boolean function
is quadratic with polar rank `≤ 2`! -/
theorem mc2_deriv_rank_le_two {n : ℕ} {f : BFun n} (C : MCCircuit n 1)
    (hC : C.computes (fun _ => f)) (hsz : C.mcSize ≤ 2) (h : Vec n) :
    IsQuad (f2Deriv h f) ∧ quadRank (f2Deriv h f) ≤ 2 := by
  have hf_mem : f ∈ wireSpan C.program C.mcSize := by
    have hcomp : f = fun x => (C.outputs 0).eval (C.program.allWires x) :=
      funext fun x => (hC x 0).symm
    rw [hcomp]
    exact affine_eval_mem_wireSpan C.program (C.outputs 0)
  rw [wireSpan_mem_iff_exists_comb] at hf_mem
  rcases hf_mem with ⟨a, c, ha, _, hfeq⟩
  have h0_le : C.mcSize = 0 ∨ C.mcSize = 1 ∨ C.mcSize = 2 := by omega
  rcases h0_le with h0 | h1 | h2
  · have hfa : IsAffine f := by
      have : f = a := by rw [hfeq]; ext x; simp [h0]
      rw [this]; exact ha
    rcases f2Deriv_of_isAffine hfa h with ⟨d, hd⟩
    rw [hd]; exact ⟨isQuad_const d, by rw [(quadRank_eq_zero_iff (isQuad_const d)).mpr (isAffine_const d)]; omega⟩
  · -- 1 gate: f is quadratic, so f2Deriv h f is affine (rank 0 ≤ 2)!
    have hfq : IsQuad f := by
      rw [hfeq]
      refine isQuad_add (isQuad_of_isAffine ha) ?_
      have hg0 : ∀ t : Fin C.mcSize, IsQuad (C.program.gateFun t) := by
        intro t
        have ht0 : t.val = 0 := by omega
        have hl := gateLhs_mem_wireSpan C.program t
        have hr := gateRhs_mem_wireSpan C.program t
        rw [ht0] at hl hr
        have hwa : ∀ g ∈ wireSpan C.program 0, IsAffine g := by
          intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
          rcases hg with ⟨a', c', ha', hc', rfl⟩
          have : ∑ i : Fin C.mcSize, c' i • C.program.gateFun i = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hc' i (Nat.zero_le _), zero_smul]
          rw [this, add_zero]; exact ha'
        rw [C.program.gateFun_eq_mul t]
        exact isAffine_mul_isQuad (hwa _ hl) (hwa _ hr)
      have hsum : ∀ (s : Finset (Fin C.mcSize)), IsQuad (∑ t ∈ s, c t • C.program.gateFun t) := by
        intro s; induction s using Finset.induction with
        | empty => simp [isQuad_zero]
        | @insert t s hts ih => rw [Finset.sum_insert hts]; exact isQuad_add (isQuad_smul _ (hg0 t)) ih
      exact hsum Finset.univ
    have haff := isQuad_f2Deriv_isAffine hfq h
    exact ⟨isQuad_of_isAffine haff, by rw [quadRank_eq_zero_iff (isQuad_of_isAffine haff) |>.mpr haff]; omega⟩
  · -- 2 gates: g0 is quad (u0 * v0), g1 = (a1 g0 + l1)(b1 g0 + r1) = m1 * g0 + l1 * r1!
    let t0 : Fin C.mcSize := ⟨0, by omega⟩
    let t1 : Fin C.mcSize := ⟨1, by omega⟩
    have hwa0 : ∀ g ∈ wireSpan C.program 0, IsAffine g := by
      intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
      rcases hg with ⟨a', c', ha', hc', rfl⟩
      have : ∑ i : Fin C.mcSize, c' i • C.program.gateFun i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hc' i (Nat.zero_le _), zero_smul]
      rw [this, add_zero]; exact ha'
    have hL0 : IsAffine (C.program.gateLhs t0) := hwa0 _ (gateLhs_mem_wireSpan C.program t0)
    have hR0 : IsAffine (C.program.gateRhs t0) := hwa0 _ (gateRhs_mem_wireSpan C.program t0)
    have hg0_eq : C.program.gateFun t0 = C.program.gateLhs t0 * C.program.gateRhs t0 :=
      C.program.gateFun_eq_mul t0
    have hg0_q : IsQuad (C.program.gateFun t0) := hg0_eq ▸ isAffine_mul_isQuad hL0 hR0
    have hwa1 : ∀ g ∈ wireSpan C.program 1, ∃ (a' : BFun n) (d : ZMod 2), IsAffine a' ∧
        g = a' + d • C.program.gateFun t0 := by
      intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
      rcases hg with ⟨a', c', ha', hc', rfl⟩
      refine ⟨a', c' t0, ha', ?_⟩
      congr 1
      rw [Finset.sum_eq_single t0]
      · intro i _ hne; have hi : 1 ≤ i.val := by
          have : i.val ≠ 0 := fun h0' => hne (Fin.ext h0'); omega
        rw [hc' i hi, zero_smul]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rcases hwa1 _ (gateLhs_mem_wireSpan C.program t1) with ⟨l1, d1, hl1, hL1⟩
    rcases hwa1 _ (gateRhs_mem_wireSpan C.program t1) with ⟨r1, d2, hr1, hR1⟩
    -- Notice g1 = (l1 + d1 g0)(r1 + d2 g0) = (d1*r1 + d2*l1 + d1*d2) * g0 + l1 * r1!
    let m1 : BFun n := fun x => d1 * r1 x + d2 * l1 x + d1 * d2
    have hm1 : IsAffine m1 := by
      have h1 : IsAffine (d1 • r1) := isAffine_smul d1 hr1
      have h2' : IsAffine (d2 • l1) := isAffine_smul d2 hl1
      have h3 : IsAffine (fun _ : Vec n => d1 * d2) := isAffine_const (d1 * d2)
      have heq : m1 = d1 • r1 + d2 • l1 + (fun _ => d1 * d2) := by ext x; simp [m1]
      rw [heq]; exact isAffine_add (isAffine_add h1 h2') h3
    have hg1_eq : C.program.gateFun t1 = m1 * C.program.gateFun t0 + l1 * r1 := by
      rw [C.program.gateFun_eq_mul t1, hL1, hR1]
      ext x; simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m1]
      have hgsq : C.program.gateFun t0 x * C.program.gateFun t0 x = C.program.gateFun t0 x :=
        zmod2_mul_self _
      have hd1sq : d1 * d1 = d1 := zmod2_mul_self d1
      have hd2sq : d2 * d2 = d2 := zmod2_mul_self d2
      calc (l1 x + d1 * C.program.gateFun t0 x) * (r1 x + d2 * C.program.gateFun t0 x)
          = l1 x * r1 x + (d1 * r1 x + d2 * l1 x) * C.program.gateFun t0 x +
            (d1 * d2) * (C.program.gateFun t0 x * C.program.gateFun t0 x) := by ring
        _ = (d1 * r1 x + d2 * l1 x + d1 * d2) * C.program.gateFun t0 x + l1 x * r1 x := by
            rw [hgsq]; ring
    have hf_eq : f = a + c t0 • C.program.gateFun t0 + c t1 • C.program.gateFun t1 := by
      rw [hfeq]
      have hsum : ∑ t : Fin C.mcSize, c t • C.program.gateFun t =
          c t0 • C.program.gateFun t0 + c t1 • C.program.gateFun t1 := by
        have huniv : (Finset.univ : Finset (Fin C.mcSize)) = {t0, t1} := by
          ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hi : i.val = 0 ∨ i.val = 1 := by omega
          rcases hi with h0' | h1'
          · left; exact Fin.ext h0'
          · right; exact Fin.ext h1'
        have hne : t0 ≠ t1 := by intro heq; have := congr_arg Fin.val heq; simp [t0, t1] at this
        rw [huniv, Finset.sum_pair hne]
      rw [hsum, add_assoc]
    -- Now f = (c t1 • m1) * g0 + Q, where Q is quadratic!
    let Q : BFun n := a + c t0 • C.program.gateFun t0 + c t1 • (l1 * r1)
    have hQq : IsQuad Q :=
      isQuad_add (isQuad_add (isQuad_of_isAffine ha) (isQuad_smul _ hg0_q))
        (isQuad_smul _ (isAffine_mul_isQuad hl1 hr1))
    have hf_split : f = (c t1 • m1) * C.program.gateFun t0 + Q := by
      rw [hf_eq, hg1_eq]; ext x; simp [Q]; ring
    -- Compute f2Deriv h f = f2Deriv h ((c t1 • m1) * g0) + f2Deriv h Q!
    -- Since f2Deriv h Q is affine, polarMat (f2Deriv h f) = polarMat (f2Deriv h ((c t1 • m1) * g0))!
    -- And (c t1 • m1) * g0 = M * L0 * R0 where M, L0, R0 are all AFFINE!
    rcases isAffine_smul (c t1) hm1 with ⟨cm, um, hMu⟩
    rcases hL0 with ⟨cl, ul, hLu⟩
    rcases hR0 with ⟨cr, ur, hRu⟩
    have hderiv_eq : f2Deriv h ((c t1 • m1) * C.program.gateFun t0) =
        (fun x => (dotProduct um h) * (dotProduct ul x * dotProduct ur x) +
                  (dotProduct ul h) * (dotProduct um x * dotProduct ur x) +
                  (dotProduct ur h) * (dotProduct um x * dotProduct ul x)) +
        (fun x =>
          let a0 := cm + dotProduct um x
          let b0 := cl + dotProduct ul x
          let c0 := cr + dotProduct ur x
          let da := dotProduct um h
          let db := dotProduct ul h
          let dc := dotProduct ur h
          (da * (cl * cr + cl * dotProduct ur x + cr * dotProduct ul x) +
           db * (cm * cr + cm * dotProduct ur x + cr * dotProduct um x) +
           dc * (cm * cl + cm * dotProduct ul x + cl * dotProduct um x) +
           da * db * c0 + da * dc * b0 + db * dc * a0 + da * db * dc)) := by
      ext x
      simp only [f2Deriv, Pi.mul_apply, Pi.add_apply, hg0_eq, hMu, hLu, hRu, dotProduct_add]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (cm + (dotProduct um x + dotProduct um h)) *
            ((cl + (dotProduct ul x + dotProduct ul h)) * (cr + (dotProduct ur x + dotProduct ur h))) +
            (cm + dotProduct um x) * ((cl + dotProduct ul x) * (cr + dotProduct ur x))
          = (dotProduct um h * (dotProduct ul x * dotProduct ur x) +
             dotProduct ul h * (dotProduct um x * dotProduct ur x) +
             dotProduct ur h * (dotProduct um x * dotProduct ul x)) +
            (dotProduct um h * (cl * cr + cl * dotProduct ur x + cr * dotProduct ul x) +
             dotProduct ul h * (cm * cr + cm * dotProduct ur x + cr * dotProduct um x) +
             dotProduct ur h * (cm * cl + cm * dotProduct ul x + cl * dotProduct um x) +
             dotProduct um h * dotProduct ul h * (cr + dotProduct ur x) +
             dotProduct um h * dotProduct ur h * (cl + dotProduct ul x) +
             dotProduct ul h * dotProduct ur h * (cm + dotProduct um x) +
             dotProduct um h * dotProduct ul h * dotProduct ur h) +
            2 * ((cm + dotProduct um x) * (cl + dotProduct ul x) * (cr + dotProduct ur x)) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    -- The second part is affine!
    have hrem_aff : IsAffine (fun x : Vec n =>
        let a0 := cm + dotProduct um x
        let b0 := cl + dotProduct ul x
        let c0 := cr + dotProduct ur x
        let da := dotProduct um h
        let db := dotProduct ul h
        let dc := dotProduct ur h
        (da * (cl * cr + cl * dotProduct ur x + cr * dotProduct ul x) +
         db * (cm * cr + cm * dotProduct ur x + cr * dotProduct um x) +
         dc * (cm * cl + cm * dotProduct ul x + cl * dotProduct um x) +
         da * db * c0 + da * dc * b0 + db * dc * a0 + da * db * dc)) := by
      let da := dotProduct um h
      let db := dotProduct ul h
      let dc := dotProduct ur h
      refine ⟨da * cl * cr + db * cm * cr + dc * cm * cl + da * db * cr + da * dc * cl + db * dc * cm + da * db * dc,
              (db * cr + dc * cl + db * dc) • um + (da * cr + dc * cm + da * dc) • ul + (da * cl + db * cm + da * db) • ur,
              fun x => ?_⟩
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    let p_quad : BFun n := fun x =>
      (dotProduct um h) * (dotProduct ul x * dotProduct ur x) +
      (dotProduct ul h) * (dotProduct um x * dotProduct ur x) +
      (dotProduct ur h) * (dotProduct um x * dotProduct ul x)
    have hp_quad : IsQuad p_quad := by
      have hlin : ∀ v : Vec n, IsAffine (fun x => dotProduct v x) := fun v => ⟨0, v, fun x => by simp⟩
      exact isQuad_add (isQuad_add
        (isQuad_smul _ (isAffine_mul_isQuad (hlin ul) (hlin ur)))
        (isQuad_smul _ (isAffine_mul_isQuad (hlin um) (hlin ur))))
        (isQuad_smul _ (isAffine_mul_isQuad (hlin um) (hlin ul)))
    have htot_aff : IsAffine ((fun x : Vec n =>
        let a0 := cm + dotProduct um x
        let b0 := cl + dotProduct ul x
        let c0 := cr + dotProduct ur x
        let da := dotProduct um h
        let db := dotProduct ul h
        let dc := dotProduct ur h
        (da * (cl * cr + cl * dotProduct ur x + cr * dotProduct ul x) +
         db * (cm * cr + cm * dotProduct ur x + cr * dotProduct um x) +
         dc * (cm * cl + cm * dotProduct ul x + cl * dotProduct um x) +
         da * db * c0 + da * dc * b0 + db * dc * a0 + da * db * dc)) + f2Deriv h Q) :=
      isAffine_add hrem_aff (isQuad_f2Deriv_isAffine hQq h)
    have hfeq' : f2Deriv h f = p_quad + ((fun x : Vec n =>
        let a0 := cm + dotProduct um x
        let b0 := cl + dotProduct ul x
        let c0 := cr + dotProduct ur x
        let da := dotProduct um h
        let db := dotProduct ul h
        let dc := dotProduct ur h
        (da * (cl * cr + cl * dotProduct ur x + cr * dotProduct ul x) +
         db * (cm * cr + cm * dotProduct ur x + cr * dotProduct um x) +
         dc * (cm * cl + cm * dotProduct ul x + cl * dotProduct um x) +
         da * db * c0 + da * dc * b0 + db * dc * a0 + da * db * dc)) + f2Deriv h Q) := by
      rw [hf_split, f2Deriv_add, hderiv_eq, add_assoc]
    refine ⟨hfeq' ▸ isQuad_add hp_quad (isQuad_of_isAffine htot_aff), ?_⟩
    rw [hfeq', quadRank_add_affine _ _ htot_aff]
    have hpm : polarMat p_quad =
        (dotProduct um h) • wedgeMat ul ur +
        (dotProduct ul h) • wedgeMat um ur +
        (dotProduct ur h) • wedgeMat um ul := by
      have hm : ∀ (v₁ v₂ : Vec n), polarMat (fun x => dotProduct v₁ x * dotProduct v₂ x) = wedgeMat v₁ v₂ := by
        intro v₁ v₂
        have := polarMat_aff_mul 0 0 v₁ v₂
        simpa using this
      change polarMat ((dotProduct um h) • (fun x => dotProduct ul x * dotProduct ur x) +
        (dotProduct ul h) • (fun x => dotProduct um x * dotProduct ur x) +
        (dotProduct ur h) • (fun x => dotProduct um x * dotProduct ul x)) = _
      rw [polarMat_add, polarMat_add, polarMat_smul, polarMat_smul, polarMat_smul, hm, hm, hm]
    unfold quadRank
    rw [hpm]
    have hswap : (dotProduct um h) • wedgeMat ul ur + (dotProduct ul h) • wedgeMat um ur +
        (dotProduct ur h) • wedgeMat um ul =
        (dotProduct ur h) • wedgeMat um ul + (dotProduct ul h) • wedgeMat um ur +
        (dotProduct um h) • wedgeMat ul ur := by abel
    rw [hswap]
    exact span3_wedge_rank_le_two um ul ur _ _ _

/-- Immediate corollary: if `∃ h, 4 ≤ quadRank (f2Deriv h f)`, then `3 ≤ C.mcSize`. -/
theorem mc_ge_3_of_deriv_rank_ge_4 {n : ℕ} {f : BFun n} (h : Vec n)
    (hrk : 4 ≤ quadRank (f2Deriv h f)) (C : MCCircuit n 1) (hC : C.computes (fun _ => f)) :
    3 ≤ C.mcSize := by
  by_contra hlt
  have hle : C.mcSize ≤ 2 := by omega
  have h2 := (mc2_deriv_rank_le_two C hC hle h).2
  omega

/-- **Prefix Kernel Theorem (`exists_prefix_kernel`):**
For any `MCProgram n g` and `s ≤ g`, there is a subspace `K ≤ Vec n` of codimension `≤ 2s`
(`n ≤ finrank K + 2s`) on which all prefix gates `< s` are invariant. -/
theorem exists_prefix_kernel {n g : ℕ} (P : MCProgram n g) :
    ∀ s : ℕ, s ≤ g →
      ∃ K : Submodule (ZMod 2) (Vec n),
        n ≤ Module.finrank (ZMod 2) K + 2 * s ∧
        ∀ t : Fin g, t.val < s → ∀ h ∈ K, Invariant (P.gateFun t) h := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨⊤, ?_, fun t ht => (Nat.not_lt_zero _ ht).elim⟩
    rw [finrank_top, Module.finrank_fin_fun]; omega
  | succ s ih =>
    intro hs
    rcases ih (by omega) with ⟨K, hKdim, hKinv⟩
    let ts : Fin g := ⟨s, hs⟩
    -- Express gateLhs ts and gateRhs ts as affine + linear comb of gates < s!
    have hl_mem := gateLhs_mem_wireSpan P ts
    have hr_mem := gateRhs_mem_wireSpan P ts
    rw [wireSpan_mem_iff_exists_comb] at hl_mem hr_mem
    rcases hl_mem with ⟨al, cl, ⟨cal, ul, hlu⟩, hcl, hLeq⟩
    rcases hr_mem with ⟨ar, cr, ⟨car, ur, hru⟩, hcr, hReq⟩
    let φL : K →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => dotProduct ul v.1
        map_add' := fun x y => dotProduct_add ul x.1 y.1
        map_smul' := fun r x => by simp [dotProduct_smul] }
    let φR : K →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => dotProduct ur v.1
        map_add' := fun x y => dotProduct_add ur x.1 y.1
        map_smul' := fun r x => by simp [dotProduct_smul] }
    let φ : K →ₗ[ZMod 2] (ZMod 2 × ZMod 2) := φL.prod φR
    let K' : Submodule (ZMod 2) (Vec n) := (LinearMap.ker φ).map K.subtype
    have hK'le : K' ≤ K := Submodule.map_subtype_le K (LinearMap.ker φ)
    have hfinK' : Module.finrank (ZMod 2) K' = Module.finrank (ZMod 2) (LinearMap.ker φ) :=
      Submodule.finrank_map_subtype_eq K (LinearMap.ker φ)
    have hrank_null := LinearMap.finrank_range_add_finrank_ker φ
    have hrg_le : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 2 := by
      calc Module.finrank (ZMod 2) (LinearMap.range φ)
          ≤ Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.finrank_le _
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    refine ⟨K', by rw [hfinK']; omega, fun t ht h hh => ?_⟩
    rcases Submodule.mem_map.mp hh with ⟨⟨v, hvK⟩, hvker, rfl⟩
    have hvL : dotProduct ul v = 0 := by
      have := congr_arg Prod.fst (LinearMap.mem_ker.mp hvker); exact this
    have hvR : dotProduct ur v = 0 := by
      have := congr_arg Prod.snd (LinearMap.mem_ker.mp hvker); exact this
    by_cases hlt : t.val < s
    · exact hKinv t hlt v hvK
    · have hteq : t = ts := Fin.ext (show t.val = s by omega)
      rw [hteq, P.gateFun_eq_mul ts]
      have hsum_inv : ∀ (c : Fin g → ZMod 2), (∀ i : Fin g, s ≤ i.val → c i = 0) →
          Invariant (∑ i : Fin g, c i • P.gateFun i) v := by
        intro c hc x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.val < s
        · rw [hKinv i hi v hvK x]
        · rw [hc i (by omega), zero_mul, zero_mul]
      have hLinv : Invariant (P.gateLhs ts) v := by
        rw [hLeq]
        exact invariant_add (fun x => by simp [hlu, dotProduct_add, hvL]) (hsum_inv cl hcl)
      have hRinv : Invariant (P.gateRhs ts) v := by
        rw [hReq]
        exact invariant_add (fun x => by simp [hru, dotProduct_add, hvR]) (hsum_inv cr hcr)
      exact invariant_mul hLinv hRinv

/-- Any subspace `K ≤ Vec n` of `finrank ≥ 2` contains two distinct nonzero vectors `h₁ ≠ h₂`. -/
lemma exists_indep_pair_of_finrank_ge_2 {n : ℕ} (K : Submodule (ZMod 2) (Vec n))
    (hK : 2 ≤ Module.finrank (ZMod 2) K) :
    ∃ h₁ h₂ : Vec n, h₁ ∈ K ∧ h₂ ∈ K ∧ h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₁ ≠ h₂ := by
  have h1 : ∃ v₁ : K, v₁ ≠ 0 := by
    by_contra h; push Not at h
    have hbot : K = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun hx => hx ▸ K.zero_mem⟩
    rw [hbot, finrank_bot] at hK; omega
  rcases h1 with ⟨v₁, hv1⟩
  have h2 : ∃ v₂ : K, v₂ ≠ 0 ∧ v₂ ≠ v₁ := by
    by_contra h; push Not at h
    have hle : (⊤ : Submodule (ZMod 2) K) ≤ Submodule.span (ZMod 2) ({v₁} : Set K) := by
      intro x _
      by_cases hx0 : x = 0
      · rw [hx0]; exact Submodule.zero_mem _
      · have hxeq : x = v₁ := h x hx0
        rw [hxeq]; exact Submodule.subset_span (Set.mem_singleton v₁)
    have htop := Submodule.finrank_mono hle
    rw [finrank_top] at htop
    have hsp : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v₁} : Set K)) ≤ 1 := by
      have hset : ({v₁} : Set K) = ↑({v₁} : Finset K) := by simp
      rw [hset]
      exact le_trans (finrank_span_le_card _) (by simp)
    omega
  rcases h2 with ⟨v₂, hv2, hne⟩
  exact ⟨v₁.1, v₂.1, v₁.2, v₂.2, fun h => hv1 (Subtype.ext h), fun h => hv2 (Subtype.ext h),
    fun h => hne (Subtype.ext h).symm⟩

/-- **Linear-Structure Half-Dimension Lower Bound:** If `HasNoLinStruct f`, then `n ≤ 2 * C.mcSize`. -/
theorem mcSize_ge_half_of_noLinStruct {n : ℕ} {f : BFun n} (hno : HasNoLinStruct f)
    (C : MCCircuit n 1) (hC : C.computes (fun _ => f)) : n ≤ 2 * C.mcSize := by
  by_contra hlt
  rcases exists_prefix_kernel C.program C.mcSize le_rfl with ⟨K, hKdim, hKinv⟩
  have hKpos : 1 ≤ Module.finrank (ZMod 2) K := by omega
  have hex : ∃ h : Vec n, h ∈ K ∧ h ≠ 0 := by
    by_contra h; push Not at h
    have hbot : K = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ K.zero_mem⟩
    rw [hbot, finrank_bot] at hKpos; omega
  rcases hex with ⟨h, hhK, hhne⟩
  have hf_mem : f ∈ wireSpan C.program C.mcSize := by
    have hcomp : f = fun x => (C.outputs 0).eval (C.program.allWires x) :=
      funext fun x => (hC x 0).symm
    rw [hcomp]; exact affine_eval_mem_wireSpan C.program (C.outputs 0)
  rcases invariant_wireSpan_deriv_const (fun t ht => hKinv t ht h hhK) hf_mem with ⟨c, hc⟩
  exact hno h hhne (hc ▸ isAffine_const c)

/-- **6-Variable `MC ≤ 3` Obstruction (`mc3_6var_obstruction`):**
Every 6-variable cubic Boolean function with `HasNoLinStruct f` and `MC(f) ≤ 3` MUST possess a
2-plane `P = {0, h₁, h₂, h₁+h₂}` with:
1. `∀ x, f2Deriv h₂ (f2Deriv h₁ f) x = 1`,
2. At least TWO of `quadRank D_{h₁}, quadRank D_{h₂}, quadRank D_{h₁+h₂}` are `≤ 2` and all three `≤ 4`,
3. `∃ c₁ c₂, IsQuad Q₀` where `Q₀ x = f x + (D_{h₁} f x + c₁) * (D_{h₂} f x + c₂)`, AND
   `polarMat Q₀ ∈ {0, polarMat D_{h₁}, polarMat D_{h₂}, polarMat D_{h₁} + polarMat D_{h₂}}`. -/
theorem mc3_6var_obstruction {f : BFun 6} (hcub : IsCubic f) (hno : HasNoLinStruct f)
    (C : MCCircuit 6 1) (hC : C.computes (fun _ => f)) (hsz : C.mcSize ≤ 3) :
    ∃ h₁ h₂ : Vec 6, h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₁ ≠ h₂ ∧
      (∀ x, f2Deriv h₂ (f2Deriv h₁ f) x = 1) ∧
      ((quadRank (f2Deriv h₁ f) ≤ 2 ∧ quadRank (f2Deriv h₂ f) ≤ 2) ∨
       (quadRank (f2Deriv h₁ f) ≤ 2 ∧ quadRank (f2Deriv (h₁ + h₂) f) ≤ 2) ∨
       (quadRank (f2Deriv h₂ f) ≤ 2 ∧ quadRank (f2Deriv (h₁ + h₂) f) ≤ 2)) ∧
      quadRank (f2Deriv h₁ f) ≤ 4 ∧ quadRank (f2Deriv h₂ f) ≤ 4 ∧ quadRank (f2Deriv (h₁ + h₂) f) ≤ 4 ∧
      ∃ c₁ c₂ : ZMod 2,
        let Q₀ : BFun 6 := fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)
        IsQuad Q₀ ∧
        (polarMat Q₀ = 0 ∨ polarMat Q₀ = polarMat (f2Deriv h₁ f) ∨
         polarMat Q₀ = polarMat (f2Deriv h₂ f) ∨
         polarMat Q₀ = polarMat (f2Deriv h₁ f) + polarMat (f2Deriv h₂ f)) := by
  have hge3 : 3 ≤ C.mcSize := by have := mcSize_ge_half_of_noLinStruct hno C hC; omega
  have hsz3 : C.mcSize = 3 := by omega
  rcases exists_prefix_kernel C.program 2 (by omega) with ⟨K, hKdim, hKinv⟩
  rcases exists_indep_pair_of_finrank_ge_2 K (by omega) with ⟨u₁, u₂, hu1K, hu2K, hu1ne, hu2ne, hu12ne⟩
  have hf_mem : f ∈ wireSpan C.program 3 := by
    have hcomp : f = fun x => (C.outputs 0).eval (C.program.allWires x) :=
      funext fun x => (hC x 0).symm
    rw [hcomp, ← hsz3]; exact affine_eval_mem_wireSpan C.program (C.outputs 0)
  let t0 : Fin C.mcSize := ⟨0, by omega⟩
  let t1 : Fin C.mcSize := ⟨1, by omega⟩
  let t2 : Fin C.mcSize := ⟨2, by omega⟩
  have hws3 : ∀ g ∈ wireSpan C.program 3, ∃ q ∈ wireSpan C.program 2, ∃ α : ZMod 2,
      g = q + α • C.program.gateFun t2 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a, c, ha, _, rfl⟩
    refine ⟨a + c t0 • C.program.gateFun t0 + c t1 • C.program.gateFun t1, ?_, c t2, ?_⟩
    · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left ha) ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨t0, by simp [t0], rfl⟩))
      · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨t1, by simp [t1], rfl⟩))
    · have huniv : (Finset.univ : Finset (Fin C.mcSize)) = {t0, t1, t2} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        rcases hi with h0 | h1 | h2
        · left; exact Fin.ext h0
        · right; left; exact Fin.ext h1
        · right; right; exact Fin.ext h2
      have h01 : t0 ≠ t1 := by intro h; have := congr_arg Fin.val h; simp [t0, t1] at this
      have h02 : t0 ≠ t2 := by intro h; have := congr_arg Fin.val h; simp [t0, t2] at this
      have h12 : t1 ≠ t2 := by intro h; have := congr_arg Fin.val h; simp [t1, t2] at this
      rw [huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; abel
  rcases hws3 f hf_mem with ⟨Q₀, hQ₀, α, hfeq⟩
  set L₂ := C.program.gateLhs t2
  set R₂ := C.program.gateRhs t2
  have hL₂ : L₂ ∈ wireSpan C.program 2 := gateLhs_mem_wireSpan C.program t2
  have hR₂ : R₂ ∈ wireSpan C.program 2 := gateRhs_mem_wireSpan C.program t2
  have hg2 : C.program.gateFun t2 = L₂ * R₂ := C.program.gateFun_eq_mul t2
  have hα : α = 1 := by
    rcases zmod2_eq_zero_or_one α with rfl | rfl
    · exfalso
      have hf2 : f ∈ wireSpan C.program 2 := by simpa [hfeq] using hQ₀
      rcases invariant_wireSpan_deriv_const (fun t ht => hKinv t ht u₁ hu1K) hf2 with ⟨c, hc⟩
      exact hno u₁ hu1ne (hc ▸ isAffine_const c)
    · rfl
  rw [hα, one_smul, hg2] at hfeq
  -- For any h ∈ K, f2Deriv h L₂, R₂, Q₀ are constants!
  have hderiv_K : ∀ h ∈ K, ∃ a b r : ZMod 2,
      (f2Deriv h L₂ = fun _ => a) ∧ (f2Deriv h R₂ = fun _ => b) ∧ (f2Deriv h Q₀ = fun _ => r) := by
    intro h hh
    rcases invariant_wireSpan_deriv_const (fun t ht => hKinv t ht h hh) hL₂ with ⟨a, ha⟩
    rcases invariant_wireSpan_deriv_const (fun t ht => hKinv t ht h hh) hR₂ with ⟨b, hb⟩
    rcases invariant_wireSpan_deriv_const (fun t ht => hKinv t ht h hh) hQ₀ with ⟨r, hr⟩
    exact ⟨a, b, r, ha, hb, hr⟩
  rcases hderiv_K u₁ hu1K with ⟨a₁, b₁, r₁, ha₁, hb₁, hr₁⟩
  rcases hderiv_K u₂ hu2K with ⟨a₂, b₂, r₂, ha₂, hb₂, hr₂⟩
  have hderiv_formula : ∀ (h : Vec 6) (a b r : ZMod 2),
      (f2Deriv h L₂ = fun _ => a) → (f2Deriv h R₂ = fun _ => b) → (f2Deriv h Q₀ = fun _ => r) →
      ∀ x, f2Deriv h f x = a * R₂ x + b * L₂ x + (r + a * b) := by
    intro h a b r ha hb hr x
    rw [hfeq, f2Deriv_add, Pi.add_apply, f2Deriv_mul, ha, hb, hr]
    ring
  -- Check that (a₁, b₁) and (a₂, b₂) are linearly independent over F2!
  have hdet : a₁ * b₂ + b₁ * a₂ = 1 := by
    by_contra hne
    have h0 : a₁ * b₂ + b₁ * a₂ = 0 := by
      rcases zmod2_eq_zero_or_one (a₁ * b₂ + b₁ * a₂) with h | h; exact h; exact (hne h).elim
    have hkill : ∃ h ∈ K, h ≠ 0 ∧ f2Deriv h L₂ = 0 ∧ f2Deriv h R₂ = 0 := by
      rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
      all_goals try (exfalso; revert h0; decide)
      · exact ⟨u₁, hu1K, hu1ne, ha₁, hb₁⟩
      · exact ⟨u₁, hu1K, hu1ne, ha₁, hb₁⟩
      · exact ⟨u₁, hu1K, hu1ne, ha₁, hb₁⟩
      · exact ⟨u₁, hu1K, hu1ne, ha₁, hb₁⟩
      · exact ⟨u₂, hu2K, hu2ne, ha₂, hb₂⟩
      · refine ⟨u₁ + u₂, K.add_mem hu1K hu2K, ?_, ?_, ?_⟩
        · intro h; apply hu12ne
          calc u₁ = u₁ + (u₂ + u₂) := by rw [vec_add_self, add_zero]
            _ = (u₁ + u₂) + u₂ := by rw [add_assoc]
            _ = u₂ := by rw [h, zero_add]
        · ext x; rw [f2Deriv_add_dir, ha₁, ha₂]; simp [f2Deriv]
        · ext x; rw [f2Deriv_add_dir, hb₁, hb₂]; simp [f2Deriv, zmod2_add_self]
      · exact ⟨u₂, hu2K, hu2ne, ha₂, hb₂⟩
      · refine ⟨u₁ + u₂, K.add_mem hu1K hu2K, ?_, ?_, ?_⟩
        · intro h; apply hu12ne
          calc u₁ = u₁ + (u₂ + u₂) := by rw [vec_add_self, add_zero]
            _ = (u₁ + u₂) + u₂ := by rw [add_assoc]
            _ = u₂ := by rw [h, zero_add]
        · ext x; rw [f2Deriv_add_dir, ha₁, ha₂]; simp [f2Deriv, zmod2_add_self]
        · ext x; rw [f2Deriv_add_dir, hb₁, hb₂]; simp [f2Deriv]
      · exact ⟨u₂, hu2K, hu2ne, ha₂, hb₂⟩
      · refine ⟨u₁ + u₂, K.add_mem hu1K hu2K, ?_, ?_, ?_⟩
        · intro h; apply hu12ne
          calc u₁ = u₁ + (u₂ + u₂) := by rw [vec_add_self, add_zero]
            _ = (u₁ + u₂) + u₂ := by rw [add_assoc]
            _ = u₂ := by rw [h, zero_add]
        · ext x; rw [f2Deriv_add_dir, ha₁, ha₂]; simp [f2Deriv, zmod2_add_self]
        · ext x; rw [f2Deriv_add_dir, hb₁, hb₂]; simp [f2Deriv, zmod2_add_self]
    rcases hkill with ⟨h, hhK, hhne, hL0, hR0⟩
    rcases invariant_wireSpan_deriv_const (fun t ht => hKinv t ht h hhK) hQ₀ with ⟨r, hr⟩
    have hfh : f2Deriv h f = fun _ => r := funext fun x => by
      have := hderiv_formula h 0 0 r hL0 hR0 hr x; simpa using this
    exact hno h hhne (hfh ▸ isAffine_const r)
  -- Find basis (h₁, h₂) of span(u₁, u₂) with (D_{h₁} L₂, D_{h₁} R₂) = (1, 0) and (D_{h₂} L₂, D_{h₂} R₂) = (0, 1)!
  let h₁ : Vec 6 := b₂ • u₁ + b₁ • u₂
  let h₂ : Vec 6 := a₂ • u₁ + a₁ • u₂
  have hh1K : h₁ ∈ K := K.add_mem (K.smul_mem _ hu1K) (K.smul_mem _ hu2K)
  have hh2K : h₂ ∈ K := K.add_mem (K.smul_mem _ hu1K) (K.smul_mem _ hu2K)
  have hlin_comb : ∀ (p q : ZMod 2) (g : BFun 6) (c₁ c₂ : ZMod 2),
      (f2Deriv u₁ g = fun _ => c₁) → (f2Deriv u₂ g = fun _ => c₂) →
      f2Deriv (p • u₁ + q • u₂) g = fun _ => p * c₁ + q * c₂ := by
    intro p q g c₁ c₂ h1 h2
    rcases zmod2_eq_zero_or_one p with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one q with rfl | rfl
    · ext x; simp [f2Deriv_zero_dir]
    · simp [h2]
    · simp [h1]
    · ext x; simp only [one_smul, one_mul, f2Deriv_add_dir, h1, h2]
      have : f2Deriv u₁ (fun _ : Vec 6 => c₂) x = 0 := by simp [f2Deriv_const]
      rw [this, add_zero]
  have h1L : f2Deriv h₁ L₂ = fun _ => 1 := by
    have := hlin_comb b₂ b₁ L₂ a₁ a₂ ha₁ ha₂
    have heq : b₂ * a₁ + b₁ * a₂ = 1 := by rw [mul_comm b₂ a₁]; exact hdet
    simpa [h₁, heq] using this
  have h1R : f2Deriv h₁ R₂ = fun _ => 0 := by
    have := hlin_comb b₂ b₁ R₂ b₁ b₂ hb₁ hb₂
    have heq : b₂ * b₁ + b₁ * b₂ = 0 := by rw [mul_comm b₂ b₁, zmod2_add_self]
    simpa [h₁, heq] using this
  have h2L : f2Deriv h₂ L₂ = fun _ => 0 := by
    have := hlin_comb a₂ a₁ L₂ a₁ a₂ ha₁ ha₂
    have heq : a₂ * a₁ + a₁ * a₂ = 0 := by rw [mul_comm a₂ a₁, zmod2_add_self]
    simpa [h₂, heq] using this
  have h2R : f2Deriv h₂ R₂ = fun _ => 1 := by
    have := hlin_comb a₂ a₁ R₂ b₁ b₂ hb₁ hb₂
    have heq : a₂ * b₁ + a₁ * b₂ = 1 := by rw [add_comm, mul_comm a₂ b₁]; exact hdet
    simpa [h₂, heq] using this
  have hh1ne : h₁ ≠ 0 := by
    intro h0; rw [h0, f2Deriv_zero_dir] at h1L
    exact one_ne_zero (congr_fun h1L 0).symm
  have hh2ne : h₂ ≠ 0 := by
    intro h0; rw [h0, f2Deriv_zero_dir] at h2R
    exact one_ne_zero (congr_fun h2R 0).symm
  have hh12ne : h₁ ≠ h₂ := by
    intro heq; rw [heq, h2L] at h1L
    exact one_ne_zero (congr_fun h1L 0).symm
  rcases invariant_wireSpan_deriv_const (fun t ht => hKinv t ht h₁ hh1K) hQ₀ with ⟨c₁, hc₁⟩
  rcases invariant_wireSpan_deriv_const (fun t ht => hKinv t ht h₂ hh2K) hQ₀ with ⟨c₂, hc₂⟩
  have hDf1 : ∀ x, f2Deriv h₁ f x = R₂ x + c₁ := fun x => by
    have := hderiv_formula h₁ 1 0 c₁ h1L h1R hc₁ x; simpa using this
  have hDf2 : ∀ x, f2Deriv h₂ f x = L₂ x + c₂ := fun x => by
    have := hderiv_formula h₂ 0 1 c₂ h2L h2R hc₂ x; simpa using this
  have hD12 : ∀ x, f2Deriv h₂ (f2Deriv h₁ f) x = 1 := by
    intro x
    have hEq : f2Deriv h₁ f = fun y => R₂ y + c₁ := funext hDf1
    rw [hEq]
    change (R₂ (x + h₂) + c₁) + (R₂ x + c₁) = 1
    have hR := congr_fun h2R x
    simp only [f2Deriv] at hR
    calc (R₂ (x + h₂) + c₁) + (R₂ x + c₁) = (R₂ (x + h₂) + R₂ x) + (c₁ + c₁) := by ring
      _ = 1 + 0 := by rw [hR, zmod2_add_self]
      _ = 1 := add_zero 1
  -- Since f is cubic, D_{h₁} f = R₂ + c₁ and D_{h₂} f = L₂ + c₂ are BOTH quadratic!
  have hR2q : IsQuad R₂ := by
    have hEq : R₂ = f2Deriv h₁ f + (fun _ => c₁) := by
      ext x; rw [Pi.add_apply, hDf1 x]; calc R₂ x = R₂ x + (c₁ + c₁) := by rw [zmod2_add_self, add_zero]
        _ = R₂ x + c₁ + c₁ := by ring
    rw [hEq]; exact isQuad_add (hcub h₁) (isQuad_const c₁)
  have hL2q : IsQuad L₂ := by
    have hEq : L₂ = f2Deriv h₂ f + (fun _ => c₂) := by
      ext x; rw [Pi.add_apply, hDf2 x]; calc L₂ x = L₂ x + (c₂ + c₂) := by rw [zmod2_add_self, add_zero]
        _ = L₂ x + c₂ + c₂ := by ring
    rw [hEq]; exact isQuad_add (hcub h₂) (isQuad_const c₂)
  -- Express wireSpan C.program 2 elements as a + α₀ g₀ + α₁ g₁!
  have hwa0 : ∀ g ∈ wireSpan C.program 0, IsAffine g := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    have : ∑ i : Fin C.mcSize, c' i • C.program.gateFun i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc' i (Nat.zero_le _), zero_smul]
    rw [this, add_zero]; exact ha'
  have hg0_q : IsQuad (C.program.gateFun t0) := by
    rw [C.program.gateFun_eq_mul t0]
    exact isAffine_mul_isQuad (hwa0 _ (gateLhs_mem_wireSpan C.program t0))
      (hwa0 _ (gateRhs_mem_wireSpan C.program t0))
  have hg0_rk : quadRank (C.program.gateFun t0) ≤ 2 := by
    rw [C.program.gateFun_eq_mul t0]
    exact quadRank_aff_mul_le_two (hwa0 _ (gateLhs_mem_wireSpan C.program t0))
      (hwa0 _ (gateRhs_mem_wireSpan C.program t0))
  have hws2 : ∀ g ∈ wireSpan C.program 2, ∃ (a' : BFun 6) (b₀ b₁ : ZMod 2),
      IsAffine a' ∧ g = a' + b₀ • C.program.gateFun t0 + b₁ • C.program.gateFun t1 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' t0, c' t1, ha', ?_⟩
    have huniv : (Finset.univ : Finset (Fin C.mcSize)) = {t0, t1, t2} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hi with h0 | h1 | h2
      · left; exact Fin.ext h0
      · right; left; exact Fin.ext h1
      · right; right; exact Fin.ext h2
    have h01 : t0 ≠ t1 := by intro h; have := congr_arg Fin.val h; simp [t0, t1] at this
    have h02 : t0 ≠ t2 := by intro h; have := congr_arg Fin.val h; simp [t0, t2] at this
    have h12 : t1 ≠ t2 := by intro h; have := congr_arg Fin.val h; simp [t1, t2] at this
    rw [huniv, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12, hc' t2 (by simp [t2]),
      zero_smul, add_zero, add_assoc]
  rcases hws2 R₂ hR₂ with ⟨aR, r₀, r₁', haR, hR₂eq⟩
  rcases hws2 L₂ hL₂ with ⟨aL, l₀, l₁', haL, hL₂eq⟩
  -- Key: g₁ MUST be quadratic! Otherwise r₁' = l₁' = 0, so R₂, L₂ ∈ span(aff, g₀), contradicting HasNoLinStruct!
  have hg1_q : IsQuad (C.program.gateFun t1) := by
    by_contra hnq
    have hr10 : r₁' = 0 := by
      rcases zmod2_eq_zero_or_one r₁' with h | h; exact h
      exfalso; apply hnq
      have heq : C.program.gateFun t1 = R₂ + (aR + r₀ • C.program.gateFun t0) := by
        rw [hR₂eq, h, one_smul]; ext x; simp only [Pi.add_apply]
        calc C.program.gateFun t1 x
            = (aR x + (r₀ • C.program.gateFun t0) x + C.program.gateFun t1 x) +
              (aR x + (r₀ • C.program.gateFun t0) x) := by
                have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
                calc C.program.gateFun t1 x
                    = C.program.gateFun t1 x + 2 * (aR x + (r₀ • C.program.gateFun t0) x) := by rw [h2, zero_mul, add_zero]
                  _ = _ := by ring
          _ = _ := rfl
      rw [heq]
      exact isQuad_add hR2q (isQuad_add (isQuad_of_isAffine haR) (isQuad_smul _ hg0_q))
    have hl10 : l₁' = 0 := by
      rcases zmod2_eq_zero_or_one l₁' with h | h; exact h
      exfalso; apply hnq
      have heq : C.program.gateFun t1 = L₂ + (aL + l₀ • C.program.gateFun t0) := by
        rw [hL₂eq, h, one_smul]; ext x; simp only [Pi.add_apply]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc C.program.gateFun t1 x
            = C.program.gateFun t1 x + 2 * (aL x + (l₀ • C.program.gateFun t0) x) := by rw [h2, zero_mul, add_zero]
          _ = _ := by ring
      rw [heq]
      exact isQuad_add hL2q (isQuad_add (isQuad_of_isAffine haL) (isQuad_smul _ hg0_q))
    -- Now R₂ = aR + r₀ g₀ and L₂ = aL + l₀ g₀, so one of D_{h₁}, D_{h₂}, D_{h₁+h₂} is affine!
    rcases zmod2_eq_zero_or_one r₀ with hr0 | hr0
    · apply hno h₁ hh1ne
      have heq : f2Deriv h₁ f = aR + fun _ => c₁ := by
        ext x; rw [hDf1, hR₂eq, hr0, hr10]; simp
      rw [heq]; exact isAffine_add haR (isAffine_const c₁)
    · rcases zmod2_eq_zero_or_one l₀ with hl0 | hl0
      · apply hno h₂ hh2ne
        have heq : f2Deriv h₂ f = aL + fun _ => c₂ := by
          ext x; rw [hDf2, hL₂eq, hl0, hl10]; simp
        rw [heq]; exact isAffine_add haL (isAffine_const c₂)
      · have hh12 : h₁ + h₂ ≠ 0 := by
          intro h; apply hh12ne
          calc h₁ = h₁ + (h₂ + h₂) := by rw [vec_add_self, add_zero]
            _ = (h₁ + h₂) + h₂ := (add_assoc h₁ h₂ h₂).symm
            _ = h₂ := by rw [h, zero_add]
        apply hno (h₁ + h₂) hh12
        have heq : f2Deriv (h₁ + h₂) f = aR + aL + fun _ => (c₁ + c₂ + 1) := by
          ext x; rw [f2Deriv_add_dir, f2Deriv_comm h₁ h₂, hDf1, hDf2, hD12, hR₂eq, hL₂eq, hr0, hl0, hr10, hl10]
          simp only [Pi.add_apply, one_smul, zero_smul, Pi.zero_apply, add_zero]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc aR x + C.program.gateFun t0 x + c₁ + (aL x + C.program.gateFun t0 x + c₂) + 1
              = aR x + aL x + (c₁ + c₂ + 1) + 2 * C.program.gateFun t0 x := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        rw [heq]; exact isAffine_add (isAffine_add haR haL) (isAffine_const _)
  -- Now BOTH g₀ and g₁ are quadratic! By deg2_product_polar_rank_le_2, g₁' = g₁ + d • g₀ has quadRank ≤ 2!
  have hg1_rk_adj : ∃ d : ZMod 2, quadRank (C.program.gateFun t1 + d • C.program.gateFun t0) ≤ 2 := by
    have hwa1 : ∀ g ∈ wireSpan C.program 1, ∃ (a' : BFun 6) (d : ZMod 2), IsAffine a' ∧
        g = a' + d • C.program.gateFun t0 := by
      intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
      rcases hg with ⟨a', c', ha', hc', rfl⟩
      refine ⟨a', c' t0, ha', ?_⟩
      congr 1; rw [Finset.sum_eq_single t0]
      · intro i _ hne
        have hi : 1 ≤ i.val := by have : i.val ≠ 0 := fun h0 => hne (Fin.ext h0); omega
        rw [hc' i hi, zero_smul]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rcases hwa1 _ (gateLhs_mem_wireSpan C.program t1) with ⟨a1, d1, ha1, hL1⟩
    rcases hwa1 _ (gateRhs_mem_wireSpan C.program t1) with ⟨b1, d2, hb1, hR1⟩
    have hL1q : IsQuad (C.program.gateLhs t1) := hL1 ▸ isQuad_add (isQuad_of_isAffine ha1) (isQuad_smul _ hg0_q)
    have hR1q : IsQuad (C.program.gateRhs t1) := hR1 ▸ isQuad_add (isQuad_of_isAffine hb1) (isQuad_smul _ hg0_q)
    have hmulq : IsQuad (C.program.gateLhs t1 * C.program.gateRhs t1) :=
      (C.program.gateFun_eq_mul t1) ▸ hg1_q
    rcases deg2_product_polar_rank_le_2 hL1q hR1q hmulq with ⟨p, q, hpq⟩
    refine ⟨p * d1 + q * d2, ?_⟩
    have heq : C.program.gateLhs t1 * C.program.gateRhs t1 +
        p • C.program.gateLhs t1 + q • C.program.gateRhs t1 =
        (C.program.gateFun t1 + (p * d1 + q * d2) • C.program.gateFun t0) + (p • a1 + q • b1) := by
      rw [C.program.gateFun_eq_mul t1, hL1, hR1]; ext x; simp; ring
    rw [heq, quadRank_add_affine _ _ (isAffine_add (isAffine_smul _ ha1) (isAffine_smul _ hb1))] at hpq
    exact hpq
  rcases hg1_rk_adj with ⟨d_adj, hg1'_rk⟩
  let g1' : BFun 6 := C.program.gateFun t1 + d_adj • C.program.gateFun t0
  -- All three polarMats lie in span(g₀, g1')!
  have hQ₀q : IsQuad Q₀ := by
    rcases hws2 Q₀ hQ₀ with ⟨aQ, q0, q1, haQ, rfl⟩
    exact isQuad_add (isQuad_add (isQuad_of_isAffine haQ) (isQuad_smul _ hg0_q)) (isQuad_smul _ hg1_q)
  have hquad_rem : IsQuad (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
    have heq : (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) = Q₀ := by
      ext x
      rw [hDf1 x, hDf2 x, hfeq, Pi.add_apply, Pi.mul_apply]
      have hc1 : R₂ x + c₁ + c₁ = R₂ x := by rw [add_assoc, zmod2_add_self, add_zero]
      have hc2 : L₂ x + c₂ + c₂ = L₂ x := by rw [add_assoc, zmod2_add_self, add_zero]
      rw [hc1, hc2, mul_comm (R₂ x) (L₂ x), add_assoc, zmod2_add_self, add_zero]
    rw [heq]; exact hQ₀q
  have hrk_comb : ∀ (e₀ e₁ : ZMod 2),
      quadRank (e₀ • C.program.gateFun t0 + e₁ • g1') ≤ 4 := fun e₀ e₁ =>
    le_trans (quadRank_add_le _ _)
      (Nat.add_le_add (le_trans (quadRank_smul_le _ _) hg0_rk) (le_trans (quadRank_smul_le _ _) hg1'_rk))
  have hD1_eq : ∃ e₀ e₁ : ZMod 2, ∃ aff : BFun 6, IsAffine aff ∧
      f2Deriv h₁ f = e₀ • C.program.gateFun t0 + e₁ • g1' + aff := by
    refine ⟨r₀ + r₁' * d_adj, r₁', aR + fun _ => c₁, isAffine_add haR (isAffine_const c₁), ?_⟩
    ext x; rw [hDf1 x, hR₂eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g1']
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc aR x + r₀ * C.program.gateFun t0 x + r₁' * C.program.gateFun t1 x + c₁
        = aR x + r₀ * C.program.gateFun t0 x + r₁' * C.program.gateFun t1 x + c₁ +
          2 * (r₁' * d_adj * C.program.gateFun t0 x) := by rw [h2, zero_mul, add_zero]
      _ = (r₀ + r₁' * d_adj) * C.program.gateFun t0 x +
          r₁' * (C.program.gateFun t1 x + d_adj * C.program.gateFun t0 x) + (aR x + c₁) := by ring
  have hD2_eq : ∃ e₀ e₁ : ZMod 2, ∃ aff : BFun 6, IsAffine aff ∧
      f2Deriv h₂ f = e₀ • C.program.gateFun t0 + e₁ • g1' + aff := by
    refine ⟨l₀ + l₁' * d_adj, l₁', aL + fun _ => c₂, isAffine_add haL (isAffine_const c₂), ?_⟩
    ext x; rw [hDf2 x, hL₂eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g1']
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc aL x + l₀ * C.program.gateFun t0 x + l₁' * C.program.gateFun t1 x + c₂
        = aL x + l₀ * C.program.gateFun t0 x + l₁' * C.program.gateFun t1 x + c₂ +
          2 * (l₁' * d_adj * C.program.gateFun t0 x) := by rw [h2, zero_mul, add_zero]
      _ = (l₀ + l₁' * d_adj) * C.program.gateFun t0 x +
          l₁' * (C.program.gateFun t1 x + d_adj * C.program.gateFun t0 x) + (aL x + c₂) := by ring
  rcases hD1_eq with ⟨u₀, u₁', aff1, haff1, hD1⟩
  rcases hD2_eq with ⟨v₀, v₁', aff2, haff2, hD2⟩
  have hD3 : f2Deriv (h₁ + h₂) f = (u₀ + v₀) • C.program.gateFun t0 + (u₁' + v₁') • g1' +
      (aff1 + aff2 + fun _ => 1) := by
    ext x; rw [f2Deriv_add_dir, f2Deriv_comm h₁ h₂, hD12, hD1, hD2]; simp [add_smul]; ring
  have haff3 : IsAffine (aff1 + aff2 + fun _ => 1) :=
    isAffine_add (isAffine_add haff1 haff2) (isAffine_const 1)
  have hle1 : quadRank (f2Deriv h₁ f) ≤ 4 := by
    rw [hD1, quadRank_add_affine _ _ haff1]; exact hrk_comb u₀ u₁'
  have hle2 : quadRank (f2Deriv h₂ f) ≤ 4 := by
    rw [hD2, quadRank_add_affine _ _ haff2]; exact hrk_comb v₀ v₁'
  have hle3 : quadRank (f2Deriv (h₁ + h₂) f) ≤ 4 := by
    rw [hD3, quadRank_add_affine _ _ haff3]; exact hrk_comb (u₀ + v₀) (u₁' + v₁')
  have hh12_ne0 : h₁ + h₂ ≠ 0 := by
    intro h; apply hh12ne
    calc h₁ = h₁ + (h₂ + h₂) := by rw [vec_add_self, add_zero]
      _ = (h₁ + h₂) + h₂ := (add_assoc h₁ h₂ h₂).symm
      _ = h₂ := by rw [h, zero_add]
  have hu_ne : ¬ (u₀ = 0 ∧ u₁' = 0) := by
    rintro ⟨rfl, rfl⟩; apply hno h₁ hh1ne; rw [hD1]; simpa using haff1
  have hv_ne : ¬ (v₀ = 0 ∧ v₁' = 0) := by
    rintro ⟨rfl, rfl⟩; apply hno h₂ hh2ne; rw [hD2]; simpa using haff2
  have huv_ne : ¬ (u₀ + v₀ = 0 ∧ u₁' + v₁' = 0) := by
    rintro ⟨h0, h1⟩; apply hno (h₁ + h₂) hh12_ne0; rw [hD3, h0, h1]; simpa using haff3
  have hrk_wt1 : ∀ p q : ZMod 2, (p = 0 ∨ q = 0) →
      quadRank (p • C.program.gateFun t0 + q • g1') ≤ 2 := by
    intro p q hpq
    rcases hpq with rfl | rfl
    · simpa using le_trans (quadRank_smul_le q g1') hg1'_rk
    · simpa using le_trans (quadRank_smul_le p (C.program.gateFun t0)) hg0_rk
  have htwo2 : (quadRank (f2Deriv h₁ f) ≤ 2 ∧ quadRank (f2Deriv h₂ f) ≤ 2) ∨
      (quadRank (f2Deriv h₁ f) ≤ 2 ∧ quadRank (f2Deriv (h₁ + h₂) f) ≤ 2) ∨
      (quadRank (f2Deriv h₂ f) ≤ 2 ∧ quadRank (f2Deriv (h₁ + h₂) f) ≤ 2) := by
    rcases zmod2_eq_zero_or_one u₀ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one u₁' with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one v₀ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one v₁' with rfl | rfl
    all_goals
      try (exact (hu_ne ⟨rfl, rfl⟩).elim)
      try (exact (hv_ne ⟨rfl, rfl⟩).elim)
      try (exact (huv_ne ⟨by decide, by decide⟩).elim)
    · exact Or.inl ⟨by rw [hD1, quadRank_add_affine _ _ haff1]; exact hrk_wt1 0 1 (Or.inl rfl),
                    by rw [hD2, quadRank_add_affine _ _ haff2]; exact hrk_wt1 1 0 (Or.inr rfl)⟩
    · exact Or.inr (Or.inl ⟨by rw [hD1, quadRank_add_affine _ _ haff1]; exact hrk_wt1 0 1 (Or.inl rfl),
                            by rw [hD3, quadRank_add_affine _ _ haff3]; exact hrk_wt1 (0+1) (1+1) (Or.inr (by decide))⟩)
    · exact Or.inl ⟨by rw [hD1, quadRank_add_affine _ _ haff1]; exact hrk_wt1 1 0 (Or.inr rfl),
                    by rw [hD2, quadRank_add_affine _ _ haff2]; exact hrk_wt1 0 1 (Or.inl rfl)⟩
    · exact Or.inr (Or.inl ⟨by rw [hD1, quadRank_add_affine _ _ haff1]; exact hrk_wt1 1 0 (Or.inr rfl),
                            by rw [hD3, quadRank_add_affine _ _ haff3]; exact hrk_wt1 (1+1) (0+1) (Or.inl (by decide))⟩)
    · exact Or.inr (Or.inr ⟨by rw [hD2, quadRank_add_affine _ _ haff2]; exact hrk_wt1 0 1 (Or.inl rfl),
                            by rw [hD3, quadRank_add_affine _ _ haff3]; exact hrk_wt1 (1+0) (1+1) (Or.inr (by decide))⟩)
    · exact Or.inr (Or.inr ⟨by rw [hD2, quadRank_add_affine _ _ haff2]; exact hrk_wt1 1 0 (Or.inr rfl),
                            by rw [hD3, quadRank_add_affine _ _ haff3]; exact hrk_wt1 (1+1) (1+0) (Or.inl (by decide))⟩)
  have hQ₀_pol : polarMat (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) = 0 ∨
      polarMat (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) = polarMat (f2Deriv h₁ f) ∨
      polarMat (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) = polarMat (f2Deriv h₂ f) ∨
      polarMat (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) =
        polarMat (f2Deriv h₁ f) + polarMat (f2Deriv h₂ f) := by
    have heqQ : (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) = Q₀ := by
      ext x
      rw [hDf1 x, hDf2 x, hfeq, Pi.add_apply, Pi.mul_apply]
      have hc1 : R₂ x + c₁ + c₁ = R₂ x := by rw [add_assoc, zmod2_add_self, add_zero]
      have hc2 : L₂ x + c₂ + c₂ = L₂ x := by rw [add_assoc, zmod2_add_self, add_zero]
      rw [hc1, hc2, mul_comm (R₂ x) (L₂ x), add_assoc, zmod2_add_self, add_zero]
    rw [heqQ]
    rcases hws2 Q₀ hQ₀ with ⟨aQ, q0, q1, haQ, hQeq⟩
    have haff0 : ∀ a : BFun 6, IsAffine a → polarMat a = 0 :=
      fun a ha => ((isAffine_iff_isQuad_polarMat_zero a).mp ha).2
    have hP1 : polarMat (f2Deriv h₁ f) = u₀ • polarMat (C.program.gateFun t0) + u₁' • polarMat g1' := by
      rw [hD1, polarMat_add, polarMat_add, polarMat_smul, polarMat_smul, haff0 _ haff1, add_zero]
    have hP2 : polarMat (f2Deriv h₂ f) = v₀ • polarMat (C.program.gateFun t0) + v₁' • polarMat g1' := by
      rw [hD2, polarMat_add, polarMat_add, polarMat_smul, polarMat_smul, haff0 _ haff2, add_zero]
    have hPQ : polarMat Q₀ = (q0 + q1 * d_adj) • polarMat (C.program.gateFun t0) + q1 • polarMat g1' := by
      have hQeq' : Q₀ = (q0 + q1 * d_adj) • C.program.gateFun t0 + q1 • g1' + aQ := by
        ext x; rw [hQeq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g1']
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc aQ x + q0 * C.program.gateFun t0 x + q1 * C.program.gateFun t1 x
            = aQ x + q0 * C.program.gateFun t0 x + q1 * C.program.gateFun t1 x +
              2 * (q1 * d_adj * C.program.gateFun t0 x) := by rw [h2, zero_mul, add_zero]
          _ = (q0 + q1 * d_adj) * C.program.gateFun t0 x +
              q1 * (C.program.gateFun t1 x + d_adj * C.program.gateFun t0 x) + aQ x := by ring
      rw [hQeq', polarMat_add, polarMat_add, polarMat_smul, polarMat_smul, haff0 _ haQ, add_zero]
    set p0 := q0 + q1 * d_adj
    set M0 := polarMat (C.program.gateFun t0)
    set M1 := polarMat g1'
    have hspan_all : ∀ (a0 a1 b0 b1 p q : ZMod 2),
        ¬ (a0 = 0 ∧ a1 = 0) → ¬ (b0 = 0 ∧ b1 = 0) → ¬ (a0 + b0 = 0 ∧ a1 + b1 = 0) →
        ∃ a b : ZMod 2, p = a * a0 + b * b0 ∧ q = a * a1 + b * b1 := by decide
    have hspan := hspan_all u₀ u₁' v₀ v₁' p0 q1 hu_ne hv_ne huv_ne
    rcases hspan with ⟨a, b, hp0, hq1⟩
    have hcomb : polarMat Q₀ = a • polarMat (f2Deriv h₁ f) + b • polarMat (f2Deriv h₂ f) := by
      rw [hPQ, hP1, hP2, hp0, hq1]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
    · left; simpa using hcomb
    · right; right; left; simpa using hcomb
    · right; left; simpa using hcomb
    · right; right; right; simpa using hcomb
  exact ⟨h₁, h₂, hh1ne, hh2ne, hh12ne, hD12, htwo2, hle1, hle2, hle3, c₁, c₂, hquad_rem, hQ₀_pol⟩

/-- **Universal Dual-Witness Quadratic Refutation:**
If a finite list `S` of points inside `{x | P x}` annihilates all monomials of degree `≤ 2`
(`1`, `x_i`, `x_i * x_j`) while summing `f` to `1`, then `f` CANNOT agree with ANY quadratic
function on `{x | P x}`! -/
theorem dual_witness_refutes_quad_on {n : ℕ} (P : Vec n → Prop) (f : BFun n)
    (S : List (Vec n))
    (hmem : ∀ x ∈ S, P x)
    (h0 : (S.map (fun _ => (1 : ZMod 2))).sum = 0)
    (h1 : ∀ i : Fin n, (S.map (fun x => x i)).sum = 0)
    (h2 : ∀ i j : Fin n, (S.map (fun x => x i * x j)).sum = 0)
    (hf : (S.map f).sum = 1) :
    ¬ ∃ Q : BFun n, IsQuad Q ∧ ∀ x, P x → f x = Q x := by
  rintro ⟨Q, hQq, hQeq⟩
  -- Every quadratic Q on Vec n equals Q 0 + ∑ i, (Q e_i + Q 0) x_i + ∑_{i < j} polarMat Q i j * x_i * x_j!
  have hQ_anf : ∀ x : Vec n,
      Q x = Q 0 + (∑ i : Fin n, (Q (Pi.single i 1) + Q 0) * x i) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              polarMat Q i j * (x i * x j) := by
    intro x
    -- Induction on Finset.univ of coordinates where x is supported, using polarForm_add_left!
    have hsplit : ∀ (s : Finset (Fin n)),
        Q (∑ i ∈ s, x i • Pi.single i 1) =
          Q 0 + (∑ i ∈ s, (Q (Pi.single i 1) + Q 0) * x i) +
          ∑ i ∈ s, ∑ j ∈ s.filter (fun j : Fin n => i < j), polarMat Q i j * (x i * x j) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has]
        have hpf : Q (x a • Pi.single a 1 + ∑ i ∈ s, x i • Pi.single i 1) =
            Q (x a • Pi.single a 1) + Q (∑ i ∈ s, x i • Pi.single i 1) + Q 0 +
            polarForm Q (x a • Pi.single a 1) (∑ i ∈ s, x i • Pi.single i 1) := by
          unfold polarForm
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc Q (x a • Pi.single a 1 + ∑ i ∈ s, x i • Pi.single i 1)
              = Q (x a • Pi.single a 1 + ∑ i ∈ s, x i • Pi.single i 1) +
                2 * (Q (x a • Pi.single a 1) + Q (∑ i ∈ s, x i • Pi.single i 1) + Q 0) := by rw [h2, zero_mul, add_zero]
            _ = _ := by ring
        rw [hpf, ih, polarForm_sum_right hQq]
        have hqa : Q (x a • Pi.single a 1) + Q 0 = (Q (Pi.single a 1) + Q 0) * x a := by
          rcases zmod2_eq_zero_or_one (x a) with h | h
          · simp [h, zmod2_add_self]
          · simp [h]
        have hsum_pf : ∑ i ∈ s, polarForm Q (x a • Pi.single a 1) (x i • Pi.single i 1) =
            ∑ i ∈ s, polarMat Q a i * (x a * x i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [polarForm_smul_left, polarForm_smul_right]; simp only [polarMat]; ring
        rw [hsum_pf, Finset.sum_insert has, Finset.sum_insert has]
        -- Partition s into {i ∈ s | a < i} and {i ∈ s | i < a}!
        have hpart : ∑ i ∈ s, polarMat Q a i * (x a * x i) =
            (∑ j ∈ s.filter (fun j => a < j), polarMat Q a j * (x a * x j)) +
            (∑ i ∈ s.filter (fun i => i < a), polarMat Q i a * (x i * x a)) := by
          rw [← Finset.sum_filter_add_sum_filter_not s (fun j => a < j)]
          congr 1
          have hfilt : s.filter (fun j => ¬ a < j) = s.filter (fun i => i < a) := by
            ext i; simp only [Finset.mem_filter, not_lt]
            refine ⟨fun ⟨hi, hle⟩ => ⟨hi, lt_of_le_of_ne hle (fun h => has (h ▸ hi))⟩,
                    fun ⟨hi, hlt⟩ => ⟨hi, le_of_lt hlt⟩⟩
          rw [hfilt]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsym : polarMat Q a i = polarMat Q i a := polarForm_symm Q _ _
          rw [hsym]; ring
        have hfilt_a : (insert a s).filter (fun j => a < j) = s.filter (fun j => a < j) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hj, hlt⟩ => ⟨hj.resolve_left (ne_of_gt hlt), hlt⟩, fun ⟨hj, hlt⟩ => ⟨Or.inr hj, hlt⟩⟩
        have hsum_s : ∑ i ∈ s, ∑ j ∈ (insert a s).filter (fun j => i < j), polarMat Q i j * (x i * x j) =
            (∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), polarMat Q i j * (x i * x j)) +
            (∑ i ∈ s.filter (fun i => i < a), polarMat Q i a * (x i * x a)) := by
          have hinner : ∀ i ∈ s,
              (∑ j ∈ (insert a s).filter (fun j => i < j), polarMat Q i j * (x i * x j)) =
              (∑ j ∈ s.filter (fun j => i < j), polarMat Q i j * (x i * x j)) +
              (if i < a then polarMat Q i a * (x i * x a) else 0) := by
            intro i _
            by_cases hia : i < a
            · have hf : (insert a s).filter (fun j => i < j) = insert a (s.filter (fun j => i < j)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_insert]
                exact ⟨fun ⟨h, hlt⟩ => h.imp id (fun hs => ⟨hs, hlt⟩),
                       fun h => h.elim (fun h1 => ⟨Or.inl h1, h1 ▸ hia⟩) (fun ⟨hs, hlt⟩ => ⟨Or.inr hs, hlt⟩)⟩
              rw [hf, Finset.sum_insert (fun h => has (Finset.mem_filter.mp h).1), add_comm]
              simp only [hia, ↓reduceIte]
            · have hf : (insert a s).filter (fun j => i < j) = s.filter (fun j => i < j) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_insert]
                exact ⟨fun ⟨h, hlt⟩ => ⟨h.resolve_left (fun he => hia (he ▸ hlt)), hlt⟩,
                       fun ⟨hs, hlt⟩ => ⟨Or.inr hs, hlt⟩⟩
              rw [hf]; simp only [hia, ↓reduceIte, add_zero]
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_filter]
        rw [hfilt_a, hsum_s, hpart]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        have hqa' : Q (x a • Pi.single a 1) = (Q (Pi.single a 1) + Q 0) * x a + Q 0 := by
          calc Q (x a • Pi.single a 1) = (Q (x a • Pi.single a 1) + Q 0) + Q 0 := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = _ := by rw [hqa]
        rw [hqa']
        calc (Q (Pi.single a 1) + Q 0) * x a + Q 0 +
              (Q 0 + ∑ i ∈ s, (Q (Pi.single i 1) + Q 0) * x i +
               ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), polarMat Q i j * (x i * x j)) +
              Q 0 +
              ((∑ j ∈ s.filter (fun j => a < j), polarMat Q a j * (x a * x j)) +
               ∑ i ∈ s.filter (fun i => i < a), polarMat Q i a * (x i * x a))
            = Q 0 + ((Q (Pi.single a 1) + Q 0) * x a + ∑ i ∈ s, (Q (Pi.single i 1) + Q 0) * x i) +
              ((∑ j ∈ s.filter (fun j => a < j), polarMat Q a j * (x a * x j)) +
               ((∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), polarMat Q i j * (x i * x j)) +
                ∑ i ∈ s.filter (fun i => i < a), polarMat Q i a * (x i * x a))) +
              2 * Q 0 := by ring
          _ = _ := by rw [h2, zero_mul, add_zero]
    simpa [← vec_eq_sum_single x] using hsplit Finset.univ
  have hlist_sum_add : ∀ (g₁ g₂ : BFun n) (L : List (Vec n)),
      (L.map (fun x => g₁ x + g₂ x)).sum = (L.map g₁).sum + (L.map g₂).sum := by
    intro g₁ g₂ L; induction L with
    | nil => simp
    | cons a t ih => simp [ih]; ring
  have hlist_sum_mul_const : ∀ (c : ZMod 2) (g : BFun n) (L : List (Vec n)),
      (L.map (fun x => c * g x)).sum = c * (L.map g).sum := by
    intro c g L; induction L with
    | nil => simp
    | cons a t ih => simp [ih, mul_add]
  have hlist_sum_finset : ∀ (s : Finset (Fin n)) (g : Fin n → BFun n) (L : List (Vec n)),
      (L.map (fun x => ∑ i ∈ s, g i x)).sum = ∑ i ∈ s, (L.map (g i)).sum := by
    intro s g L; induction L with
    | nil => simp
    | cons a t ih => simp [ih, Finset.sum_add_distrib]
  have hSQ : (S.map Q).sum = 0 := by
    have hmap : S.map Q = S.map (fun x => Q 0 * 1 +
        (∑ i ∈ (Finset.univ : Finset (Fin n)), (Q (Pi.single i 1) + Q 0) * x i) +
        ∑ i ∈ (Finset.univ : Finset (Fin n)), ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          polarMat Q i j * (x i * x j)) :=
      List.map_congr_left fun x _ => by simpa [mul_one] using hQ_anf x
    rw [hmap, hlist_sum_add, hlist_sum_add, hlist_sum_mul_const, h0, mul_zero, zero_add]
    rw [hlist_sum_finset Finset.univ (fun i x => (Q (Pi.single i 1) + Q 0) * x i) S,
        Finset.sum_eq_zero (fun i _ => by rw [hlist_sum_mul_const, h1 i, mul_zero]), zero_add]
    rw [hlist_sum_finset Finset.univ (fun i x => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        polarMat Q i j * (x i * x j)) S]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hlist_sum_finset (Finset.univ.filter (fun j : Fin n => i < j)) (fun j x => polarMat Q i j * (x i * x j)) S]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hlist_sum_mul_const, h2 i j, mul_zero]
  have hSf : (S.map f).sum = (S.map Q).sum :=
    congr_arg List.sum (List.map_congr_left fun x hx => hQeq x (hmem x hx))
  rw [hf, hSQ] at hSf
  exact one_ne_zero hSf

/-- **Rank-4 Middle-Wedge Range Containment (`rank4_pair_middle_wedge`):**
If `A, B, A + B` all have rank `4`, and `A, B ∈ span(W₁, W₂, W₃)` with `W_i.rank ≤ 2`,
then there is a single rank-`≤ 2` matrix `W` (one of `W₁, W₂, W₃`) such that:
- `(A + W).rank ≤ 2` AND `(B + W).rank ≤ 2`,
- `LinearMap.range W.mulVecLin ≤ LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin`! -/
theorem rank4_pair_middle_wedge {n : ℕ} {A B W₁ W₂ W₃ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : 4 ≤ A.rank) (hB : 4 ≤ B.rank) (hAB : 4 ≤ (A + B).rank)
    (hr1 : W₁.rank ≤ 2) (hr2 : W₂.rank ≤ 2) (hr3 : W₃.rank ≤ 2)
    (hA_sp : ∃ a₁ a₂ a₃ : ZMod 2, A = a₁ • W₁ + a₂ • W₂ + a₃ • W₃)
    (hB_sp : ∃ b₁ b₂ b₃ : ZMod 2, B = b₁ • W₁ + b₂ • W₂ + b₃ • W₃) :
    ∃ W : Matrix (Fin n) (Fin n) (ZMod 2),
      (W = W₁ ∨ W = W₂ ∨ W = W₃) ∧
      A.rank ≤ 4 ∧ B.rank ≤ 4 ∧ (A + B).rank ≤ 4 ∧
      (A + W).rank ≤ 2 ∧ (B + W).rank ≤ 2 ∧
      LinearMap.range W.mulVecLin ≤ LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin ∧
      (∀ c₁ c₂ c₃ : ZMod 2, ∃ d₁ d₂ d₃ : ZMod 2,
        c₁ • W₁ + c₂ • W₂ + c₃ • W₃ = d₁ • W + d₂ • (A + W) + d₃ • (B + W)) := by
  have hrange_sub : ∀ (M W : Matrix (Fin n) (Fin n) (ZMod 2)),
      4 ≤ M.rank → W.rank ≤ 2 → (M + W).rank ≤ 2 →
      LinearMap.range W.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    intro M W hM hW hMW
    have hM_le : LinearMap.range M.mulVecLin ≤
        LinearMap.range (M + W).mulVecLin ⊔ LinearMap.range W.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      have hEq : M.mulVec x = (M + W).mulVec x + W.mulVec x := by
        rw [Matrix.add_mulVec, add_assoc]
        have : W.mulVec x + W.mulVec x = 0 := vec_add_self _
        rw [this, add_zero]
      rw [Matrix.mulVecLin_apply, hEq]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (M + W).mulVecLin) (LinearMap.range W.mulVecLin)
    have hmono := Submodule.finrank_mono hM_le
    simp only [Matrix.rank] at hM hW hMW
    have heq_sub : LinearMap.range M.mulVecLin =
        LinearMap.range (M + W).mulVecLin ⊔ LinearMap.range W.mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hM_le (by omega)
    rw [heq_sub]
    exact le_sup_right
  have hsum_rk : ∀ (c₁ c₂ c₃ : ZMod 2),
      4 ≤ (c₁ • W₁ + c₂ • W₂ + c₃ • W₃).rank →
      (c₁ = 1 ∧ c₂ = 1) ∨ (c₁ = 1 ∧ c₃ = 1) ∨ (c₂ = 1 ∧ c₃ = 1) := by
    intro c₁ c₂ c₃ h4
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₃ with rfl | rfl
    · exfalso; simp only [zero_smul, add_zero] at h4
      have h0 : (0 : Matrix (Fin n) (Fin n) (ZMod 2)).rank = 0 := by
        have hrg : (Matrix.mulVecLin (0 : Matrix (Fin n) (Fin n) (ZMod 2))).range = ⊥ := by
          ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.zero_mulVec,
            Submodule.mem_bot, exists_const]; exact eq_comm
        rw [Matrix.rank, hrg, finrank_bot]
      omega
    · exfalso; simp only [zero_smul, one_smul, zero_add] at h4; omega
    · exfalso; simp only [zero_smul, one_smul, zero_add, add_zero] at h4; omega
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exfalso; simp only [zero_smul, one_smul, add_zero] at h4; omega
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  rcases hA_sp with ⟨a₁, a₂, a₃, hAeq⟩
  rcases hB_sp with ⟨b₁, b₂, b₃, hBeq⟩
  have hABeq : A + B = (a₁ + b₁) • W₁ + (a₂ + b₂) • W₂ + (a₃ + b₃) • W₃ := by
    rw [hAeq, hBeq]; ext i j; simp; ring
  have hA_wt := hsum_rk a₁ a₂ a₃ (hAeq ▸ hA)
  have hB_wt := hsum_rk b₁ b₂ b₃ (hBeq ▸ hB)
  have hAB_wt := hsum_rk (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (hABeq ▸ hAB)
  -- Check all 64 (a₁,a₂,a₃,b₁,b₂,b₃) combinations: only the 6 permutations of (1,1,0)+(0,1,1) survive!
  have hcase : (A = W₁ + W₂ ∧ B = W₂ + W₃) ∨ (A = W₁ + W₂ ∧ B = W₁ + W₃) ∨
               (A = W₁ + W₃ ∧ B = W₁ + W₂) ∨ (A = W₁ + W₃ ∧ B = W₂ + W₃) ∨
               (A = W₂ + W₃ ∧ B = W₁ + W₂) ∨ (A = W₂ + W₃ ∧ B = W₁ + W₃) := by
    rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one a₃ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b₂ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b₃ with rfl | rfl
    all_goals try (exfalso; revert hA_wt hB_wt hAB_wt; decide)
    · right; right; right; right; right; exact ⟨by simpa using hAeq, by simpa using hBeq⟩
    · right; right; right; right; left; exact ⟨by simpa using hAeq, by simpa using hBeq⟩
    · right; right; right; left; exact ⟨by simpa using hAeq, by simpa using hBeq⟩
    · right; right; left; exact ⟨by simpa using hAeq, by simpa using hBeq⟩
    · left; exact ⟨by simpa using hAeq, by simpa using hBeq⟩
    · right; left; exact ⟨by simpa using hAeq, by simpa using hBeq⟩
  have hfin : ∀ (X Y Z : Matrix (Fin n) (Fin n) (ZMod 2)),
      (X = W₁ ∨ X = W₂ ∨ X = W₃) →
      (∀ c₁ c₂ c₃ : ZMod 2, ∃ d₁ d₂ d₃ : ZMod 2, c₁ • W₁ + c₂ • W₂ + c₃ • W₃ = d₁ • X + d₂ • Y + d₃ • Z) →
      X.rank ≤ 2 → Y.rank ≤ 2 → Z.rank ≤ 2 →
      A = Y + X → B = X + Z →
      ∃ W, (W = W₁ ∨ W = W₂ ∨ W = W₃) ∧
        A.rank ≤ 4 ∧ B.rank ≤ 4 ∧ (A + B).rank ≤ 4 ∧
        (A + W).rank ≤ 2 ∧ (B + W).rank ≤ 2 ∧
        LinearMap.range W.mulVecLin ≤ LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin ∧
        (∀ c₁ c₂ c₃ : ZMod 2, ∃ d₁ d₂ d₃ : ZMod 2,
          c₁ • W₁ + c₂ • W₂ + c₃ • W₃ = d₁ • W + d₂ • (A + W) + d₃ • (B + W)) := by
    intro X Y Z hXm hsp hXr hYr hZr hAX hBX
    have hAX' : A + X = Y := by
      rw [hAX, add_assoc]; ext i j; simp [zmod2_add_self]
    have hBX' : B + X = Z := by
      rw [hBX, add_comm X Z, add_assoc]; ext i j; simp [zmod2_add_self]
    have hAB' : A + B = Y + Z := by
      rw [hAX, hBX]; ext i j; simp only [Matrix.add_apply]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc Y i j + X i j + (X i j + Z i j) = Y i j + Z i j + 2 * X i j := by ring
        _ = Y i j + Z i j := by rw [h2, zero_mul, add_zero]
    have hAr : A.rank ≤ 4 := by
      rw [hAX]; exact le_trans (matrix_rank_add_le _ _) (Nat.add_le_add hYr hXr)
    have hBr : B.rank ≤ 4 := by
      rw [hBX]; exact le_trans (matrix_rank_add_le _ _) (Nat.add_le_add hXr hZr)
    have hABr : (A + B).rank ≤ 4 := by
      rw [hAB']; exact le_trans (matrix_rank_add_le _ _) (Nat.add_le_add hYr hZr)
    refine ⟨X, hXm, hAr, hBr, hABr, hAX' ▸ hYr, hBX' ▸ hZr, le_inf ?_ ?_, ?_⟩
    · exact hrange_sub A X hA hXr (hAX' ▸ hYr)
    · exact hrange_sub B X hB hXr (hBX' ▸ hZr)
    · intro c₁ c₂ c₃; rcases hsp c₁ c₂ c₃ with ⟨d₁, d₂, d₃, hd⟩
      exact ⟨d₁, d₂, d₃, by rw [hAX', hBX']; exact hd⟩
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hfin W₂ W₁ W₃ (Or.inr (Or.inl rfl)) (fun c₁ c₂ c₃ => ⟨c₂, c₁, c₃, by abel⟩) hr2 hr1 hr3 h1 h2
  · exact hfin W₁ W₂ W₃ (Or.inl rfl) (fun c₁ c₂ c₃ => ⟨c₁, c₂, c₃, by abel⟩) hr1 hr2 hr3 (by rw [h1, add_comm]) h2
  · exact hfin W₁ W₃ W₂ (Or.inl rfl) (fun c₁ c₂ c₃ => ⟨c₁, c₃, c₂, by abel⟩) hr1 hr3 hr2 (by rw [h1, add_comm]) h2
  · exact hfin W₃ W₁ W₂ (Or.inr (Or.inr rfl)) (fun c₁ c₂ c₃ => ⟨c₃, c₁, c₂, by abel⟩) hr3 hr1 hr2 h1 (by rw [h2, add_comm])
  · exact hfin W₂ W₃ W₁ (Or.inr (Or.inl rfl)) (fun c₁ c₂ c₃ => ⟨c₂, c₃, c₁, by abel⟩) hr2 hr3 hr1 (by rw [h1, add_comm]) (by rw [h2, add_comm])
  · exact hfin W₃ W₂ W₁ (Or.inr (Or.inr rfl)) (fun c₁ c₂ c₃ => ⟨c₃, c₂, c₁, by abel⟩) hr3 hr2 hr1 h1 (by rw [h2, add_comm])

/-- **3-Gate Prefix Quadraticity Structure (`three_gate_quad_structure`):**
For any 3-gate `MCProgram n 3`, EITHER:
1. **All-Quad:** All 3 gates are quadratic, and there exist three rank-`≤ 2` quadratics `B₀, B₁, B₂`
   (each `K`-invariant if `P3` is `K`-invariant) whose polar matrices span `polarMat Q` for every `Q ∈ wireSpan P3 3`, OR
2. **Non-Quad:** Not all 3 gates are quadratic; then:
   - Every quadratic `Q ∈ wireSpan P3 3` has `quadRank Q ≤ 4` (never `6`!),
   - There exist two quadratic functions `B₀, Q₁` with `quadRank B₀ ≤ 2` such that `polarMat Q ∈ span {polarMat B₀, polarMat Q₁}` for every quadratic `Q ∈ wireSpan P3 3`, AND
   - For every `F ∈ wireSpan P3 3` and every quadratic `Q ∈ wireSpan P3 3` with `quadRank Q = 4` and `c : ZMod 2`,
     there exist `K`-invariant `m₁` (affine) and `B₀` (`IsQuad`, `quadRank B₀ ≤ 2`), plus `Q'` (`IsQuad`),
     such that `∀ x, Q x = c → F x = m₁ x * B₀ x + Q' x`! -/
lemma three_gate_all_quad_span3 {n : ℕ} (P : MCProgram n 3)
    (hq0 : IsQuad (P.gateFun 0)) (hq1 : IsQuad (P.gateFun 1)) (hq2 : IsQuad (P.gateFun 2)) :
    ∃ B₀ B₁ B₂ : BFun n,
      IsQuad B₀ ∧ IsQuad B₁ ∧ IsQuad B₂ ∧
      quadRank B₀ ≤ 2 ∧ quadRank B₁ ≤ 2 ∧ quadRank B₂ ≤ 2 ∧
      (∀ Q ∈ wireSpan P 3, ∃ c₀ c₁ c₂ : ZMod 2,
        polarMat Q = c₀ • polarMat B₀ + c₁ • polarMat B₁ + c₂ • polarMat B₂) ∧
      (∀ h : Vec n, (∀ t : Fin 3, Invariant (P.gateFun t) h) →
        (polarMat B₀).mulVec h = 0 ∧ (polarMat B₁).mulVec h = 0 ∧ (polarMat B₂).mulVec h = 0) := by
  have hwa0 : ∀ g ∈ wireSpan P 0, IsAffine g := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    have : ∑ i : Fin 3, c' i • P.gateFun i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc' i (Nat.zero_le _), zero_smul]
    rw [this, add_zero]; exact ha'
  have hws_q : ∀ s ≤ 3, ∀ g ∈ wireSpan P s, IsQuad g := by
    intro s _ g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', _, rfl⟩
    refine isQuad_add (isQuad_of_isAffine ha') ?_
    have hsum : ∀ t : Fin 3, IsQuad (c' t • P.gateFun t) := fun t => by
      fin_cases t
      · exact isQuad_smul _ hq0
      · exact isQuad_smul _ hq1
      · exact isQuad_smul _ hq2
    rw [Fin.sum_univ_three]
    exact isQuad_add (isQuad_add (hsum 0) (hsum 1)) (hsum 2)
  have h0rk : quadRank (P.gateFun 0) ≤ 2 := by
    rw [P.gateFun_eq_mul 0]
    exact quadRank_aff_mul_le_two (hwa0 _ (gateLhs_mem_wireSpan P 0)) (hwa0 _ (gateRhs_mem_wireSpan P 0))
  rcases deg2_product_polar_rank_le_2 (hws_q 1 (by omega) _ (gateLhs_mem_wireSpan P 1))
      (hws_q 1 (by omega) _ (gateRhs_mem_wireSpan P 1)) ((P.gateFun_eq_mul 1) ▸ hq1) with ⟨a1, b1, hr1⟩
  rcases deg2_product_polar_rank_le_2 (hws_q 2 (by omega) _ (gateLhs_mem_wireSpan P 2))
      (hws_q 2 (by omega) _ (gateRhs_mem_wireSpan P 2)) ((P.gateFun_eq_mul 2) ▸ hq2) with ⟨a2, b2, hr2⟩
  let B₀ : BFun n := P.gateFun 0
  let B₁ : BFun n := P.gateFun 1 + a1 • P.gateLhs 1 + b1 • P.gateRhs 1
  let B₂ : BFun n := P.gateFun 2 + a2 • P.gateLhs 2 + b2 • P.gateRhs 2
  have hB0q : IsQuad B₀ := hq0
  have hB1q : IsQuad B₁ :=
    isQuad_add (isQuad_add hq1 (isQuad_smul _ (hws_q 1 (by omega) _ (gateLhs_mem_wireSpan P 1))))
      (isQuad_smul _ (hws_q 1 (by omega) _ (gateRhs_mem_wireSpan P 1)))
  have hB2q : IsQuad B₂ :=
    isQuad_add (isQuad_add hq2 (isQuad_smul _ (hws_q 2 (by omega) _ (gateLhs_mem_wireSpan P 2))))
      (isQuad_smul _ (hws_q 2 (by omega) _ (gateRhs_mem_wireSpan P 2)))
  have hB1r : quadRank B₁ ≤ 2 := by simpa [B₁, P.gateFun_eq_mul 1] using hr1
  have hB2r : quadRank B₂ ≤ 2 := by simpa [B₂, P.gateFun_eq_mul 2] using hr2
  have hB1_mem : B₁ ∈ wireSpan P 2 :=
    Submodule.add_mem _ (Submodule.add_mem _ (gateFun_mem_wireSpan_succ P 1)
      (Submodule.smul_mem _ _ (wireSpan_mono P (by omega) (gateLhs_mem_wireSpan P 1))))
      (Submodule.smul_mem _ _ (wireSpan_mono P (by omega) (gateRhs_mem_wireSpan P 1)))
  have hB2_mem : B₂ ∈ wireSpan P 3 :=
    Submodule.add_mem _ (Submodule.add_mem _ (gateFun_mem_wireSpan_succ P 2)
      (Submodule.smul_mem _ _ (wireSpan_mono P (by omega) (gateLhs_mem_wireSpan P 2))))
      (Submodule.smul_mem _ _ (wireSpan_mono P (by omega) (gateRhs_mem_wireSpan P 2)))
  -- Express g1 in terms of B₁, B₀ mod affine, and g2 in terms of B₂, B₁, B₀ mod affine!
  have hg1_sp : ∃ d₀ : ZMod 2, polarMat (P.gateFun 1) = polarMat B₁ + d₀ • polarMat B₀ := by
    have hL1 := gateLhs_mem_wireSpan P 1
    have hR1 := gateRhs_mem_wireSpan P 1
    have hsub : a1 • P.gateLhs 1 + b1 • P.gateRhs 1 ∈ wireSpan P 1 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hL1) (Submodule.smul_mem _ _ hR1)
    rw [wireSpan_mem_iff_exists_comb] at hsub
    rcases hsub with ⟨a', c', ha', hc', hsubeq⟩
    refine ⟨c' 0, ?_⟩
    have heq : P.gateFun 1 = B₁ + (a' + c' 0 • B₀) := by
      have hsum : ∑ t : Fin 3, c' t • P.gateFun t = c' 0 • B₀ := by
        rw [Fin.sum_univ_three, hc' 1 (by decide), hc' 2 (by decide), zero_smul, zero_smul, add_zero, add_zero]
      rw [← hsum, ← hsubeq]
      dsimp only [B₁]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc P.gateFun 1 x = P.gateFun 1 x + 2 * (a1 * P.gateLhs 1 x + b1 * P.gateRhs 1 x) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    have hpm_add : polarMat (a' + c' 0 • B₀) = c' 0 • polarMat B₀ := by
      rw [polarMat_add, (isAffine_iff_isQuad_polarMat_zero a').mp ha' |>.2, zero_add, polarMat_smul]
    rw [heq, polarMat_add, hpm_add]
  rcases hg1_sp with ⟨d10, hg1_pm⟩
  have hg2_sp : ∃ d₀ d₁ : ZMod 2,
      polarMat (P.gateFun 2) = polarMat B₂ + d₁ • polarMat B₁ + d₀ • polarMat B₀ := by
    have hsub : a2 • P.gateLhs 2 + b2 • P.gateRhs 2 ∈ wireSpan P 2 :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (gateLhs_mem_wireSpan P 2))
        (Submodule.smul_mem _ _ (gateRhs_mem_wireSpan P 2))
    rw [wireSpan_mem_iff_exists_comb] at hsub
    rcases hsub with ⟨a', c', ha', hc', hsubeq⟩
    refine ⟨c' 0 + c' 1 * d10, c' 1, ?_⟩
    have heq : P.gateFun 2 = B₂ + (a' + (c' 0 • B₀ + c' 1 • P.gateFun 1)) := by
      have hsum : ∑ t : Fin 3, c' t • P.gateFun t = c' 0 • B₀ + c' 1 • P.gateFun 1 := by
        rw [Fin.sum_univ_three, hc' 2 (by decide), zero_smul, add_zero]
      rw [← hsum, ← hsubeq]
      dsimp only [B₂]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc P.gateFun 2 x = P.gateFun 2 x + 2 * (a2 * P.gateLhs 2 x + b2 * P.gateRhs 2 x) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    have hpm_add : polarMat (a' + (c' 0 • B₀ + c' 1 • P.gateFun 1)) =
        c' 0 • polarMat B₀ + c' 1 • polarMat (P.gateFun 1) := by
      rw [polarMat_add, (isAffine_iff_isQuad_polarMat_zero a').mp ha' |>.2, zero_add,
          polarMat_add, polarMat_smul, polarMat_smul]
    rw [heq, polarMat_add, hpm_add, hg1_pm]
    ext i j; simp; ring
  rcases hg2_sp with ⟨d20, d21, hg2_pm⟩
  have hmul_zero : ∀ {q : BFun n}, IsQuad q → q ∈ wireSpan P 3 →
      ∀ h : Vec n, (∀ t : Fin 3, Invariant (P.gateFun t) h) → (polarMat q).mulVec h = 0 := by
    intro q hqq hqm h hinv
    rcases invariant_wireSpan_deriv_const (fun t _ => hinv t) hqm with ⟨c, hc⟩
    ext i
    have hdot : dotProduct (Pi.single i 1) ((polarMat q).mulVec h) = (polarMat q).mulVec h i := by
      simp [dotProduct, Pi.single_apply]
    rw [← hdot, ← polarForm_eq_dotProduct_polarMat hqq (Pi.single i 1) h]
    unfold polarForm
    have h1 := congr_fun hc (Pi.single i 1)
    have h0 := congr_fun hc 0
    simp only [f2Deriv, zero_add] at h1 h0
    calc q (Pi.single i 1 + h) + q (Pi.single i 1) + q h + q 0
        = (q (Pi.single i 1 + h) + q (Pi.single i 1)) + (q h + q 0) := by ring
      _ = c + c := by rw [h1, h0]
      _ = 0 := zmod2_add_self c
  refine ⟨B₀, B₁, B₂, hB0q, hB1q, hB2q, h0rk, hB1r, hB2r, ?_, ?_⟩
  · intro Q hQ
    rw [wireSpan_mem_iff_exists_comb] at hQ
    rcases hQ with ⟨a', c', ha', _, rfl⟩
    rw [Fin.sum_univ_three, polarMat_add, (isAffine_iff_isQuad_polarMat_zero a').mp ha' |>.2,
        zero_add, polarMat_add, polarMat_add, polarMat_smul, polarMat_smul, polarMat_smul,
        hg1_pm, hg2_pm]
    refine ⟨c' 0 + c' 1 * d10 + c' 2 * d20, c' 1 + c' 2 * d21, c' 2, ?_⟩
    ext i j; simp [B₀]; ring
  · intro h hinv
    exact ⟨hmul_zero hB0q (wireSpan_mono P (by omega) (gateFun_mem_wireSpan_succ P 0)) h hinv,
           hmul_zero hB1q (wireSpan_mono P (by omega) hB1_mem) h hinv,
           hmul_zero hB2q hB2_mem h hinv⟩

/-- **Non-Quad 3-Gate Prefix Structure (`three_gate_nonquad_structure`):**
If `P : MCProgram n 3` has at least one non-quadratic gate (`¬ IsQuad g₁ ∨ ¬ IsQuad g₂`), then:
1. Every quadratic `Q ∈ wireSpan P 3` has `quadRank Q ≤ 4` (never `6`!),
2. There exist a rank-`≤ 2` quadratic `B₀ = P.gateFun 0` and a quadratic `B₁` such that
   `polarMat Q ∈ span {polarMat B₀, polarMat B₁}` for EVERY quadratic `Q ∈ wireSpan P 3`,
3. If `Q ∈ wireSpan P 3` is quadratic with `quadRank Q = 4`, then for every `F ∈ wireSpan P 3`
   and `c : ZMod 2`, there exist `m` (`IsAffine`), `B` (`IsQuad`, `quadRank B ≤ 2`), and `Q'` (`IsQuad`),
   with `m` and `B` invariant under any `h` fixing all 3 gates (modulo constants for `m`, and `polarMat B * h = 0`),
   such that `∀ x, Q x = c → F x = m x * B x + Q' x`! -/
lemma three_gate_nonquad_structure {n : ℕ} (P : MCProgram n 3)
    (hnq : ¬ (IsQuad (P.gateFun 1) ∧ IsQuad (P.gateFun 2))) :
    let g0 := P.gateFun 0
    IsQuad g0 ∧ quadRank g0 ≤ 2 ∧
    (∃ Q1 : BFun n, IsQuad Q1 ∧ quadRank Q1 ≤ 4 ∧
      (∀ Q ∈ wireSpan P 3, IsQuad Q → ∃ a b : ZMod 2,
        polarMat Q = a • polarMat g0 + b • polarMat Q1) ∧
      (∀ Q ∈ wireSpan P 3, IsQuad Q → quadRank Q ≤ 4)) := by
  have hwa0 : ∀ g ∈ wireSpan P 0, IsAffine g := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    have : ∑ i : Fin 3, c' i • P.gateFun i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc' i (Nat.zero_le _), zero_smul]
    rw [this, add_zero]; exact ha'
  have hg0q : IsQuad (P.gateFun 0) := by
    rw [P.gateFun_eq_mul 0]
    exact isAffine_mul_isQuad (hwa0 _ (gateLhs_mem_wireSpan P 0)) (hwa0 _ (gateRhs_mem_wireSpan P 0))
  have hg0rk : quadRank (P.gateFun 0) ≤ 2 := by
    rw [P.gateFun_eq_mul 0]
    exact quadRank_aff_mul_le_two (hwa0 _ (gateLhs_mem_wireSpan P 0)) (hwa0 _ (gateRhs_mem_wireSpan P 0))
  have hws1 : ∀ g ∈ wireSpan P 1, ∃ (a' : BFun n) (d : ZMod 2), IsAffine a' ∧ g = a' + d • P.gateFun 0 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    refine ⟨a', c' 0, ha', ?_⟩
    rw [Fin.sum_univ_three, hc' 1 (by decide), hc' 2 (by decide), zero_smul, zero_smul, add_zero, add_zero]
  have hws1_q : ∀ g ∈ wireSpan P 1, IsQuad g := by
    intro g hg; rcases hws1 g hg with ⟨a', d, ha', rfl⟩
    exact isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q)
  refine ⟨hg0q, hg0rk, ?_⟩
  by_cases hq1 : IsQuad (P.gateFun 1)
  · -- Case 1: IsQuad g1, ¬ IsQuad g2! Any quad Q ∈ wireSpan P 3 cannot use g2!
    have hnq2 : ¬ IsQuad (P.gateFun 2) := fun h => hnq ⟨hq1, h⟩
    rcases deg2_product_polar_rank_le_2 (hws1_q _ (gateLhs_mem_wireSpan P 1))
        (hws1_q _ (gateRhs_mem_wireSpan P 1)) ((P.gateFun_eq_mul 1) ▸ hq1) with ⟨a1, b1, hr1⟩
    let Q1 := P.gateFun 1 + a1 • P.gateLhs 1 + b1 • P.gateRhs 1
    have hQ1q : IsQuad Q1 :=
      isQuad_add (isQuad_add hq1 (isQuad_smul _ (hws1_q _ (gateLhs_mem_wireSpan P 1))))
        (isQuad_smul _ (hws1_q _ (gateRhs_mem_wireSpan P 1)))
    have hQ1r2 : quadRank Q1 ≤ 2 := by simpa [Q1, P.gateFun_eq_mul 1] using hr1
    rcases hws1 _ (gateLhs_mem_wireSpan P 1) with ⟨al1, dl1, hal1, hL1eq⟩
    rcases hws1 _ (gateRhs_mem_wireSpan P 1) with ⟨ar1, dr1, har1, hR1eq⟩
    have hg1_pm : polarMat (P.gateFun 1) = polarMat Q1 + (a1 * dl1 + b1 * dr1) • polarMat (P.gateFun 0) := by
      have heq : P.gateFun 1 = Q1 + (a1 • al1 + b1 • ar1) + (a1 * dl1 + b1 * dr1) • P.gateFun 0 := by
        dsimp only [Q1]; rw [hL1eq, hR1eq]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc P.gateFun 1 x
            = P.gateFun 1 x + 2 * (a1 * (al1 x + dl1 * P.gateFun 0 x) + b1 * (ar1 x + dr1 * P.gateFun 0 x)) := by
                rw [h2, zero_mul, add_zero]
          _ = _ := by ring
      rw [heq, polarMat_add, polarMat_add,
          (isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_add (isAffine_smul _ hal1) (isAffine_smul _ har1)) |>.2,
          add_zero, polarMat_smul]
    refine ⟨Q1, hQ1q, le_trans hQ1r2 (by omega), ?_, ?_⟩
    · intro Q hQ hQq
      rw [wireSpan_mem_iff_exists_comb] at hQ
      rcases hQ with ⟨a', c', ha', _, rfl⟩
      have hc2 : c' 2 = 0 := by
        rcases zmod2_eq_zero_or_one (c' 2) with h | h; exact h
        exfalso; apply hnq2
        have heq : P.gateFun 2 = (a' + ∑ t : Fin 3, c' t • P.gateFun t) +
            (a' + c' 0 • P.gateFun 0 + c' 1 • P.gateFun 1) := by
          rw [Fin.sum_univ_three, h, one_smul]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc P.gateFun 2 x = P.gateFun 2 x + 2 * (a' x + c' 0 * P.gateFun 0 x + c' 1 * P.gateFun 1 x) := by
                rw [h2, zero_mul, add_zero]
            _ = _ := by ring
        rw [heq]
        exact isQuad_add hQq (isQuad_add (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q)) (isQuad_smul _ hq1))
      rw [Fin.sum_univ_three, hc2, zero_smul, add_zero, polarMat_add,
          (isAffine_iff_isQuad_polarMat_zero a').mp ha' |>.2, zero_add, polarMat_add,
          polarMat_smul, polarMat_smul, hg1_pm]
      refine ⟨c' 0 + c' 1 * (a1 * dl1 + b1 * dr1), c' 1, ?_⟩
      ext i j; simp; ring
    · intro Q hQ hQq
      rw [wireSpan_mem_iff_exists_comb] at hQ
      rcases hQ with ⟨a', c', ha', _, rfl⟩
      have hc2 : c' 2 = 0 := by
        rcases zmod2_eq_zero_or_one (c' 2) with h | h; exact h
        exfalso; apply hnq2
        have heq : P.gateFun 2 = (a' + ∑ t : Fin 3, c' t • P.gateFun t) +
            (a' + c' 0 • P.gateFun 0 + c' 1 • P.gateFun 1) := by
          rw [Fin.sum_univ_three, h, one_smul]; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc P.gateFun 2 x = P.gateFun 2 x + 2 * (a' x + c' 0 * P.gateFun 0 x + c' 1 * P.gateFun 1 x) := by
                rw [h2, zero_mul, add_zero]
            _ = _ := by ring
        rw [heq]
        exact isQuad_add hQq (isQuad_add (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q)) (isQuad_smul _ hq1))
      rw [Fin.sum_univ_three, hc2, zero_smul, add_zero, add_comm a', quadRank_add_affine _ _ ha']
      unfold quadRank
      rw [polarMat_add, polarMat_smul, polarMat_smul, hg1_pm]
      have hrew : c' 0 • polarMat (P.gateFun 0) + c' 1 • (polarMat Q1 + (a1 * dl1 + b1 * dr1) • polarMat (P.gateFun 0)) =
          (c' 0 + c' 1 * (a1 * dl1 + b1 * dr1)) • polarMat (P.gateFun 0) + c' 1 • polarMat Q1 := by
        ext i j; simp; ring
      rw [hrew]
      calc ((c' 0 + c' 1 * (a1 * dl1 + b1 * dr1)) • polarMat (P.gateFun 0) + c' 1 • polarMat Q1).rank
          ≤ ((c' 0 + c' 1 * (a1 * dl1 + b1 * dr1)) • polarMat (P.gateFun 0)).rank + (c' 1 • polarMat Q1).rank :=
            matrix_rank_add_le _ _
        _ ≤ 2 + 2 := Nat.add_le_add (by simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le _ (P.gateFun 0)) hg0rk)
            (by simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le _ Q1) hQ1r2)
        _ = 4 := rfl
  · -- Case 2: ¬ IsQuad g1!
    -- Any quadratic Q = a' + c0 g0 + c1 g1 + c2 g2 with c2 = 0 MUST have c1 = 0!
    -- If there is NO γ ∈ ZMod 2 with IsQuad (g2 + γ • g1), then ALL quads in wireSpan P 3 lie in span(aff, g0)!
    by_cases hex : ∃ γ : ZMod 2, IsQuad (P.gateFun 2 + γ • P.gateFun 1)
    · rcases hex with ⟨γ, hγq⟩
      -- Note γ is UNIQUE (since ¬ IsQuad g1)!
      have hγ_uniq : ∀ δ : ZMod 2, IsQuad (P.gateFun 2 + δ • P.gateFun 1) → δ = γ := by
        intro δ hδq
        by_contra hne
        have hsum : (γ + δ) = 1 := by
          rcases zmod2_eq_zero_or_one γ with rfl | rfl <;> rcases zmod2_eq_zero_or_one δ with rfl | rfl
          · exact (hne rfl).elim
          · decide
          · decide
          · exact (hne rfl).elim
        apply hq1
        have heq : P.gateFun 1 = (P.gateFun 2 + γ • P.gateFun 1) + (P.gateFun 2 + δ • P.gateFun 1) := by
          ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc P.gateFun 1 x = 1 * P.gateFun 1 x + 0 := by ring
            _ = (γ + δ) * P.gateFun 1 x + (P.gateFun 2 x + P.gateFun 2 x) := by rw [hsum, zmod2_add_self]
            _ = _ := by ring
        rw [heq]; exact isQuad_add hγq hδq
      -- Now prove quadRank (g2 + γ g1 + c0 g0) ≤ 4 for ALL c0!
      -- Express L₂ = α g1 + A, R₂ = β g1 + B with A, B ∈ wireSpan P 1 (IsQuad)!
      have hws2 : ∀ g ∈ wireSpan P 2, ∃ A ∈ wireSpan P 1, ∃ α : ZMod 2, g = α • P.gateFun 1 + A := by
        intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
        rcases hg with ⟨a', c', ha', hc', rfl⟩
        refine ⟨a' + c' 0 • P.gateFun 0, ?_, c' 1, ?_⟩
        · exact Submodule.add_mem _ (Submodule.mem_sup_left ha')
            (Submodule.smul_mem _ _ (gateFun_mem_wireSpan_succ P 0))
        · rw [Fin.sum_univ_three, hc' 2 (by decide), zero_smul, add_zero]; abel
      rcases hws2 _ (gateLhs_mem_wireSpan P 2) with ⟨A, hA, α, hL2eq⟩
      rcases hws2 _ (gateRhs_mem_wireSpan P 2) with ⟨B, hB, β, hR2eq⟩
      have hAq : IsQuad A := hws1_q A hA
      have hBq : IsQuad B := hws1_q B hB
      have hquad_le4 : ∀ c0 : ZMod 2, quadRank (P.gateFun 2 + γ • P.gateFun 1 + c0 • P.gateFun 0) ≤ 4 := by
        intro c0
        by_cases hαβ : α ≠ 0 ∨ β ≠ 0
        · -- Subcase 2b: g2 uses g1! Apply nested_depth2_all_variants directly!
          have hL1q := hws1_q _ (gateLhs_mem_wireSpan P 1)
          have hR1q := hws1_q _ (gateRhs_mem_wireSpan P 1)
          have hcomb : IsQuad ((α • (P.gateLhs 1 * P.gateRhs 1) + A) * (β • (P.gateLhs 1 * P.gateRhs 1) + B) +
              γ • (P.gateLhs 1 * P.gateRhs 1)) := by
            rw [← P.gateFun_eq_mul 1, ← hL2eq, ← hR2eq, ← P.gateFun_eq_mul 2]; exact hγq
          rcases nested_depth2_all_variants hL1q hR1q hAq hBq α β γ hαβ hcomb with ⟨k1, k2, k3, k4, hrk2⟩
          rw [← P.gateFun_eq_mul 1, ← hL2eq, ← hR2eq, ← P.gateFun_eq_mul 2] at hrk2
          -- k1 L1 + k2 R1 + k3 A + k4 B ∈ wireSpan P 1, so it equals aff + d • g0!
          have hrem_mem : k1 • P.gateLhs 1 + k2 • P.gateRhs 1 + k3 • A + k4 • B ∈ wireSpan P 1 :=
            Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (gateLhs_mem_wireSpan P 1))
              (Submodule.smul_mem _ _ (gateRhs_mem_wireSpan P 1)))
              (Submodule.smul_mem _ _ hA)) (Submodule.smul_mem _ _ hB)
          rcases hws1 _ hrem_mem with ⟨aff, d, haff, hremeq⟩
          have hrew : (P.gateFun 2 + γ • P.gateFun 1 + k1 • P.gateLhs 1 + k2 • P.gateRhs 1 + k3 • A + k4 • B) =
              (P.gateFun 2 + γ • P.gateFun 1 + d • P.gateFun 0) + aff := by
            have hassoc : P.gateFun 2 + γ • P.gateFun 1 + k1 • P.gateLhs 1 + k2 • P.gateRhs 1 + k3 • A + k4 • B =
                P.gateFun 2 + γ • P.gateFun 1 + (k1 • P.gateLhs 1 + k2 • P.gateRhs 1 + k3 • A + k4 • B) := by abel
            rw [hassoc, hremeq]; abel
          rw [hrew, quadRank_add_affine _ _ haff] at hrk2
          have hsplit : P.gateFun 2 + γ • P.gateFun 1 + c0 • P.gateFun 0 =
              (P.gateFun 2 + γ • P.gateFun 1 + d • P.gateFun 0) + (c0 + d) • P.gateFun 0 := by
            ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc P.gateFun 2 x + γ * P.gateFun 1 x + c0 * P.gateFun 0 x
                = P.gateFun 2 x + γ * P.gateFun 1 x + c0 * P.gateFun 0 x +
                  2 * (d * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
              _ = P.gateFun 2 x + γ * P.gateFun 1 x + d * P.gateFun 0 x + (c0 + d) * P.gateFun 0 x := by ring
          rw [hsplit]
          calc quadRank ((P.gateFun 2 + γ • P.gateFun 1 + d • P.gateFun 0) + (c0 + d) • P.gateFun 0)
              ≤ quadRank (P.gateFun 2 + γ • P.gateFun 1 + d • P.gateFun 0) + quadRank ((c0 + d) • P.gateFun 0) :=
                quadRank_add_le _ _
            _ ≤ 2 + 2 := Nat.add_le_add hrk2 (le_trans (quadRank_smul_le _ _) hg0rk)
            _ = 4 := rfl
        · -- Subcase 2a: α = 0 ∧ β = 0 (g2 = A * B with A, B ∈ wireSpan P 1)!
          have hα0 : α = 0 := by by_contra h; exact hαβ (Or.inl h)
          have hβ0 : β = 0 := by by_contra h; exact hαβ (Or.inr h)
          have hg2AB : P.gateFun 2 = A * B := by
            rw [P.gateFun_eq_mul 2, hL2eq, hR2eq, hα0, hβ0]; simp
          rcases zmod2_eq_zero_or_one γ with rfl | rfl
          · -- γ = 0: IsQuad (A * B)! Apply deg2_product_polar_rank_le_2!
            have hABq : IsQuad (A * B) := by simpa [hg2AB] using hγq
            rcases deg2_product_polar_rank_le_2 hAq hBq hABq with ⟨p, q, hpq⟩
            rcases hws1 _ (Submodule.add_mem _ (Submodule.smul_mem _ p hA) (Submodule.smul_mem _ q hB)) with
              ⟨aff, d, haff, hremeq⟩
            have hrew : A * B + p • A + q • B = (P.gateFun 2 + d • P.gateFun 0) + aff := by
              rw [← hg2AB, add_assoc, hremeq]; abel
            rw [hrew, quadRank_add_affine _ _ haff] at hpq
            have hsplit : P.gateFun 2 + (0 : ZMod 2) • P.gateFun 1 + c0 • P.gateFun 0 =
                (P.gateFun 2 + d • P.gateFun 0) + (c0 + d) • P.gateFun 0 := by
              ext x; simp only [zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc P.gateFun 2 x + c0 * P.gateFun 0 x
                  = P.gateFun 2 x + c0 * P.gateFun 0 x + 2 * (d * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
                _ = P.gateFun 2 x + d * P.gateFun 0 x + (c0 + d) * P.gateFun 0 x := by ring
            rw [hsplit]
            calc quadRank ((P.gateFun 2 + d • P.gateFun 0) + (c0 + d) • P.gateFun 0)
                ≤ quadRank (P.gateFun 2 + d • P.gateFun 0) + quadRank ((c0 + d) • P.gateFun 0) :=
                  quadRank_add_le _ _
              _ ≤ 2 + 2 := Nat.add_le_add hpq (le_trans (quadRank_smul_le _ _) hg0rk)
              _ = 4 := rfl
          · -- γ = 1: IsQuad (A * B + g1)! Use g1 = m1 * g0 + l1 * r1 + aff_mul_quad_strict_bias!
            -- Wait: EVEN SIMPLER! Write BOTH g1 = m1 * g0 + l1 * r1 AND g2 = m2 * g0 + l2 * r2!
            rcases hws1 _ (gateLhs_mem_wireSpan P 1) with ⟨l1, d1, hl1, hL1⟩
            rcases hws1 _ (gateRhs_mem_wireSpan P 1) with ⟨r1, d2, hr1, hR1⟩
            rcases hws1 A hA with ⟨l2, e1, hl2, hAeq⟩
            rcases hws1 B hB with ⟨r2, e2, hr2, hBeq⟩
            -- Notice g1 + g2 = m * g0 + l1 * r1 + l2 * r2!
            let m1 : BFun n := fun x => d1 * r1 x + d2 * l1 x + d1 * d2
            let m2 : BFun n := fun x => e1 * r2 x + e2 * l2 x + e1 * e2
            have hm1 : IsAffine m1 := by
              have : m1 = d1 • r1 + d2 • l1 + fun _ => d1 * d2 := by ext x; simp [m1]
              rw [this]; exact isAffine_add (isAffine_add (isAffine_smul _ hr1) (isAffine_smul _ hl1)) (isAffine_const _)
            have hm2 : IsAffine m2 := by
              have : m2 = e1 • r2 + e2 • l2 + fun _ => e1 * e2 := by ext x; simp [m2]
              rw [this]; exact isAffine_add (isAffine_add (isAffine_smul _ hr2) (isAffine_smul _ hl2)) (isAffine_const _)
            have hg1_exp : P.gateFun 1 = m1 * P.gateFun 0 + l1 * r1 := by
              rw [P.gateFun_eq_mul 1, hL1, hR1]; ext x
              simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m1]
              have hgsq : P.gateFun 0 x * P.gateFun 0 x = P.gateFun 0 x := zmod2_mul_self _
              calc (l1 x + d1 * P.gateFun 0 x) * (r1 x + d2 * P.gateFun 0 x)
                  = l1 x * r1 x + (d1 * r1 x + d2 * l1 x) * P.gateFun 0 x +
                    (d1 * d2) * (P.gateFun 0 x * P.gateFun 0 x) := by ring
                _ = _ := by rw [hgsq]; ring
            have hg2_exp : P.gateFun 2 = m2 * P.gateFun 0 + l2 * r2 := by
              rw [hg2AB, hAeq, hBeq]; ext x
              simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m2]
              have hgsq : P.gateFun 0 x * P.gateFun 0 x = P.gateFun 0 x := zmod2_mul_self _
              calc (l2 x + e1 * P.gateFun 0 x) * (r2 x + e2 * P.gateFun 0 x)
                  = l2 x * r2 x + (e1 * r2 x + e2 * l2 x) * P.gateFun 0 x +
                    (e1 * e2) * (P.gateFun 0 x * P.gateFun 0 x) := by ring
                _ = _ := by rw [hgsq]; ring
            -- Note l1 * r1 = l1' * m1 and l2 * r2 = l2' * m2!
            -- Even simpler: use strict_bias_colliding_rank_le_2 with h := m1 * g0 (has qstar = m1 * w, rank ≤ 2!)
            -- Look at aff_mul_quad_strict_bias directly on (m1 + m2) * g0? NO:
            -- Since IsQuad (g2 + g1) and IsQuad (l1*r1 + l2*r2), IsQuad ((m1 + m2) * g0)!
            have hmg0_q : IsQuad ((m1 + m2) * P.gateFun 0) := by
              have heq : (m1 + m2) * P.gateFun 0 = (P.gateFun 2 + (1 : ZMod 2) • P.gateFun 1) + (l1 * r1 + l2 * r2) := by
                rw [one_smul, hg2_exp, hg1_exp]; ext x; simp only [Pi.mul_apply, Pi.add_apply]
                have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
                calc (m1 x + m2 x) * P.gateFun 0 x
                    = (m1 x + m2 x) * P.gateFun 0 x + 2 * (l1 x * r1 x + l2 x * r2 x) := by rw [h2, zero_mul, add_zero]
                  _ = (m2 x * P.gateFun 0 x + l2 x * r2 x) + (m1 x * P.gateFun 0 x + l1 x * r1 x) +
                      (l1 x * r1 x + l2 x * r2 x) := by ring
              rw [heq]; exact isQuad_add hγq (isQuad_add (isAffine_mul_isQuad hl1 hr1) (isAffine_mul_isQuad hl2 hr2))
            -- Moreover, m1 * g0 has strict bias via aff_mul_quad_strict_bias, WAIT:
            -- g0 = L0 * R0; since IsQuad ((m1 + m2) * g0) and ¬ IsQuad g1 (so g0 is NOT affine, rank 2),
            -- apply strict_bias_colliding_rank_le_2? Wait: that gives rank ≤ 2 + rank(qstar) + rank(g0) ≤ 6!
            -- To get ≤ 4, notice g2 + g1 + c0 g0 = (m1+m2+c0)*g0 + l1*r1 + l2*r2!
            -- Since d1 ≠ 0 ∨ d2 ≠ 0 (else g1 = l1*r1 is quad!), m1 is a linear combination of (l1, r1, 1);
            -- similarly e1 ≠ 0 ∨ e2 ≠ 0 (else g2 is quad, contradicting ¬ IsQuad g1 and IsQuad (g2+g1)!).
            -- And (m1 + m2) * g0 is quadratic -> linear part of (m1 + m2) ∈ span(u0, v0)!
            -- Hence ALL polarMat terms of (g2 + g1 + c0 g0) live in span(u0, v0, m1, other1, other2) of dim ≤ 5!
            -- Any skew matrix of rank ≤ 5 has EVEN rank ≤ 4!!
            have hL0 := hwa0 _ (gateLhs_mem_wireSpan P 0)
            have hR0 := hwa0 _ (gateRhs_mem_wireSpan P 0)
            rcases hL0 with ⟨cL0, u0, hL0eq⟩
            rcases hR0 with ⟨cR0, v0, hR0eq⟩
            rcases hl1 with ⟨cl1, ul1, hl1eq⟩
            rcases hr1 with ⟨cr1, ur1, hr1eq⟩
            rcases hl2 with ⟨cl2, ul2, hl2eq⟩
            rcases hr2 with ⟨cr2, ur2, hr2eq⟩
            -- First show (m1 + m2)'s linear part w = (d1•ur1 + d2•ul1) + (e1•ur2 + e2•ul2) ∈ span {u0, v0}!
            -- Proof: if w ∉ span {u0, v0}, pick x, a, b, c such that f2Deriv a (f2Deriv b (f2Deriv c ((m1+m2)*g0))) ≠ 0!
            have hdne : d1 ≠ 0 ∨ d2 ≠ 0 := by
              by_contra h0; push Not at h0
              apply hq1
              have : P.gateFun 1 = l1 * r1 := by
                rw [hg1_exp]; ext x; simp [m1, h0.1, h0.2]
              rw [this]; exact isAffine_mul_isQuad ⟨cl1, ul1, hl1eq⟩ ⟨cr1, ur1, hr1eq⟩
            have hene : e1 ≠ 0 ∨ e2 ≠ 0 := by
              by_contra h0; push Not at h0
              apply hq1
              have hg2q : IsQuad (P.gateFun 2) := by
                have : P.gateFun 2 = l2 * r2 := by
                  rw [hg2_exp]; ext x; simp [m2, h0.1, h0.2]
                rw [this]; exact isAffine_mul_isQuad ⟨cl2, ul2, hl2eq⟩ ⟨cr2, ur2, hr2eq⟩
              have : P.gateFun 1 = (P.gateFun 2 + (1 : ZMod 2) • P.gateFun 1) + P.gateFun 2 := by
                ext x; simp only [one_smul, Pi.add_apply]; rw [add_comm (P.gateFun 2 x), add_assoc, zmod2_add_self, add_zero]
              rw [this]; exact isQuad_add hγq hg2q
            let w1 : Vec n := d1 • ur1 + d2 • ul1
            let w2 : Vec n := e1 • ur2 + e2 • ul2
            have hm1_lin : ∀ x, m1 x = (d1 * cr1 + d2 * cl1 + d1 * d2) + dotProduct w1 x := fun x => by
              simp only [m1, w1, add_dotProduct, smul_dotProduct, smul_eq_mul, hl1eq, hr1eq]; ring
            have hm2_lin : ∀ x, m2 x = (e1 * cr2 + e2 * cl2 + e1 * e2) + dotProduct w2 x := fun x => by
              simp only [m2, w2, add_dotProduct, smul_dotProduct, smul_eq_mul, hl2eq, hr2eq]; ring
            -- Any triple product of affine functions whose linear parts (w, u0, v0) are linearly independent is NOT quadratic!
            have hw_mem : w1 + w2 ∈ Submodule.span (ZMod 2) ({u0, v0} : Set (Vec n)) := by
              by_contra hnot
              -- Also u0, v0 must be linearly independent (else g0 is affine, so g1 is quad!)
              have huv_li : ∀ p q : ZMod 2, p • u0 + q • v0 = 0 → p = 0 ∧ q = 0 := by
                intro p q hpq
                rcases zmod2_eq_zero_or_one p with rfl | rfl <;> rcases zmod2_eq_zero_or_one q with rfl | rfl
                · exact ⟨rfl, rfl⟩
                · exfalso; apply hq1
                  have hv0 : v0 = 0 := by simpa using hpq
                  have hg0a : IsAffine (P.gateFun 0) := by
                    rw [P.gateFun_eq_mul 0]; refine ⟨cL0 * cR0, cR0 • u0, fun x => ?_⟩
                    simp [hL0eq, hR0eq, hv0, smul_dotProduct]; ring
                  rw [hg1_exp]; exact isQuad_add (isAffine_mul_isQuad hm1 hg0a)
                    (isAffine_mul_isQuad ⟨cl1, ul1, hl1eq⟩ ⟨cr1, ur1, hr1eq⟩)
                · exfalso; apply hq1
                  have hu0 : u0 = 0 := by simpa using hpq
                  have hg0a : IsAffine (P.gateFun 0) := by
                    rw [P.gateFun_eq_mul 0]; refine ⟨cL0 * cR0, cL0 • v0, fun x => ?_⟩
                    simp [hL0eq, hR0eq, hu0, smul_dotProduct]; ring
                  rw [hg1_exp]; exact isQuad_add (isAffine_mul_isQuad hm1 hg0a)
                    (isAffine_mul_isQuad ⟨cl1, ul1, hl1eq⟩ ⟨cr1, ur1, hr1eq⟩)
                · exfalso; apply hq1
                  have huv : u0 = v0 := by
                    ext i; have hi := congr_fun hpq i; simp only [one_smul, Pi.add_apply, Pi.zero_apply] at hi
                    calc u0 i = u0 i + (v0 i + v0 i) := by rw [zmod2_add_self, add_zero]
                      _ = (u0 i + v0 i) + v0 i := by ring
                      _ = v0 i := by rw [hi, zero_add]
                  have hg0a : IsAffine (P.gateFun 0) := by
                    rw [P.gateFun_eq_mul 0]; refine ⟨cL0 * cR0, (cL0 + cR0 + 1) • u0, fun x => ?_⟩
                    simp only [Pi.mul_apply, hL0eq, hR0eq, ← huv, smul_dotProduct, smul_eq_mul]
                    have hsq : dotProduct u0 x * dotProduct u0 x = dotProduct u0 x := zmod2_mul_self _
                    calc (cL0 + dotProduct u0 x) * (cR0 + dotProduct u0 x)
                        = cL0 * cR0 + (cL0 + cR0) * dotProduct u0 x + dotProduct u0 x * dotProduct u0 x := by ring
                      _ = _ := by rw [hsq]; ring
                  rw [hg1_exp]; exact isQuad_add (isAffine_mul_isQuad hm1 hg0a)
                    (isAffine_mul_isQuad ⟨cl1, ul1, hl1eq⟩ ⟨cr1, ur1, hr1eq⟩)
              -- Now u0, v0, w1+w2 are linearly independent, so the linear map x ↦ (u0·x, v0·x, (w1+w2)·x) is surjective!
              let ψ : Vec n →ₗ[ZMod 2] Vec 3 :=
                { toFun := fun x => ![dotProduct u0 x, dotProduct v0 x, dotProduct (w1 + w2) x]
                  map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
                  map_smul' := fun r x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
              have hsurj : Function.Surjective ψ := by
                rw [← LinearMap.range_eq_top]
                by_contra hne
                -- Dual: there is a nonzero c : Vec 3 orthogonal to range ψ!
                have hlt : Module.finrank (ZMod 2) (LinearMap.range ψ) < 3 := by
                  have hle := Submodule.finrank_le (LinearMap.range ψ)
                  rw [Module.finrank_fin_fun] at hle
                  by_contra hge
                  have heq : Module.finrank (ZMod 2) (LinearMap.range ψ) = 3 := by omega
                  exact hne (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq))
                -- Since range ψ < ⊤ on Vec 3, its annihilator in Vec 3 is nontrivial!
                let ann : Submodule (ZMod 2) (Vec 3) :=
                  LinearMap.ker (LinearMap.comp (Matrix.vecMulLinear (Matrix.of ![u0, v0, w1 + w2])) LinearMap.id)
                -- Wait: even simpler! Count elements or use rank(Mᵀ) = rank(M) via dotProduct:
                -- M : Matrix (Fin 3) (Fin n) (ZMod 2) has rows u0, v0, w1+w2; ψ = M.mulVecLin!
                -- Since M.rank < 3, Mᵀ.rank = M.rank < 3, so ker Mᵀ.mulVecLin ≠ ⊥!
                let M : Matrix (Fin 3) (Fin n) (ZMod 2) := Matrix.of ![u0, v0, w1 + w2]
                have hψM : ψ = M.mulVecLin := by
                  ext x i; fin_cases i <;> simp [ψ, M, Matrix.mulVec, dotProduct]
                rw [hψM] at hlt
                have hMrk : M.rank < 3 := hlt
                have hMTrk : Mᵀ.rank < 3 := by rwa [Matrix.rank_transpose]
                have hker := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
                rw [Module.finrank_fin_fun] at hker
                have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) := by
                  have : Mᵀ.rank = Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) := rfl; omega
                have hex_c : ∃ c : Vec 3, c ≠ 0 ∧ Mᵀ.mulVec c = 0 := by
                  by_contra h0; push Not at h0
                  have hbot : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
                    ext c; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_bot]
                    exact ⟨fun hc => by by_contra hne; exact h0 c hne hc, fun hc => hc ▸ Matrix.mulVec_zero _⟩
                  rw [hbot, finrank_bot] at hker_pos; omega
                rcases hex_c with ⟨c, hcne, hMc0⟩
                have hcomb : c 0 • u0 + c 1 • v0 + c 2 • (w1 + w2) = 0 := by
                  ext j; have hj := congr_fun hMc0 j
                  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.transpose_apply,
                    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
                  rw [← hj]; ring
                rcases zmod2_eq_zero_or_one (c 2) with hc2 | hc2
                · rw [hc2, zero_smul, add_zero] at hcomb
                  have ⟨h0, h1⟩ := huv_li (c 0) (c 1) hcomb
                  exact hcne (by ext i; fin_cases i <;> assumption)
                · rw [hc2, one_smul] at hcomb
                  apply hnot
                  have heq : w1 + w2 = c 0 • u0 + c 1 • v0 := by
                    ext j; have hj := congr_fun hcomb j
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
                    calc w1 j + w2 j = (c 0 * u0 j + c 1 * v0 j + (w1 j + w2 j)) + (c 0 * u0 j + c 1 * v0 j) := by
                          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
                          calc w1 j + w2 j = w1 j + w2 j + 2 * (c 0 * u0 j + c 1 * v0 j) := by rw [h2, zero_mul, add_zero]
                            _ = _ := by ring
                      _ = c 0 * u0 j + c 1 * v0 j := by rw [hj, zero_add]
                  rw [heq]
                  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              rcases hsurj ![1, 0, 0] with ⟨a, ha⟩
              rcases hsurj ![0, 1, 0] with ⟨b, hb⟩
              rcases hsurj ![0, 0, 1] with ⟨c, hc⟩
              have ha0 : dotProduct u0 a = 1 := congr_fun ha 0
              have ha1 : dotProduct v0 a = 0 := congr_fun ha 1
              have ha2 : dotProduct (w1 + w2) a = 0 := congr_fun ha 2
              have hb0 : dotProduct u0 b = 0 := congr_fun hb 0
              have hb1 : dotProduct v0 b = 1 := congr_fun hb 1
              have hb2 : dotProduct (w1 + w2) b = 0 := congr_fun hb 2
              have hc0 : dotProduct u0 c = 0 := congr_fun hc 0
              have hc1 : dotProduct v0 c = 0 := congr_fun hc 1
              have hc2 : dotProduct (w1 + w2) c = 1 := congr_fun hc 2
              set C_m : ZMod 2 := d1 * cr1 + d2 * cl1 + d1 * d2 + (e1 * cr2 + e2 * cl2 + e1 * e2)
              have hm12 : ∀ x : Vec n, (m1 + m2) x = C_m + dotProduct (w1 + w2) x := fun x => by
                simp only [Pi.add_apply, hm1_lin, hm2_lin, add_dotProduct, C_m]; ring
              have h0 := congr_fun (hmg0_q a b c) 0
              simp only [f2Deriv, Pi.zero_apply, Pi.mul_apply, P.gateFun_eq_mul 0,
                hL0eq, hR0eq, hm12, zero_add, dotProduct_add, dotProduct_zero,
                ha0, ha1, ha2, hb0, hb1, hb2, hc0, hc1, hc2, add_zero] at h0
              have hval : ∀ x y z : ZMod 2,
                  (x + 1) * ((y + 1) * (z + 1)) + x * ((y + 1) * (z + 1)) +
                  ((x + 1) * ((y + 1) * z) + x * ((y + 1) * z)) +
                  ((x + 1) * (y * (z + 1)) + x * (y * (z + 1)) +
                   ((x + 1) * (y * z) + x * (y * z))) = 1 := by decide
              have h1' := hval C_m cL0 cR0
              rw [h0] at h1'; exact one_ne_zero h1'.symm
            -- Now w1 + w2 ∈ span {u0, v0}!
            -- Hence polarMat ((m1 + m2) * g0) ∈ {0, wedgeMat u0 v0}!
            -- Wait: polarMat (l1 * r1) = wedgeMat ul1 ur1 = wedgeMat (other1) w1!
            -- And polarMat (l2 * r2) = wedgeMat ul2 ur2 = wedgeMat (other2) w2!
            -- Since w2 = w1 + α u0 + β v0, EVERY column of polarMat (g2 + g1 + c0 g0) lies in
            -- span {u0, v0, w1, other1, other2} (dim ≤ 5) — wait: EVEN STRONGER!
            -- Every vector in range(M) for M = polarMat (g2 + g1 + c0 g0) lies in a 5-dim space,
            -- AND M is alternating (rank is EVEN!), so M.rank ≤ 4!
            -- Even simpler (zero even-rank needed!):
            -- wedgeMat ul1 ur1 + wedgeMat ul2 ur2 = wedgeMat (other1 + other2) w1 + wedgeMat other2 (w1 + w2),
            -- and w1 + w2 ∈ span {u0, v0}, so polarMat (g2 + g1 + c0 g0) =
            -- wedgeMat (other1 + other2) w1 + (linear comb of wedges on {u0, v0, other2})!!
            -- BY `span3_wedge_rank_le_two`, the second part has rank ≤ 2, and the first has rank ≤ 2!
            -- TOTAL RANK ≤ 2 + 2 = 4!!
            have hwedge1 : ∃ o1 : Vec n, wedgeMat ul1 ur1 = wedgeMat o1 w1 := by
              rcases zmod2_eq_zero_or_one d1 with rfl | rfl <;> rcases zmod2_eq_zero_or_one d2 with rfl | rfl
              · exact (hdne.elim (fun h => h rfl) (fun h => h rfl)).elim
              · exact ⟨ur1, by ext i j; simp [w1, wedgeMat]; ring⟩
              · exact ⟨ul1, by ext i j; simp [w1, wedgeMat]⟩
              · refine ⟨ul1, ?_⟩; ext i j; simp only [w1, one_smul, wedgeMat, Pi.add_apply]
                have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
                calc ul1 i * ur1 j + ur1 i * ul1 j
                    = ul1 i * ur1 j + ur1 i * ul1 j + 2 * (ul1 i * ul1 j) := by rw [h2, zero_mul, add_zero]
                  _ = ul1 i * (ur1 j + ul1 j) + (ur1 i + ul1 i) * ul1 j := by ring
            have hwedge2 : ∃ o2 : Vec n, wedgeMat ul2 ur2 = wedgeMat o2 w2 := by
              rcases zmod2_eq_zero_or_one e1 with rfl | rfl <;> rcases zmod2_eq_zero_or_one e2 with rfl | rfl
              · exact (hene.elim (fun h => h rfl) (fun h => h rfl)).elim
              · exact ⟨ur2, by ext i j; simp [w2, wedgeMat]; ring⟩
              · exact ⟨ul2, by ext i j; simp [w2, wedgeMat]⟩
              · refine ⟨ul2, ?_⟩; ext i j; simp only [w2, one_smul, wedgeMat, Pi.add_apply]
                have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
                calc ul2 i * ur2 j + ur2 i * ul2 j
                    = ul2 i * ur2 j + ur2 i * ul2 j + 2 * (ul2 i * ul2 j) := by rw [h2, zero_mul, add_zero]
                  _ = ul2 i * (ur2 j + ul2 j) + (ur2 i + ul2 i) * ul2 j := by ring
            rcases hwedge1 with ⟨o1, ho1⟩
            rcases hwedge2 with ⟨o2, ho2⟩
            rw [Submodule.mem_span_pair] at hw_mem
            rcases hw_mem with ⟨pu, pv, hpv⟩
            have hw2_eq : w2 = w1 + pu • u0 + pv • v0 := by
              ext i; have hi := congr_fun hpv i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
              calc w2 i = (w1 i + w2 i) + w1 i := by rw [add_comm (w1 i), add_assoc, zmod2_add_self, add_zero]
                _ = (pu * u0 i + pv * v0 i) + w1 i := by rw [← hi]
                _ = _ := by ring
            have hpm_mg0 : ∃ c_mg : ZMod 2, polarMat ((m1 + m2) * P.gateFun 0) = c_mg • wedgeMat u0 v0 := by
              let cm12 := d1 * cr1 + d2 * cl1 + d1 * d2 + (e1 * cr2 + e2 * cl2 + e1 * e2)
              have hfun : (m1 + m2) * P.gateFun 0 =
                  (fun x => (cm12 + pu * dotProduct u0 x + pv * dotProduct v0 x) *
                    ((cL0 + dotProduct u0 x) * (cR0 + dotProduct v0 x))) := by
                ext x; simp only [Pi.mul_apply, Pi.add_apply, P.gateFun_eq_mul 0, hL0eq, hR0eq, hm1_lin, hm2_lin]
                have hw12 : dotProduct w1 x + dotProduct w2 x = pu * dotProduct u0 x + pv * dotProduct v0 x := by
                  rw [← add_dotProduct, ← hpv, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
                calc (d1 * cr1 + d2 * cl1 + d1 * d2 + dotProduct w1 x +
                      (e1 * cr2 + e2 * cl2 + e1 * e2 + dotProduct w2 x)) *
                      ((cL0 + dotProduct u0 x) * (cR0 + dotProduct v0 x))
                    = (cm12 + (dotProduct w1 x + dotProduct w2 x)) *
                      ((cL0 + dotProduct u0 x) * (cR0 + dotProduct v0 x)) := by ring
                  _ = _ := by rw [hw12]; ring
              -- Expand using (u0·x)^2 = u0·x and (v0·x)^2 = v0·x!
              refine ⟨cm12 + pu * (1 + cL0) + pv * (1 + cR0) + 0, ?_⟩
              -- Wait: (cm + pu*U + pv*V)(cL + U)(cR + V) has U*V coeff: cm + pu*(1 + cL) + pv*(1 + cR)!
              have hexp : (fun x : Vec n => (cm12 + pu * dotProduct u0 x + pv * dotProduct v0 x) *
                    ((cL0 + dotProduct u0 x) * (cR0 + dotProduct v0 x))) =
                  (cm12 + pu * (1 + cL0) + pv * (1 + cR0)) • (fun x => dotProduct u0 x * dotProduct v0 x) +
                  (fun x => (cm12 * cL0 * cR0) +
                    (cm12 * cR0 + pu * cL0 * cR0 + pu * cR0) * dotProduct u0 x +
                    (cm12 * cL0 + pv * cL0 * cR0 + pv * cL0) * dotProduct v0 x) := by
                ext x
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                have hU : dotProduct u0 x * dotProduct u0 x = dotProduct u0 x := zmod2_mul_self _
                have hV : dotProduct v0 x * dotProduct v0 x = dotProduct v0 x := zmod2_mul_self _
                generalize dotProduct u0 x = U at hU ⊢
                generalize dotProduct v0 x = V at hV ⊢
                calc (cm12 + pu * U + pv * V) * ((cL0 + U) * (cR0 + V))
                    = cm12 * (cL0 + U) * (cR0 + V) +
                      pu * (U * U) * (cR0 + V) + pu * cL0 * U * (cR0 + V) +
                      pv * (V * V) * (cL0 + U) + pv * cR0 * V * (cL0 + U) := by ring
                  _ = cm12 * (cL0 + U) * (cR0 + V) +
                      pu * U * (cR0 + V) + pu * cL0 * U * (cR0 + V) +
                      pv * V * (cL0 + U) + pv * cR0 * V * (cL0 + U) := by rw [hU, hV]
                  _ = (cm12 + pu * (1 + cL0) + pv * (1 + cR0)) * (U * V) +
                      (cm12 * cL0 * cR0 + (cm12 * cR0 + pu * cL0 * cR0 + pu * cR0) * U +
                       (cm12 * cL0 + pv * cL0 * cR0 + pv * cL0) * V) := by ring
              rw [hfun, hexp, polarMat_add]
              have haff : IsAffine (fun x : Vec n => cm12 * cL0 * cR0 +
                    (cm12 * cR0 + pu * cL0 * cR0 + pu * cR0) * dotProduct u0 x +
                    (cm12 * cL0 + pv * cL0 * cR0 + pv * cL0) * dotProduct v0 x) := by
                refine ⟨cm12 * cL0 * cR0,
                  (cm12 * cR0 + pu * cL0 * cR0 + pu * cR0) • u0 + (cm12 * cL0 + pv * cL0 * cR0 + pv * cL0) • v0,
                  fun x => by simp [add_dotProduct, smul_dotProduct]; ring⟩
              rw [(isAffine_iff_isQuad_polarMat_zero _).mp haff |>.2, add_zero, polarMat_smul]
              have hpmuv := polarMat_aff_mul 0 0 u0 v0
              simpa using congr_arg ((cm12 + pu * (1 + cL0) + pv * (1 + cR0)) • ·) hpmuv
            rcases hpm_mg0 with ⟨c_mg, hcmg⟩
            have hpm_tot : polarMat (P.gateFun 2 + (1 : ZMod 2) • P.gateFun 1 + c0 • P.gateFun 0) =
                wedgeMat (o1 + o2) w1 +
                ((c_mg + c0) • wedgeMat u0 v0 + pu • wedgeMat o2 u0 + pv • wedgeMat o2 v0) := by
              have hfun : P.gateFun 2 + (1 : ZMod 2) • P.gateFun 1 + c0 • P.gateFun 0 =
                  (m1 + m2) * P.gateFun 0 + c0 • P.gateFun 0 + l1 * r1 + l2 * r2 := by
                rw [one_smul, hg2_exp, hg1_exp]; ext x; simp; ring
              rw [hfun, polarMat_add, polarMat_add, polarMat_add, hcmg, polarMat_smul]
              have hg0pm : polarMat (P.gateFun 0) = wedgeMat u0 v0 := by
                rw [P.gateFun_eq_mul 0]
                have : P.gateLhs 0 * P.gateRhs 0 = fun x => (cL0 + dotProduct u0 x) * (cR0 + dotProduct v0 x) :=
                  funext fun x => by simp [hL0eq, hR0eq]
                rw [this]; exact polarMat_aff_mul cL0 cR0 u0 v0
              have hlr1 : polarMat (l1 * r1) = wedgeMat ul1 ur1 := by
                have : l1 * r1 = fun x => (cl1 + dotProduct ul1 x) * (cr1 + dotProduct ur1 x) :=
                  funext fun x => by simp [hl1eq, hr1eq]
                rw [this]; exact polarMat_aff_mul cl1 cr1 ul1 ur1
              have hlr2 : polarMat (l2 * r2) = wedgeMat ul2 ur2 := by
                have : l2 * r2 = fun x => (cl2 + dotProduct ul2 x) * (cr2 + dotProduct ur2 x) :=
                  funext fun x => by simp [hl2eq, hr2eq]
                rw [this]; exact polarMat_aff_mul cl2 cr2 ul2 ur2
              rw [hg0pm, hlr1, hlr2, ho1, ho2, hw2_eq]
              ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, wedgeMat,
                Pi.add_apply, Pi.smul_apply]; ring
            unfold quadRank
            rw [hpm_tot]
            have hsp3 : ((c_mg + c0) • wedgeMat u0 v0 + pu • wedgeMat o2 u0 + pv • wedgeMat o2 v0).rank ≤ 2 := by
              have hrew : (c_mg + c0) • wedgeMat u0 v0 + pu • wedgeMat o2 u0 + pv • wedgeMat o2 v0 =
                  pu • wedgeMat o2 u0 + pv • wedgeMat o2 v0 + (c_mg + c0) • wedgeMat u0 v0 := by abel
              rw [hrew]
              exact span3_wedge_rank_le_two o2 u0 v0 pu pv (c_mg + c0)
            calc (wedgeMat (o1 + o2) w1 + ((c_mg + c0) • wedgeMat u0 v0 + pu • wedgeMat o2 u0 + pv • wedgeMat o2 v0)).rank
                ≤ (wedgeMat (o1 + o2) w1).rank +
                  ((c_mg + c0) • wedgeMat u0 v0 + pu • wedgeMat o2 u0 + pv • wedgeMat o2 v0).rank :=
                  matrix_rank_add_le _ _
              _ ≤ 2 + 2 := Nat.add_le_add (wedgeMat_rank_le_two _ _) hsp3
              _ = 4 := rfl
      refine ⟨P.gateFun 2 + γ • P.gateFun 1, hγq, by simpa using hquad_le4 0, ?_, ?_⟩
      · intro Q hQ hQq
        rw [wireSpan_mem_iff_exists_comb] at hQ
        rcases hQ with ⟨a', c', ha', _, rfl⟩
        rcases zmod2_eq_zero_or_one (c' 2) with hc2 | hc2
        · have hc1 : c' 1 = 0 := by
            rcases zmod2_eq_zero_or_one (c' 1) with h | h; exact h
            exfalso; apply hq1
            have heq : P.gateFun 1 = (a' + ∑ t : Fin 3, c' t • P.gateFun t) + (a' + c' 0 • P.gateFun 0) := by
              rw [Fin.sum_univ_three, hc2, zero_smul, add_zero, h, one_smul]
              ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc P.gateFun 1 x = P.gateFun 1 x + 2 * (a' x + c' 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
            rw [heq]; exact isQuad_add hQq (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q))
          refine ⟨c' 0, 0, ?_⟩
          rw [Fin.sum_univ_three, hc2, hc1, zero_smul, zero_smul, add_zero, add_zero, polarMat_add,
              (isAffine_iff_isQuad_polarMat_zero a').mp ha' |>.2, zero_add, polarMat_smul, zero_smul, add_zero]
        · have hc1 : c' 1 = γ := by
            apply hγ_uniq (c' 1)
            have heq : P.gateFun 2 + c' 1 • P.gateFun 1 =
                (a' + ∑ t : Fin 3, c' t • P.gateFun t) + (a' + c' 0 • P.gateFun 0) := by
              rw [Fin.sum_univ_three, hc2, one_smul]
              ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc P.gateFun 2 x + c' 1 * P.gateFun 1 x
                  = P.gateFun 2 x + c' 1 * P.gateFun 1 x + 2 * (a' x + c' 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
            rw [heq]; exact isQuad_add hQq (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q))
          refine ⟨c' 0, 1, ?_⟩
          rw [Fin.sum_univ_three, hc2, hc1, one_smul, one_smul, polarMat_add,
              (isAffine_iff_isQuad_polarMat_zero a').mp ha' |>.2, zero_add]
          have : c' 0 • P.gateFun 0 + γ • P.gateFun 1 + P.gateFun 2 =
              c' 0 • P.gateFun 0 + (P.gateFun 2 + γ • P.gateFun 1) := by abel
          rw [this, polarMat_add, polarMat_smul]
      · intro Q hQ hQq
        rw [wireSpan_mem_iff_exists_comb] at hQ
        rcases hQ with ⟨a', c', ha', _, rfl⟩
        rcases zmod2_eq_zero_or_one (c' 2) with hc2 | hc2
        · have hc1 : c' 1 = 0 := by
            rcases zmod2_eq_zero_or_one (c' 1) with h | h; exact h
            exfalso; apply hq1
            have heq : P.gateFun 1 = (a' + ∑ t : Fin 3, c' t • P.gateFun t) + (a' + c' 0 • P.gateFun 0) := by
              rw [Fin.sum_univ_three, hc2, zero_smul, add_zero, h, one_smul]
              ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc P.gateFun 1 x = P.gateFun 1 x + 2 * (a' x + c' 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
            rw [heq]; exact isQuad_add hQq (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q))
          rw [Fin.sum_univ_three, hc2, hc1, zero_smul, zero_smul, add_zero, add_zero, add_comm a',
              quadRank_add_affine _ _ ha']
          exact le_trans (le_trans (quadRank_smul_le _ _) hg0rk) (by omega)
        · have hc1 : c' 1 = γ := by
            apply hγ_uniq (c' 1)
            have heq : P.gateFun 2 + c' 1 • P.gateFun 1 =
                (a' + ∑ t : Fin 3, c' t • P.gateFun t) + (a' + c' 0 • P.gateFun 0) := by
              rw [Fin.sum_univ_three, hc2, one_smul]
              ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
              calc P.gateFun 2 x + c' 1 * P.gateFun 1 x
                  = P.gateFun 2 x + c' 1 * P.gateFun 1 x + 2 * (a' x + c' 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
                _ = _ := by ring
            rw [heq]; exact isQuad_add hQq (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q))
          have hrew : a' + ∑ t : Fin 3, c' t • P.gateFun t =
              (P.gateFun 2 + γ • P.gateFun 1 + c' 0 • P.gateFun 0) + a' := by
            rw [Fin.sum_univ_three, hc2, hc1, one_smul]; abel
          rw [hrew, quadRank_add_affine _ _ ha']
          exact hquad_le4 (c' 0)
    · -- No γ with IsQuad (g2 + γ g1): EVERY quad in wireSpan P 3 has c2 = 0 and c1 = 0!
      push Not at hex
      refine ⟨0, isQuad_zero, by rw [(quadRank_eq_zero_iff isQuad_zero).mpr (isAffine_const 0)]; omega, ?_, ?_⟩
      · intro Q hQ hQq
        rw [wireSpan_mem_iff_exists_comb] at hQ
        rcases hQ with ⟨a', c', ha', _, rfl⟩
        have hc2 : c' 2 = 0 := by
          rcases zmod2_eq_zero_or_one (c' 2) with h | h; exact h
          exfalso; apply hex (c' 1)
          have heq : P.gateFun 2 + c' 1 • P.gateFun 1 =
              (a' + ∑ t : Fin 3, c' t • P.gateFun t) + (a' + c' 0 • P.gateFun 0) := by
            rw [Fin.sum_univ_three, h, one_smul]
            ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc P.gateFun 2 x + c' 1 * P.gateFun 1 x
                = P.gateFun 2 x + c' 1 * P.gateFun 1 x + 2 * (a' x + c' 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
              _ = _ := by ring
          rw [heq]; exact isQuad_add hQq (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q))
        have hc1 : c' 1 = 0 := by
          rcases zmod2_eq_zero_or_one (c' 1) with h | h; exact h
          exfalso; apply hq1
          have heq : P.gateFun 1 = (a' + ∑ t : Fin 3, c' t • P.gateFun t) + (a' + c' 0 • P.gateFun 0) := by
            rw [Fin.sum_univ_three, hc2, zero_smul, add_zero, h, one_smul]
            ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc P.gateFun 1 x = P.gateFun 1 x + 2 * (a' x + c' 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
              _ = _ := by ring
          rw [heq]; exact isQuad_add hQq (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q))
        refine ⟨c' 0, 0, ?_⟩
        rw [Fin.sum_univ_three, hc2, hc1, zero_smul, zero_smul, add_zero, add_zero, polarMat_add,
            (isAffine_iff_isQuad_polarMat_zero a').mp ha' |>.2, zero_add, polarMat_smul, zero_smul, add_zero]
      · intro Q hQ hQq
        rw [wireSpan_mem_iff_exists_comb] at hQ
        rcases hQ with ⟨a', c', ha', _, rfl⟩
        have hc2 : c' 2 = 0 := by
          rcases zmod2_eq_zero_or_one (c' 2) with h | h; exact h
          exfalso; apply hex (c' 1)
          have heq : P.gateFun 2 + c' 1 • P.gateFun 1 =
              (a' + ∑ t : Fin 3, c' t • P.gateFun t) + (a' + c' 0 • P.gateFun 0) := by
            rw [Fin.sum_univ_three, h, one_smul]
            ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc P.gateFun 2 x + c' 1 * P.gateFun 1 x
                = P.gateFun 2 x + c' 1 * P.gateFun 1 x + 2 * (a' x + c' 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
              _ = _ := by ring
          rw [heq]; exact isQuad_add hQq (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q))
        have hc1 : c' 1 = 0 := by
          rcases zmod2_eq_zero_or_one (c' 1) with h | h; exact h
          exfalso; apply hq1
          have heq : P.gateFun 1 = (a' + ∑ t : Fin 3, c' t • P.gateFun t) + (a' + c' 0 • P.gateFun 0) := by
            rw [Fin.sum_univ_three, hc2, zero_smul, add_zero, h, one_smul]
            ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc P.gateFun 1 x = P.gateFun 1 x + 2 * (a' x + c' 0 * P.gateFun 0 x) := by rw [h2, zero_mul, add_zero]
              _ = _ := by ring
          rw [heq]; exact isQuad_add hQq (isQuad_add (isQuad_of_isAffine ha') (isQuad_smul _ hg0q))
        rw [Fin.sum_univ_three, hc2, hc1, zero_smul, zero_smul, add_zero, add_zero, add_comm a',
            quadRank_add_affine _ _ ha']
        exact le_trans (le_trans (quadRank_smul_le _ _) hg0rk) (by omega)

/-- Corollary: if `P : MCProgram n 3` computes a quadratic `Q ∈ wireSpan P 3` of rank `≥ 6`,
then ALL THREE gates of `P` are quadratic! -/
lemma three_gate_all_quad_of_rk6 {n : ℕ} (P : MCProgram n 3) {Q : BFun n}
    (hQ : Q ∈ wireSpan P 3) (hQq : IsQuad Q) (hrk : 6 ≤ quadRank Q) :
    IsQuad (P.gateFun 0) ∧ IsQuad (P.gateFun 1) ∧ IsQuad (P.gateFun 2) := by
  have hwa0 : ∀ g ∈ wireSpan P 0, IsAffine g := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    have : ∑ i : Fin 3, c' i • P.gateFun i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc' i (Nat.zero_le _), zero_smul]
    rw [this, add_zero]; exact ha'
  have hq0 : IsQuad (P.gateFun 0) := by
    rw [P.gateFun_eq_mul 0]
    exact isAffine_mul_isQuad (hwa0 _ (gateLhs_mem_wireSpan P 0)) (hwa0 _ (gateRhs_mem_wireSpan P 0))
  refine ⟨hq0, ?_⟩
  by_contra hnq
  rcases three_gate_nonquad_structure P hnq with ⟨_, _, Q1, _, _, _, hle4⟩
  have := hle4 Q hQ hQq
  omega

/-- Corollary: if `P : MCProgram n 3` computes two quadratics `Q₁, Q₂ ∈ wireSpan P 3` whose
nonzero combinations `Q₁, Q₂, Q₁ + Q₂` all have rank `≥ 4`, then ALL THREE gates of `P` are quadratic! -/
lemma three_gate_all_quad_of_rk4_pair {n : ℕ} (P : MCProgram n 3) {Q₁ Q₂ : BFun n}
    (h1 : Q₁ ∈ wireSpan P 3) (h2 : Q₂ ∈ wireSpan P 3)
    (h1q : IsQuad Q₁) (h2q : IsQuad Q₂)
    (hr1 : 4 ≤ quadRank Q₁) (hr2 : 4 ≤ quadRank Q₂) (hr12 : 4 ≤ quadRank (Q₁ + Q₂)) :
    IsQuad (P.gateFun 0) ∧ IsQuad (P.gateFun 1) ∧ IsQuad (P.gateFun 2) := by
  have hwa0 : ∀ g ∈ wireSpan P 0, IsAffine g := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a', c', ha', hc', rfl⟩
    have : ∑ i : Fin 3, c' i • P.gateFun i = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hc' i (Nat.zero_le _), zero_smul]
    rw [this, add_zero]; exact ha'
  have hq0 : IsQuad (P.gateFun 0) := by
    rw [P.gateFun_eq_mul 0]
    exact isAffine_mul_isQuad (hwa0 _ (gateLhs_mem_wireSpan P 0)) (hwa0 _ (gateRhs_mem_wireSpan P 0))
  refine ⟨hq0, ?_⟩
  by_contra hnq
  rcases three_gate_nonquad_structure P hnq with ⟨_, hg0rk, B1, _, _, hsp, _⟩
  rcases hsp Q₁ h1 h1q with ⟨a1, b1, hpm1⟩
  rcases hsp Q₂ h2 h2q with ⟨a2, b2, hpm2⟩
  have hpm12 : polarMat (Q₁ + Q₂) = (a1 + a2) • polarMat (P.gateFun 0) + (b1 + b2) • polarMat B1 := by
    rw [polarMat_add, hpm1, hpm2]; ext i j; simp; ring
  -- One of b1, b2, b1 + b2 MUST be 0, giving quadRank ≤ 2!
  rcases zmod2_eq_zero_or_one b1 with rfl | rfl
  · simp only [zero_smul, add_zero] at hpm1
    have : quadRank Q₁ ≤ 2 := by
      unfold quadRank; rw [hpm1]
      simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le a1 (P.gateFun 0)) hg0rk
    omega
  · rcases zmod2_eq_zero_or_one b2 with rfl | rfl
    · simp only [zero_smul, add_zero] at hpm2
      have : quadRank Q₂ ≤ 2 := by
        unfold quadRank; rw [hpm2]
        simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le a2 (P.gateFun 0)) hg0rk
      omega
    · rw [zmod2_add_self, zero_smul, add_zero] at hpm12
      have : quadRank (Q₁ + Q₂) ≤ 2 := by
        unfold quadRank; rw [hpm12]
        simpa [quadRank, polarMat_smul] using le_trans (quadRank_smul_le (a1 + a2) (P.gateFun 0)) hg0rk
      omega

/-- Extract the 3-gate prefix `MCProgram n 3` from any `MCProgram n 5`. -/
def prefixProgram3 {n : ℕ} : MCProgram n 5 → MCProgram n 3
  | .gate (.gate P3 _line3) _line4 => P3

lemma prefixProgram3_gateFun {n : ℕ} (P : MCProgram n 5) (t : Fin 3) :
    (prefixProgram3 P).gateFun t = P.gateFun ⟨t.val, by omega⟩ := by
  cases P with
  | gate P4 l4 =>
    cases P4 with
    | gate P3 l3 =>
      ext x
      simp only [prefixProgram3, MCProgram.gateFun]
      have h1 : Fin.natAdd n (⟨t.val, by omega⟩ : Fin 5) =
          ((Fin.natAdd n t).castSucc).castSucc := by ext; simp
      rw [h1, MCProgram.allWires_castSucc, MCProgram.allWires_castSucc]

lemma wireSpan_prefixProgram3 {n : ℕ} (P : MCProgram n 5) :
    wireSpan (prefixProgram3 P) 3 = wireSpan P 3 := by
  ext f; simp only [wireSpan_mem_iff_exists_comb]
  constructor
  · rintro ⟨a, c, ha, _, rfl⟩
    refine ⟨a, fun i => if h : i.val < 3 then c ⟨i.val, h⟩ else 0, ha, fun t ht => by
      have : ¬ t.val < 3 := by omega
      simp [this], ?_⟩
    congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_five]
    simp [prefixProgram3_gateFun]
  · rintro ⟨a, c, ha, hc, rfl⟩
    refine ⟨a, fun t => c ⟨t.val, by omega⟩, ha, fun t ht => (by omega), ?_⟩
    congr 1
    rw [Fin.sum_univ_three, Fin.sum_univ_five, hc 3 (by decide), hc 4 (by decide)]
    simp [prefixProgram3_gateFun]

/-- **Penultimate-Gate Kernel Dichotomy (`penultimate_gate_kernel_dichotomy`):**
For ANY cubic `f : BFun 8` with `HasNoLinStruct f` computed by an unrestricted 5-AND circuit `C`
(`C.mcSize = 5`), there exist a 3-gate prefix `P3 : MCProgram 8 3` and two distinct nonzero
directions `h₁ ≠ h₂` fixing all 3 gates of `P3` such that ONE of the following **FIVE** holds:
1. **Case A (depth-1 tail):** `f2Deriv h₁ f, f2Deriv h₂ f ∈ wireSpan P3 3`, AND
   `∃ Q₀ L₃ R₃ L₄ R₄ ∈ wireSpan P3 3, f = Q₀ + L₃ * R₃ + L₄ * R₄`.
2. **Case B1 (derivative inclusion):** `∃ h a b : Vec 8, h ≠ 0 ∧ a ≠ 0 ∧ h ≠ a ∧ ∃ c₁ c₂ : ZMod 2, ∀ x, f2Deriv h f x = c₁ → f2Deriv a f x = c₂`.
3. **Case B2 (`c = 1` plane + `f ∈ wireSpan P3 3` on `{D_{h₁} f = c}`):**
   `∀ x, f2Deriv h₂ (f2Deriv h₁ f) x = 1`, `f2Deriv h₁ f ∈ wireSpan P3 3`, AND
   `∃ c : ZMod 2, ∃ Q ∈ wireSpan P3 3, ∀ x, f2Deriv h₁ f x = c → f x = Q x`.
4. **Case B3-rk2 (triple rank-`≤ 2`):**
   `quadRank (f2Deriv h₁ f) ≤ 2 ∧ quadRank (f2Deriv h₂ f) ≤ 2 ∧ quadRank (f2Deriv (h₁ + h₂) f) ≤ 2`.
5. **Case B-rk2 (rank-`≤ 2` derivative with `R₄'` `h₁`-inv, `D_{h₂} R₄' = 1`):**
   `quadRank (f2Deriv h₁ f) ≤ 2 ∧ ∃ (R₄' L₄' L₃ R₃ Q₀ : BFun 8) (α₃ : ZMod 2),
     R₄' ∈ wireSpan P3 3 ∧ L₄' ∈ wireSpan P3 3 ∧ L₃ ∈ wireSpan P3 3 ∧ R₃ ∈ wireSpan P3 3 ∧ Q₀ ∈ wireSpan P3 3 ∧
     f2Deriv h₁ R₄' = 0 ∧ (f2Deriv h₂ R₄' = fun _ => 1) ∧
     f = (R₄' + fun _ => α₃) * (L₃ * R₃) + L₄' * R₄' + Q₀`. -/
theorem penultimate_gate_kernel_dichotomy {f : BFun 8} (hcub : IsCubic f) (hno : HasNoLinStruct f)
    (C : MCCircuit 8 1) (hC : C.computes (fun _ => f)) (hsz : C.mcSize = 5) :
    ∃ (P3 : MCProgram 8 3) (h₁ h₂ : Vec 8),
      h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₁ ≠ h₂ ∧
      (∀ t : Fin 3, Invariant (P3.gateFun t) h₁ ∧ Invariant (P3.gateFun t) h₂) ∧
      ( -- (1) Case A
        (f2Deriv h₁ f ∈ wireSpan P3 3 ∧ f2Deriv h₂ f ∈ wireSpan P3 3 ∧
         ∃ Q₀ L₃ R₃ L₄ R₄, Q₀ ∈ wireSpan P3 3 ∧ L₃ ∈ wireSpan P3 3 ∧ R₃ ∈ wireSpan P3 3 ∧
           L₄ ∈ wireSpan P3 3 ∧ R₄ ∈ wireSpan P3 3 ∧ f = Q₀ + L₃ * R₃ + L₄ * R₄)
      ∨ -- (2) Case B1
        (∃ a b : Vec 8, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ ∃ c₁ c₂ : ZMod 2,
          ∀ x, f2Deriv a f x = c₁ → f2Deriv b f x = c₂)
      ∨ -- (3) Case B2
        ((∀ x, f2Deriv h₂ (f2Deriv h₁ f) x = 1) ∧ f2Deriv h₁ f ∈ wireSpan P3 3 ∧
         ∃ c : ZMod 2, ∃ Q ∈ wireSpan P3 3, ∀ x, f2Deriv h₁ f x = c → f x = Q x)
      ∨ -- (4) Case B3-rk2
        (quadRank (f2Deriv h₁ f) ≤ 2 ∧ quadRank (f2Deriv h₂ f) ≤ 2 ∧ quadRank (f2Deriv (h₁ + h₂) f) ≤ 2)
      ∨ -- (5) Case B-rk2
        (quadRank (f2Deriv h₁ f) ≤ 2 ∧
         ∃ (R₄' L₄' L₃ R₃ Q₀ : BFun 8) (α₃ : ZMod 2),
           R₄' ∈ wireSpan P3 3 ∧ L₄' ∈ wireSpan P3 3 ∧ L₃ ∈ wireSpan P3 3 ∧
           R₃ ∈ wireSpan P3 3 ∧ Q₀ ∈ wireSpan P3 3 ∧
           f2Deriv h₁ R₄' = 0 ∧ (f2Deriv h₂ R₄' = fun _ => 1) ∧
           f = (R₄' + fun _ => α₃) * (L₃ * R₃) + L₄' * R₄' + Q₀) ) := by
  cases C with
  | mk mcSize prog outputs =>
    dsimp only at hsz
    subst hsz
    let P3 : MCProgram 8 3 := prefixProgram3 prog
    have hws_eq : wireSpan P3 3 = wireSpan prog 3 := wireSpan_prefixProgram3 prog
    rcases exists_prefix_kernel prog 3 (by omega) with ⟨K, hKdim, hKinv⟩
    rcases exists_indep_pair_of_finrank_ge_2 K (by omega) with ⟨u₁, u₂, hu1K, hu2K, hu1ne, hu2ne, hu12ne⟩
    have hP3inv : ∀ h ∈ K, ∀ t : Fin 3, Invariant (P3.gateFun t) h := fun h hh t => by
      rw [prefixProgram3_gateFun]; exact hKinv ⟨t.val, by omega⟩ t.isLt h hh
    have hf_mem : f ∈ wireSpan prog 5 := by
      have hcomp : f = fun x => (outputs 0).eval (prog.allWires x) :=
        funext fun x => (hC x 0).symm
      rw [hcomp]; exact affine_eval_mem_wireSpan prog (outputs 0)
    -- Express f = Q₀ + α₃ g₃ + α₄ g₄!
    have hws5 : ∀ g ∈ wireSpan prog 5, ∃ Q ∈ wireSpan P3 3, ∃ α₃ α₄ : ZMod 2,
        g = Q + α₃ • prog.gateFun 3 + α₄ • prog.gateFun 4 := by
      intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
      rcases hg with ⟨a, c, ha, _, rfl⟩
      refine ⟨a + c 0 • prog.gateFun 0 + c 1 • prog.gateFun 1 + c 2 • prog.gateFun 2, ?_, c 3, c 4, ?_⟩
      · rw [hws_eq]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left ha) ?_) ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨0, by decide, rfl⟩))
        · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨1, by decide, rfl⟩))
        · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨2, by decide, rfl⟩))
      · rw [Fin.sum_univ_five]; abel
    have hws4 : ∀ g ∈ wireSpan prog 4, ∃ Q ∈ wireSpan P3 3, ∃ δ : ZMod 2,
        g = Q + δ • prog.gateFun 3 := by
      intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
      rcases hg with ⟨a, c, ha, hc, rfl⟩
      refine ⟨a + c 0 • prog.gateFun 0 + c 1 • prog.gateFun 1 + c 2 • prog.gateFun 2, ?_, c 3, ?_⟩
      · rw [hws_eq]
        refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left ha) ?_) ?_) ?_
        · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨0, by decide, rfl⟩))
        · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨1, by decide, rfl⟩))
        · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨2, by decide, rfl⟩))
      · rw [Fin.sum_univ_five, hc 4 (by decide), zero_smul, add_zero]; abel
    rcases hws5 f hf_mem with ⟨Q₀, hQ₀, α₃, α₄, hfeq⟩
    set L₃ := prog.gateLhs 3
    set R₃ := prog.gateRhs 3
    have hL₃ : L₃ ∈ wireSpan P3 3 := hws_eq ▸ gateLhs_mem_wireSpan prog 3
    have hR₃ : R₃ ∈ wireSpan P3 3 := hws_eq ▸ gateRhs_mem_wireSpan prog 3
    have hg3 : prog.gateFun 3 = L₃ * R₃ := prog.gateFun_eq_mul 3
    rcases hws4 _ (gateLhs_mem_wireSpan prog 4) with ⟨A₄, hA₄, δL, hL4eq⟩
    rcases hws4 _ (gateRhs_mem_wireSpan prog 4) with ⟨B₄, hB₄, δR, hR4eq⟩
    have hg4 : prog.gateFun 4 = prog.gateLhs 4 * prog.gateRhs 4 := prog.gateFun_eq_mul 4
    -- Helper: if f = Q + U₁ * V₁ + U₂ * V₂ with all 5 in wireSpan P3 3, that's Case A!
    have hCaseA : ∀ (Q U₁ V₁ U₂ V₂ : BFun 8),
        Q ∈ wireSpan P3 3 → U₁ ∈ wireSpan P3 3 → V₁ ∈ wireSpan P3 3 →
        U₂ ∈ wireSpan P3 3 → V₂ ∈ wireSpan P3 3 →
        f = Q + U₁ * V₁ + U₂ * V₂ →
        (f2Deriv u₁ f ∈ wireSpan P3 3 ∧ f2Deriv u₂ f ∈ wireSpan P3 3 ∧
         ∃ Q₀ L₃ R₃ L₄ R₄, Q₀ ∈ wireSpan P3 3 ∧ L₃ ∈ wireSpan P3 3 ∧ R₃ ∈ wireSpan P3 3 ∧
           L₄ ∈ wireSpan P3 3 ∧ R₄ ∈ wireSpan P3 3 ∧ f = Q₀ + L₃ * R₃ + L₄ * R₄) := by
      intro Q U₁ V₁ U₂ V₂ hQ hU₁ hV₁ hU₂ hV₂ hfeqA
      have hd_mem : ∀ h ∈ K, f2Deriv h f ∈ wireSpan P3 3 := by
        intro h hh
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hQ with ⟨cq, hcq⟩
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hU₁ with ⟨cu1, hcu1⟩
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hV₁ with ⟨cv1, hcv1⟩
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hU₂ with ⟨cu2, hcu2⟩
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hV₂ with ⟨cv2, hcv2⟩
        have heq : f2Deriv h f = (fun _ => cq + cu1 * cv1 + cu2 * cv2) +
            cu1 • V₁ + cv1 • U₁ + cu2 • V₂ + cv2 • U₂ := by
          ext x; rw [hfeqA, f2Deriv_add, f2Deriv_add, Pi.add_apply, Pi.add_apply,
            f2Deriv_mul, f2Deriv_mul, hcq, hcu1, hcv1, hcu2, hcv2]; simp; ring
        rw [heq]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.mem_sup_left (isAffine_const _))
          (Submodule.smul_mem _ _ hV₁)) (Submodule.smul_mem _ _ hU₁))
          (Submodule.smul_mem _ _ hV₂)) (Submodule.smul_mem _ _ hU₂)
      exact ⟨hd_mem u₁ hu1K, hd_mem u₂ hu2K, Q, U₁, V₁, U₂, V₂, hQ, hU₁, hV₁, hU₂, hV₂, hfeqA⟩
    -- Check if Case A applies directly (α₄ = 0 OR (δL = 0 ∧ δR = 0))!
    by_cases hA_cond : α₄ = 0 ∨ (δL = 0 ∧ δR = 0)
    · refine ⟨P3, u₁, u₂, hu1ne, hu2ne, hu12ne, fun t => ⟨hP3inv u₁ hu1K t, hP3inv u₂ hu2K t⟩, Or.inl ?_⟩
      rcases hA_cond with hα4 | ⟨hδL, hδR⟩
      · exact hCaseA Q₀ (α₃ • L₃) R₃ 0 0 hQ₀ (Submodule.smul_mem _ _ hL₃) hR₃
          (Submodule.zero_mem _) (Submodule.zero_mem _)
          (by rw [hfeq, hα4, zero_smul, add_zero, hg3]; ext x; simp)
      · exact hCaseA Q₀ (α₃ • L₃) R₃ (α₄ • A₄) B₄ hQ₀ (Submodule.smul_mem _ _ hL₃) hR₃
          (Submodule.smul_mem _ _ hA₄) hB₄
          (by rw [hfeq, hg3, hg4, hL4eq, hR4eq, hδL, hδR]; ext x; simp)
    · -- Case B: α₄ = 1 AND (δL = 1 ∨ δR = 1)!
      push Not at hA_cond
      have hα4 : α₄ = 1 := by rcases zmod2_eq_zero_or_one α₄ with h | h; exact (hA_cond.1 h).elim; exact h
      -- Reduce g₄ = (A₄ + δL g₃)(B₄ + δR g₃) to (g₃ + L₄') * R₄' + L₄''!
      -- Wait: check all 3 cases of (δL, δR) ≠ (0, 0):
      --   (1, 0): (g₃ + A₄) * B₄  =>  L₄' = A₄, R₄' = B₄!
      --   (0, 1): A₄ * (g₃ + B₄)  =>  L₄' = B₄, R₄' = A₄!
      --   (1, 1): (g₃ + A₄)(g₃ + B₄) = g₃*(1 + A₄ + B₄) + A₄*B₄ = (g₃ + A₄)*(1 + A₄ + B₄) + A₄*(1 + A₄)
      --           WAIT: (g₃ + A₄)(1 + A₄ + B₄) = g₃(1 + A₄ + B₄) + A₄ + A₄ + A₄ B₄ = g₃(1+A₄+B₄) + A₄ B₄!!
      --           EXACTLY!! L₄' = A₄, R₄' = 1 + A₄ + B₄!!
      have hnorm : ∃ L₄' R₄' : BFun 8, L₄' ∈ wireSpan P3 3 ∧ R₄' ∈ wireSpan P3 3 ∧
          prog.gateFun 4 = (prog.gateFun 3 + L₄') * R₄' := by
        rcases zmod2_eq_zero_or_one δL with hL | hL <;> rcases zmod2_eq_zero_or_one δR with hR | hR
        · exact (hA_cond.2 hL hR).elim
        · refine ⟨B₄, A₄, hB₄, hA₄, ?_⟩
          rw [hg4, hL4eq, hR4eq, hL, hR]; ext x
          simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero]; ring
        · refine ⟨A₄, B₄, hA₄, hB₄, ?_⟩
          rw [hg4, hL4eq, hR4eq, hL, hR]; ext x
          simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero]; ring
        · refine ⟨A₄, (fun _ => 1) + A₄ + B₄, hA₄,
            Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left (isAffine_const 1)) hA₄) hB₄, ?_⟩
          rw [hg4, hL4eq, hR4eq, hL, hR]; ext x
          simp only [one_smul, Pi.mul_apply, Pi.add_apply]
          have hgsq : prog.gateFun 3 x * prog.gateFun 3 x = prog.gateFun 3 x := zmod2_mul_self _
          have hAsq : A₄ x * A₄ x = A₄ x := zmod2_mul_self _
          calc (A₄ x + prog.gateFun 3 x) * (B₄ x + prog.gateFun 3 x)
              = prog.gateFun 3 x * prog.gateFun 3 x + prog.gateFun 3 x * (A₄ x + B₄ x) + A₄ x * B₄ x := by ring
            _ = prog.gateFun 3 x * (1 + A₄ x + B₄ x) + A₄ x * B₄ x := by rw [hgsq]; ring
            _ = prog.gateFun 3 x * (1 + A₄ x + B₄ x) + A₄ x * B₄ x + (A₄ x * A₄ x + A₄ x) := by
                rw [hAsq, zmod2_add_self, add_zero]
            _ = (prog.gateFun 3 x + A₄ x) * (1 + A₄ x + B₄ x) := by ring
      rcases hnorm with ⟨L₄', R₄', hL₄', hR₄', hg4eq⟩
      let R : BFun 8 := R₄' + fun _ => α₃
      have hR : R ∈ wireSpan P3 3 := Submodule.add_mem _ hR₄' (Submodule.mem_sup_left (isAffine_const α₃))
      have hfeqB : f = R * (L₃ * R₃) + L₄' * R₄' + Q₀ := by
        rw [hfeq, hα4, one_smul, hg4eq, hg3]; ext x; simp [R]; ring
      -- For any h ∈ K, define constant derivatives (a_h, b_h, p_h, q_h, r_h) of (L₃, R₃, L₄', R₄', Q₀)!
      have hconst_K : ∀ h ∈ K, ∃ ah bh ph qh rh : ZMod 2,
          (f2Deriv h L₃ = fun _ => ah) ∧ (f2Deriv h R₃ = fun _ => bh) ∧
          (f2Deriv h L₄' = fun _ => ph) ∧ (f2Deriv h R₄' = fun _ => qh) ∧ (f2Deriv h Q₀ = fun _ => rh) := by
        intro h hh
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hL₃ with ⟨a, ha⟩
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hR₃ with ⟨b, hb⟩
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hL₄' with ⟨p, hp⟩
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hR₄' with ⟨q, hq⟩
        rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv h hh t) hQ₀ with ⟨r, hr⟩
        exact ⟨a, b, p, q, r, ha, hb, hp, hq, hr⟩
      -- Pick a basis (h₁, h₂) of span(u₁, u₂) ⊆ K such that f2Deriv h₁ R₄' = 0!
      rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv u₁ hu1K t) hR₄' with ⟨q1, hq1⟩
      rcases invariant_wireSpan_deriv_const (fun t _ => hP3inv u₂ hu2K t) hR₄' with ⟨q2, hq2⟩
      have hex_basis : ∃ h₁ h₂ : Vec 8, h₁ ∈ K ∧ h₂ ∈ K ∧ h₁ ≠ 0 ∧ h₂ ≠ 0 ∧ h₁ ≠ h₂ ∧
          f2Deriv h₁ R₄' = 0 := by
        rcases zmod2_eq_zero_or_one q1 with rfl | rfl
        · exact ⟨u₁, u₂, hu1K, hu2K, hu1ne, hu2ne, hu12ne, hq1⟩
        · rcases zmod2_eq_zero_or_one q2 with rfl | rfl
          · exact ⟨u₂, u₁, hu2K, hu1K, hu2ne, hu1ne, hu12ne.symm, hq2⟩
          · refine ⟨u₁ + u₂, u₂, K.add_mem hu1K hu2K, hu2K, ?_, hu2ne, ?_, ?_⟩
            · intro h; apply hu12ne
              calc u₁ = (u₁ + u₂) + u₂ := by rw [add_assoc, vec_add_self, add_zero]
                _ = u₂ := by rw [h, zero_add]
            · intro h; apply hu1ne
              calc u₁ = (u₁ + u₂) + u₂ := by rw [add_assoc, vec_add_self, add_zero]
                _ = u₂ + u₂ := by rw [h]
                _ = 0 := vec_add_self _
            · ext x; rw [f2Deriv_add_dir, hq1, hq2]
              have : f2Deriv u₁ (fun _ : Vec 8 => (1 : ZMod 2)) x = 0 := by simp [f2Deriv_const]
              rw [this, add_zero, zmod2_add_self]; rfl
      rcases hex_basis with ⟨h₁, h₂, hh1K, hh2K, hh1ne, hh2ne, hh12ne, hq1_zero⟩
      rcases hconst_K h₁ hh1K with ⟨a₁, b₁, p₁, q₁', r₁, ha₁, hb₁, hp₁, hq₁', hr₁⟩
      rcases hconst_K h₂ hh2K with ⟨a₂, b₂, p₂, c₅, r₂, ha₂, hb₂, hp₂, hq₂, hr₂⟩
      have hq1_0 : q₁' = 0 := by
        have := congr_fun (hq₁'.symm.trans hq1_zero) 0; exact this
      -- Helper: derivative of f along any h ∈ K with q_h = 0!
      have hDf_q0 : ∀ (h : Vec 8) (ah bh ph rh : ZMod 2),
          (f2Deriv h L₃ = fun _ => ah) → (f2Deriv h R₃ = fun _ => bh) →
          (f2Deriv h L₄' = fun _ => ph) → (f2Deriv h R₄' = 0) → (f2Deriv h Q₀ = fun _ => rh) →
          ∀ x, f2Deriv h f x = (ah * R₃ x + bh * L₃ x + ah * bh + ph) * R x + (ph * α₃ + rh) := by
        intro h ah bh ph rh ha hb hp hq hr x
        have hRq : f2Deriv h R = 0 := by
          ext y; simp only [R, f2Deriv_add, Pi.add_apply, hq, f2Deriv_const, Pi.zero_apply, add_zero]
        have hDg3 : f2Deriv h (L₃ * R₃) x = ah * R₃ x + bh * L₃ x + ah * bh := by
          rw [f2Deriv_mul, ha, hb]; ring
        rw [hfeqB, f2Deriv_add, f2Deriv_add, Pi.add_apply, Pi.add_apply,
            f2Deriv_mul, hRq, hDg3, f2Deriv_mul, hq, hp, hr]
        simp only [R, Pi.add_apply, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc (R₄' x + α₃) * (ah * R₃ x + bh * L₃ x + ah * bh) + ph * R₄' x + rh
            = (R₄' x + α₃) * (ah * R₃ x + bh * L₃ x + ah * bh) + ph * R₄' x + rh +
              2 * (ph * α₃) := by rw [h2, zero_mul, add_zero]
          _ = (ah * R₃ x + bh * L₃ x + ah * bh + ph) * (R₄' x + α₃) + (ph * α₃ + rh) := by ring
      let M₃ : BFun 8 := fun x => a₁ * R₃ x + b₁ * L₃ x + a₁ * b₁
      have hM3_mem : M₃ ∈ wireSpan P3 3 := by
        have : M₃ = a₁ • R₃ + b₁ • L₃ + fun _ => a₁ * b₁ := by ext x; simp [M₃]
        rw [this]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hR₃) (Submodule.smul_mem _ _ hL₃))
          (Submodule.mem_sup_left (isAffine_const _))
      have hDf1 : ∀ x, f2Deriv h₁ f x = (M₃ x + p₁) * R x + (p₁ * α₃ + r₁) :=
        hDf_q0 h₁ a₁ b₁ p₁ r₁ ha₁ hb₁ hp₁ hq1_zero hr₁
      have hDM3_h2 : f2Deriv h₂ M₃ = fun _ => a₁ * b₂ + b₁ * a₂ := by
        ext x
        have : M₃ = a₁ • R₃ + b₁ • L₃ + fun _ => a₁ * b₁ := by ext y; simp [M₃]
        rw [this, f2Deriv_add, f2Deriv_add, f2Deriv_smul, f2Deriv_smul, f2Deriv_const, ha₂, hb₂]
        simp
      let c₄ : ZMod 2 := a₁ * b₂ + b₁ * a₂
      -- Helper: if R₄' = D_h f + const and f2Deriv h' R₄' = 1, we get Case B2!
      have hB2_from_R : ∀ (u v : Vec 8) (huK : u ∈ K) (hvK : v ∈ K)
          (hune : u ≠ 0) (hvne : v ≠ 0) (huvne : u ≠ v)
          (huq : f2Deriv u R₄' = 0) (hvq : f2Deriv v R₄' = fun _ => 1)
          (c0 : ZMod 2) (hDu : ∀ x, f2Deriv u f x = R x + c0),
          ∃ (P3' : MCProgram 8 3) (ha hb : Vec 8),
            ha ≠ 0 ∧ hb ≠ 0 ∧ ha ≠ hb ∧
            (∀ t : Fin 3, Invariant (P3'.gateFun t) ha ∧ Invariant (P3'.gateFun t) hb) ∧
            ((∀ x, f2Deriv hb (f2Deriv ha f) x = 1) ∧ f2Deriv ha f ∈ wireSpan P3' 3 ∧
             ∃ c : ZMod 2, ∃ Q ∈ wireSpan P3' 3, ∀ x, f2Deriv ha f x = c → f x = Q x) := by
        intro u v huK hvK hune hvne huvne huq hvq c0 hDu
        refine ⟨P3, u, v, hune, hvne, huvne, fun t => ⟨hP3inv u huK t, hP3inv v hvK t⟩, ?_, ?_, c0,
          α₃ • L₄' + Q₀, Submodule.add_mem _ (Submodule.smul_mem _ _ hL₄') hQ₀, ?_⟩
        · intro x
          have heq : f2Deriv u f = R + fun _ => c0 := funext hDu
          rw [heq, f2Deriv_add, f2Deriv_const, add_zero]
          change f2Deriv v (R₄' + fun _ => α₃) x = 1
          rw [f2Deriv_add, f2Deriv_const, hvq]; simp
        · have heq : f2Deriv u f = R + fun _ => c0 := funext hDu
          rw [heq]; exact Submodule.add_mem _ hR (Submodule.mem_sup_left (isAffine_const c0))
        · intro x hx
          have hRx : R x = 0 := by
            have := hDu x; rw [hx] at this
            calc R x = (R x + c0) + c0 := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = c0 + c0 := by rw [← this]
              _ = 0 := zmod2_add_self c0
          have hR4x : R₄' x = α₃ := by
            simp only [R, Pi.add_apply] at hRx
            calc R₄' x = (R₄' x + α₃) + α₃ := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = α₃ := by rw [hRx, zero_add]
          rw [hfeqB]; simp [hRx, hR4x, mul_comm]
      -- Now split into the 4 clean branches (c₄, c₅) ∈ {0, 1} × {0, 1}!
      rcases zmod2_eq_zero_or_one c₅ with hc5 | hc5
      · -- c₅ = 0: R₄' is invariant under BOTH h₁ and h₂!
        have hq2_zero : f2Deriv h₂ R₄' = 0 := by rw [hq₂, hc5]; rfl
        rcases zmod2_eq_zero_or_one c₄ with hc4 | hc4
        · -- Branch 1 (c₄ = 0, c₅ = 0): ALWAYS gives Case B1!
          -- Find nonzero h ∈ {h₁, h₂, h₁+h₂} with a_h = b_h = 0, and another h' ≠ h in {h₁, h₂, h₁+h₂}!
          have hex_kill : ∃ u v : Vec 8, u ∈ K ∧ v ∈ K ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧
              f2Deriv u L₃ = 0 ∧ f2Deriv u R₃ = 0 ∧ f2Deriv u R₄' = 0 ∧ f2Deriv v R₄' = 0 := by
            rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
            all_goals try (exfalso; simp only [c₄] at hc4; revert hc4; decide)
            · exact ⟨h₁, h₂, hh1K, hh2K, hh1ne, hh2ne, hh12ne, ha₁, hb₁, hq1_zero, hq2_zero⟩
            · exact ⟨h₁, h₂, hh1K, hh2K, hh1ne, hh2ne, hh12ne, ha₁, hb₁, hq1_zero, hq2_zero⟩
            · exact ⟨h₁, h₂, hh1K, hh2K, hh1ne, hh2ne, hh12ne, ha₁, hb₁, hq1_zero, hq2_zero⟩
            · exact ⟨h₁, h₂, hh1K, hh2K, hh1ne, hh2ne, hh12ne, ha₁, hb₁, hq1_zero, hq2_zero⟩
            · exact ⟨h₂, h₁, hh2K, hh1K, hh2ne, hh1ne, hh12ne.symm, ha₂, hb₂, hq2_zero, hq1_zero⟩
            · refine ⟨h₁ + h₂, h₁, K.add_mem hh1K hh2K, hh1K, ?_, hh1ne, ?_, ?_, ?_, ?_, hq1_zero⟩
              · intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
                  _ = h₂ := by rw [h, zero_add]
              · intro h; apply hh2ne; calc h₂ = h₁ + (h₁ + h₂) := by rw [← add_assoc, vec_add_self, zero_add]
                  _ = h₁ + h₁ := by rw [h]
                  _ = 0 := vec_add_self _
              · ext x; rw [f2Deriv_add_dir, ha₁, ha₂]; simp [f2Deriv_const]
              · ext x; rw [f2Deriv_add_dir, hb₁, hb₂]; simp [f2Deriv_const, zmod2_add_self]
              · ext x; rw [f2Deriv_add_dir, hq1_zero, hq2_zero]; simp [f2Deriv]
            · exact ⟨h₂, h₁, hh2K, hh1K, hh2ne, hh1ne, hh12ne.symm, ha₂, hb₂, hq2_zero, hq1_zero⟩
            · refine ⟨h₁ + h₂, h₁, K.add_mem hh1K hh2K, hh1K, ?_, hh1ne, ?_, ?_, ?_, ?_, hq1_zero⟩
              · intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
                  _ = h₂ := by rw [h, zero_add]
              · intro h; apply hh2ne; calc h₂ = h₁ + (h₁ + h₂) := by rw [← add_assoc, vec_add_self, zero_add]
                  _ = h₁ + h₁ := by rw [h]
                  _ = 0 := vec_add_self _
              · ext x; rw [f2Deriv_add_dir, ha₁, ha₂]; simp [f2Deriv_const, zmod2_add_self]
              · ext x; rw [f2Deriv_add_dir, hb₁, hb₂]; simp [f2Deriv_const]
              · ext x; rw [f2Deriv_add_dir, hq1_zero, hq2_zero]; simp [f2Deriv]
            · exact ⟨h₂, h₁, hh2K, hh1K, hh2ne, hh1ne, hh12ne.symm, ha₂, hb₂, hq2_zero, hq1_zero⟩
            · refine ⟨h₁ + h₂, h₁, K.add_mem hh1K hh2K, hh1K, ?_, hh1ne, ?_, ?_, ?_, ?_, hq1_zero⟩
              · intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
                  _ = h₂ := by rw [h, zero_add]
              · intro h; apply hh2ne; calc h₂ = h₁ + (h₁ + h₂) := by rw [← add_assoc, vec_add_self, zero_add]
                  _ = h₁ + h₁ := by rw [h]
                  _ = 0 := vec_add_self _
              · ext x; rw [f2Deriv_add_dir, ha₁, ha₂]; simp [f2Deriv_const, zmod2_add_self]
              · ext x; rw [f2Deriv_add_dir, hb₁, hb₂]; simp [f2Deriv_const, zmod2_add_self]
              · ext x; rw [f2Deriv_add_dir, hq1_zero, hq2_zero]; simp [f2Deriv]
          rcases hex_kill with ⟨u, v, huK, hvK, hune, hvne, huvne, huL, huR, huq, hvq⟩
          rcases hconst_K u huK with ⟨au, bu, pu, qu, ru, hau, hbu, hpu, hqu, hru⟩
          rcases hconst_K v hvK with ⟨av, bv, pv, qv, rv, hav, hbv, hpv, hqv, hrv⟩
          have hDu := hDf_q0 u 0 0 pu ru huL huR hpu huq hru
          have hDv := hDf_q0 v av bv pv rv hav hbv hpv hvq hrv
          have hpu1 : pu = 1 := by
            rcases zmod2_eq_zero_or_one pu with rfl | rfl
            · exfalso; apply hno u hune
              have heq : f2Deriv u f = fun _ => ru := funext fun x => by simpa using hDu x
              rw [heq]; exact isAffine_const ru
            · rfl
          refine ⟨P3, u, v, hune, hvne, huvne, fun t => ⟨hP3inv u huK t, hP3inv v hvK t⟩,
            Or.inr (Or.inl ⟨u, v, hune, hvne, huvne, α₃ + ru, pv * α₃ + rv, fun x hx => ?_⟩)⟩
          have hRx : R x = 0 := by
            have h1 := hDu x; rw [hpu1, hx] at h1
            simp only [zero_mul, add_zero, zero_add, one_mul] at h1
            calc R x = (R x + (α₃ + ru)) + (α₃ + ru) := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = (α₃ + ru) + (α₃ + ru) := by rw [← h1]
              _ = 0 := zmod2_add_self _
          rw [hDv x, hRx, mul_zero, zero_add]
        · -- Branch 3 (c₄ = 1, c₅ = 0): D_{h₁} D_{h₂} f = R => R is affine!
          -- Constant R => Case A; Nonconstant affine R => triple rank ≤ 2 (Case B3-rk2)!
          have hD12_eq_R : f2Deriv h₂ (f2Deriv h₁ f) = R := by
            ext x
            have h1 : f2Deriv h₁ f = (M₃ + fun _ => p₁) * R + fun _ => (p₁ * α₃ + r₁) :=
              funext fun y => by simpa using hDf1 y
            have hRq2 : f2Deriv h₂ R = 0 := by
              ext y; simp only [R, f2Deriv_add, Pi.add_apply, hq2_zero, f2Deriv_const, Pi.zero_apply, add_zero]
            rw [h1, f2Deriv_add, Pi.add_apply, f2Deriv_const, Pi.zero_apply, add_zero, f2Deriv_mul, hRq2]
            have hDM : f2Deriv h₂ (M₃ + fun _ => p₁) x = 1 := by
              rw [f2Deriv_add, Pi.add_apply, f2Deriv_const, Pi.zero_apply, add_zero, hDM3_h2]; exact hc4
            rw [hDM]; simp
          have hR_aff : IsAffine R := hD12_eq_R ▸ isCubic_isQuad_second_deriv_isAffine hcub h₁ h₂
          by_cases hRconst : ∃ c : ZMod 2, R = fun _ => c
          · -- Constant R: reduces to Case A!
            rcases hRconst with ⟨c, hRc⟩
            refine ⟨P3, u₁, u₂, hu1ne, hu2ne, hu12ne, fun t => ⟨hP3inv u₁ hu1K t, hP3inv u₂ hu2K t⟩, Or.inl ?_⟩
            have hR4c : R₄' = fun _ => c + α₃ := by
              ext x; have hx := congr_fun hRc x; simp only [R, Pi.add_apply] at hx
              calc R₄' x = (R₄' x + α₃) + α₃ := by rw [add_assoc, zmod2_add_self, add_zero]
                _ = c + α₃ := by rw [hx]
            exact hCaseA (Q₀ + (c + α₃) • L₄') (c • L₃) R₃ 0 0
              (Submodule.add_mem _ hQ₀ (Submodule.smul_mem _ _ hL₄'))
              (Submodule.smul_mem _ _ hL₃) hR₃ (Submodule.zero_mem _) (Submodule.zero_mem _)
              (by rw [hfeqB, hRc, hR4c]; ext x; simp; ring)
          · -- Nonconstant affine R: ALL THREE h ∈ {h₁, h₂, h₁+h₂} have quadRank (f2Deriv h f) ≤ 2!
            push Not at hRconst
            have hrk_q0 : ∀ h ∈ K, f2Deriv h R₄' = 0 → quadRank (f2Deriv h f) ≤ 2 := by
              intro h hh hhq
              rcases hconst_K h hh with ⟨ah, bh, ph, _, rh, ha, hb, hp, _, hr⟩
              have hDh := hDf_q0 h ah bh ph rh ha hb hp hhq hr
              have heq : f2Deriv h f = R * (fun x => ah * R₃ x + bh * L₃ x + ah * bh + ph) +
                  fun _ => (ph * α₃ + rh) := funext fun x => by rw [hDh x, mul_comm]; rfl
              rw [heq, quadRank_add_affine _ _ (isAffine_const _)]
              have hq_mul : IsQuad (R * (fun x => ah * R₃ x + bh * L₃ x + ah * bh + ph)) := by
                have h2eq : R * (fun x => ah * R₃ x + bh * L₃ x + ah * bh + ph) =
                    f2Deriv h f + fun _ => (ph * α₃ + rh) := by
                  rw [heq, add_assoc]; ext x; simp [zmod2_add_self]
                rw [h2eq]; exact isQuad_add (hcub h) (isQuad_const _)
              exact aff_mul_eq_quad_rank_le_2 hR_aff hRconst hq_mul
            have hq12_zero : f2Deriv (h₁ + h₂) R₄' = 0 := by
              ext x; rw [f2Deriv_add_dir, hq1_zero, hq2_zero]; simp [f2Deriv]
            refine ⟨P3, h₁, h₂, hh1ne, hh2ne, hh12ne, fun t => ⟨hP3inv h₁ hh1K t, hP3inv h₂ hh2K t⟩,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨hrk_q0 h₁ hh1K hq1_zero, hrk_q0 h₂ hh2K hq2_zero,
                hrk_q0 (h₁ + h₂) (K.add_mem hh1K hh2K) hq12_zero⟩)))⟩
      · -- c₅ = 1: f2Deriv h₂ R₄' = 1!
        have hq2_one : f2Deriv h₂ R₄' = fun _ => 1 := by rw [hq₂, hc5]
        rcases zmod2_eq_zero_or_one c₄ with hc4 | hc4
        · -- Branch 2 (c₄ = 0, c₅ = 1): either Case B2 or Case B-rk2!
          by_cases hab1 : a₁ = 0 ∧ b₁ = 0
          · -- Sub-branch 2a: a₁ = b₁ = 0 => M₃ = 0 => D_{h₁} f = p₁ * R + const!
            have hM30 : M₃ = 0 := by ext x; simp [M₃, hab1.1, hab1.2]
            have hp1_1 : p₁ = 1 := by
              rcases zmod2_eq_zero_or_one p₁ with rfl | rfl
              · exfalso; apply hno h₁ hh1ne
                have heq : f2Deriv h₁ f = fun _ => r₁ := funext fun x => by simpa [hM30] using hDf1 x
                rw [heq]; exact isAffine_const r₁
              · rfl
            have hDu : ∀ x, f2Deriv h₁ f x = R x + (α₃ + r₁) := fun x => by
              have := hDf1 x; simp [hM30, hp1_1] at this; exact this
            rcases hB2_from_R h₁ h₂ hh1K hh2K hh1ne hh2ne hh12ne hq1_zero hq2_one (α₃ + r₁) hDu with
              ⟨P3', ha, hb, hane, hbne, habne, hinv', hB2⟩
            exact ⟨P3', ha, hb, hane, hbne, habne, hinv', Or.inr (Or.inr (Or.inl hB2))⟩
          · -- Sub-branch 2b: (a₁, b₁) ≠ (0, 0) and a₁ b₂ + b₁ a₂ = 0!
            -- Pick λ ∈ {0, 1} so h₂' = h₂ + λ • h₁ has a_{h₂'} = b_{h₂'} = 0 and STILL q_{h₂'} = 1!
            have hex_h2' : ∃ h₂' : Vec 8, h₂' ∈ K ∧ h₂' ≠ 0 ∧ h₁ ≠ h₂' ∧
                f2Deriv h₂' L₃ = 0 ∧ f2Deriv h₂' R₃ = 0 ∧ f2Deriv h₂' R₄' = fun _ => 1 := by
              rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
              rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
              all_goals try (exfalso; exact hab1 ⟨rfl, rfl⟩)
              all_goals try (exfalso; simp only [c₄] at hc4; revert hc4; decide)
              · exact ⟨h₂, hh2K, hh2ne, hh12ne, ha₂, hb₂, hq2_one⟩
              · refine ⟨h₁ + h₂, K.add_mem hh1K hh2K, ?_, ?_, ?_, ?_, ?_⟩
                · intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
                    _ = h₂ := by rw [h, zero_add]
                · intro h; apply hh2ne; calc h₂ = h₁ + (h₁ + h₂) := by rw [← add_assoc, vec_add_self, zero_add]
                    _ = h₁ + h₁ := by rw [← h]
                    _ = 0 := vec_add_self _
                · ext x; rw [f2Deriv_add_dir, ha₁, ha₂]; simp [f2Deriv_const]
                · ext x; rw [f2Deriv_add_dir, hb₁, hb₂]; simp [f2Deriv_const, zmod2_add_self]
                · ext x; rw [f2Deriv_add_dir, hq1_zero, hq2_one]; simp [f2Deriv_const]
              · exact ⟨h₂, hh2K, hh2ne, hh12ne, ha₂, hb₂, hq2_one⟩
              · refine ⟨h₁ + h₂, K.add_mem hh1K hh2K, ?_, ?_, ?_, ?_, ?_⟩
                · intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
                    _ = h₂ := by rw [h, zero_add]
                · intro h; apply hh2ne; calc h₂ = h₁ + (h₁ + h₂) := by rw [← add_assoc, vec_add_self, zero_add]
                    _ = h₁ + h₁ := by rw [← h]
                    _ = 0 := vec_add_self _
                · ext x; rw [f2Deriv_add_dir, ha₁, ha₂]; simp [f2Deriv_const, zmod2_add_self]
                · ext x; rw [f2Deriv_add_dir, hb₁, hb₂]; simp [f2Deriv_const]
                · ext x; rw [f2Deriv_add_dir, hq1_zero, hq2_one]; simp [f2Deriv_const]
              · exact ⟨h₂, hh2K, hh2ne, hh12ne, ha₂, hb₂, hq2_one⟩
              · refine ⟨h₁ + h₂, K.add_mem hh1K hh2K, ?_, ?_, ?_, ?_, ?_⟩
                · intro h; apply hh12ne; calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
                    _ = h₂ := by rw [h, zero_add]
                · intro h; apply hh2ne; calc h₂ = h₁ + (h₁ + h₂) := by rw [← add_assoc, vec_add_self, zero_add]
                    _ = h₁ + h₁ := by rw [← h]
                    _ = 0 := vec_add_self _
                · ext x; rw [f2Deriv_add_dir, ha₁, ha₂]; simp [f2Deriv_const, zmod2_add_self]
                · ext x; rw [f2Deriv_add_dir, hb₁, hb₂]; simp [f2Deriv_const, zmod2_add_self]
                · ext x; rw [f2Deriv_add_dir, hq1_zero, hq2_one]; simp [f2Deriv_const]
            rcases hex_h2' with ⟨h₂', hh2'K, hh2'ne, hh12'ne, ha2', hb2', hq2'⟩
            -- Compute D_{h₁}(D_{h₂'} f): since g₃ is h₂'-invariant and D_{h₂'} R₄' = 1,
            -- D_{h₂'} f = g₃ + p₂'(R₄'+1) + L₄' + r₂', so D_{h₁}(D_{h₂'} f) = M₃ + p₁!
            rcases hconst_K h₂' hh2'K with ⟨_, _, p₂', _, r₂', _, _, hp2', _, hr2'⟩
            have hD12' : f2Deriv h₁ (f2Deriv h₂' f) = M₃ + fun _ => p₁ := by
              have hDg3_0 : f2Deriv h₂' (L₃ * R₃) = 0 := by
                ext x; rw [f2Deriv_mul, ha2', hb2']; simp
              have hDR2' : f2Deriv h₂' R = fun _ => 1 := by
                ext x; simp only [R, f2Deriv_add, Pi.add_apply, hq2', f2Deriv_const, Pi.zero_apply, add_zero]
              have hDf2' : f2Deriv h₂' f = L₃ * R₃ + p₂' • R₄' + L₄' + fun _ => (p₂' + r₂') := by
                ext x; rw [hfeqB, f2Deriv_add, f2Deriv_add, Pi.add_apply, Pi.add_apply,
                  f2Deriv_mul, hDg3_0, hDR2', f2Deriv_mul, hq2', hp2', hr2']; simp; ring
              rw [hDf2']
              ext x
              rw [f2Deriv_add, f2Deriv_add, f2Deriv_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
                  f2Deriv_smul, Pi.smul_apply, hq1_zero, hp₁, f2Deriv_const, f2Deriv_mul, ha₁, hb₁]
              simp [M₃]; ring
            have hM3p1_aff : IsAffine (M₃ + fun _ => p₁) :=
              hD12' ▸ isCubic_isQuad_second_deriv_isAffine hcub h₂' h₁
            by_cases hconst : ∃ c : ZMod 2, (M₃ + fun _ => p₁) = fun _ => c
            · rcases hconst with ⟨c, hc⟩
              rcases zmod2_eq_zero_or_one c with rfl | rfl
              · exfalso; apply hno h₁ hh1ne
                have heq : f2Deriv h₁ f = fun _ => (p₁ * α₃ + r₁) := funext fun x => by
                  have hx := congr_fun hc x; simp only [Pi.add_apply] at hx
                  rw [hDf1 x, hx, zero_mul, zero_add]
                rw [heq]; exact isAffine_const _
              · have hDu : ∀ x, f2Deriv h₁ f x = R x + (p₁ * α₃ + r₁) := fun x => by
                  have hx := congr_fun hc x; simp only [Pi.add_apply] at hx
                  rw [hDf1 x, hx, one_mul]
                rcases hB2_from_R h₁ h₂' hh1K hh2'K hh1ne hh2'ne hh12'ne hq1_zero hq2' (p₁ * α₃ + r₁) hDu with
                  ⟨P3', ha, hb, hane, hbne, habne, hinv', hB2⟩
                exact ⟨P3', ha, hb, hane, hbne, habne, hinv', Or.inr (Or.inr (Or.inl hB2))⟩
            · push Not at hconst
              have hrk1 : quadRank (f2Deriv h₁ f) ≤ 2 := by
                have heq : f2Deriv h₁ f = (M₃ + fun _ => p₁) * R + fun _ => (p₁ * α₃ + r₁) :=
                  funext fun x => by simpa using hDf1 x
                rw [heq, quadRank_add_affine _ _ (isAffine_const _)]
                have hqm : IsQuad ((M₃ + fun _ => p₁) * R) := by
                  have : (M₃ + fun _ => p₁) * R = f2Deriv h₁ f + fun _ => (p₁ * α₃ + r₁) := by
                    rw [heq, add_assoc]; ext x; simp [zmod2_add_self]
                  rw [this]; exact isQuad_add (hcub h₁) (isQuad_const _)
                exact aff_mul_eq_quad_rank_le_2 hM3p1_aff hconst hqm
              exact ⟨P3, h₁, h₂', hh1ne, hh2'ne, hh12'ne, fun t => ⟨hP3inv h₁ hh1K t, hP3inv h₂' hh2'K t⟩,
                Or.inr (Or.inr (Or.inr (Or.inr ⟨hrk1, R₄', L₄', L₃, R₃, Q₀, α₃,
                  hR₄', hL₄', hL₃, hR₃, hQ₀, hq1_zero, hq2', hfeqB⟩)))⟩
        · -- Branch 4 (c₄ = 1, c₅ = 1): D_{h₂}(D_{h₁} f) = M₃ + R + const => M₃ + R affine!
          have hDR2 : f2Deriv h₂ R = fun _ => 1 := by
            ext x; simp only [R, f2Deriv_add, Pi.add_apply, hq2_one, f2Deriv_const, Pi.zero_apply, add_zero]
          have hD12 : f2Deriv h₂ (f2Deriv h₁ f) = (M₃ + fun _ => p₁) + R + fun _ => 1 := by
            have h1 : f2Deriv h₁ f = (M₃ + fun _ => p₁) * R + fun _ => (p₁ * α₃ + r₁) :=
              funext fun y => by simpa using hDf1 y
            have hDM : f2Deriv h₂ (M₃ + fun _ => p₁) = fun _ => 1 := by
              ext x; rw [f2Deriv_add, Pi.add_apply, f2Deriv_const, Pi.zero_apply, add_zero, hDM3_h2]; exact hc4
            ext x; rw [h1, f2Deriv_add, Pi.add_apply, f2Deriv_const, Pi.zero_apply, add_zero,
              f2Deriv_mul, hDM, hDR2]; simp; ring
          let L' : BFun 8 := (M₃ + fun _ => p₁) + R
          have hL'_aff : IsAffine L' := by
            have heq : L' = f2Deriv h₂ (f2Deriv h₁ f) + fun _ => 1 := by
              rw [hD12, add_assoc]; ext x; simp [L', zmod2_add_self]
            rw [heq]; exact isAffine_add (isCubic_isQuad_second_deriv_isAffine hcub h₁ h₂) (isAffine_const 1)
          have hDf1_L' : ∀ x, f2Deriv h₁ f x = (L' x + 1) * R x + (p₁ * α₃ + r₁) := by
            intro x
            rw [hDf1 x]
            have hRsq : R x * R x = R x := zmod2_mul_self (R x)
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            simp only [L', Pi.add_apply]
            calc (M₃ x + p₁) * R x + (p₁ * α₃ + r₁)
                = (M₃ x + p₁) * R x + (p₁ * α₃ + r₁) + (R x * R x + R x) := by rw [hRsq, zmod2_add_self, add_zero]
              _ = (M₃ x + p₁ + R x + 1) * R x + (p₁ * α₃ + r₁) := by ring
          let L'' : BFun 8 := L' + fun _ => 1
          have hL''_aff : IsAffine L'' := isAffine_add hL'_aff (isAffine_const 1)
          by_cases hconst : ∃ c : ZMod 2, L'' = fun _ => c
          · rcases hconst with ⟨c, hc⟩
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · exfalso; apply hno h₁ hh1ne
              have heq : f2Deriv h₁ f = fun _ => (p₁ * α₃ + r₁) := funext fun x => by
                have hx := congr_fun hc x; simp only [L'', Pi.add_apply] at hx
                rw [hDf1_L' x, hx, zero_mul, zero_add]
              rw [heq]; exact isAffine_const _
            · have hDu : ∀ x, f2Deriv h₁ f x = R x + (p₁ * α₃ + r₁) := fun x => by
                have hx := congr_fun hc x; simp only [L'', Pi.add_apply] at hx
                rw [hDf1_L' x, hx, one_mul]
              rcases hB2_from_R h₁ h₂ hh1K hh2K hh1ne hh2ne hh12ne hq1_zero hq2_one (p₁ * α₃ + r₁) hDu with
                ⟨P3', ha, hb, hane, hbne, habne, hinv', hB2⟩
              exact ⟨P3', ha, hb, hane, hbne, habne, hinv', Or.inr (Or.inr (Or.inl hB2))⟩
          · push Not at hconst
            have hrk1 : quadRank (f2Deriv h₁ f) ≤ 2 := by
              have heq : f2Deriv h₁ f = L'' * R + fun _ => (p₁ * α₃ + r₁) :=
                funext fun x => by simpa [L''] using hDf1_L' x
              rw [heq, quadRank_add_affine _ _ (isAffine_const _)]
              have hqm : IsQuad (L'' * R) := by
                have : L'' * R = f2Deriv h₁ f + fun _ => (p₁ * α₃ + r₁) := by
                  rw [heq, add_assoc]; ext x; simp [zmod2_add_self]
                rw [this]; exact isQuad_add (hcub h₁) (isQuad_const _)
              exact aff_mul_eq_quad_rank_le_2 hL''_aff hconst hqm
            exact ⟨P3, h₁, h₂, hh1ne, hh2ne, hh12ne, fun t => ⟨hP3inv h₁ hh1K t, hP3inv h₂ hh2K t⟩,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨hrk1, R₄', L₄', L₃, R₃, Q₀, α₃,
                hR₄', hL₄', hL₃, hR₃, hQ₀, hq1_zero, hq2_one, hfeqB⟩)))⟩

/-! ## Section 4.0: Shared Stage 4 Utilities (`Fin 256 ↔ Vec 8`, Padding, Submatrix Rank, Symmetry Transport) -/

/-- Pad any circuit with one dummy `0 * 0` gate, increasing `mcSize` by `1` while computing the same `F`. -/
lemma MCCircuit.padOne {n m : ℕ} (C : MCCircuit n m) :
    ∃ C' : MCCircuit n m, C'.mcSize = C.mcSize + 1 ∧ ∀ F, C.computes F → C'.computes F := by
  let zeroAff : MCAffine (n + C.mcSize) := ⟨0, fun _ => 0⟩
  let prog' : MCProgram n (C.mcSize + 1) := MCProgram.gate C.program ⟨zeroAff, zeroAff⟩
  let liftAff : MCAffine (n + C.mcSize) → MCAffine (n + (C.mcSize + 1)) := fun a =>
    ⟨a.const, Fin.lastCases 0 a.mask⟩
  refine ⟨⟨C.mcSize + 1, prog', fun j => liftAff (C.outputs j)⟩, rfl, ?_⟩
  intro F hC x j
  have hev : (liftAff (C.outputs j)).eval (prog'.allWires x) =
      (C.outputs j).eval (C.program.allWires x) := by
    simp only [MCAffine.eval, liftAff]
    congr 1
    change ∑ i : Fin ((n + C.mcSize) + 1), Fin.lastCases 0 (C.outputs j).mask i * prog'.allWires x i = _
    rw [Fin.sum_univ_castSucc, Fin.lastCases_last, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [prog', MCProgram.allWires, Fin.snoc_castSucc]
  exact hev.trans (hC x j)

/-- Rectangular left-inverse rank lower bound: if an `k×k` principal/selected submatrix of `M`
has a left inverse `Minv`, then `k ≤ M.rank`. -/
lemma matrix_rank_ge_of_submatrix_left_inv {n k : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (idx : Fin k → Fin n) (Minv : Matrix (Fin k) (Fin k) (ZMod 2))
    (hinv : Minv * Matrix.of (fun i j => M (idx i) (idx j)) = 1) : k ≤ M.rank := by
  let Msub : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun i j => M (idx i) (idx j)
  have hli : LinearIndependent (ZMod 2)
      (fun j : Fin k => (⟨M.mulVec (Pi.single (idx j) 1), LinearMap.mem_range_self M.mulVecLin _⟩ :
        LinearMap.range M.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]; intro w hw
    have hmv : Msub.mulVec w = 0 := by
      have h := congr_arg Subtype.val hw
      ext r
      have hr := congr_fun h (idx r)
      simpa [Msub, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_comm] using hr
    have hw0 : w = 0 := by
      calc w = (1 : Matrix (Fin k) (Fin k) (ZMod 2)).mulVec w := (Matrix.one_mulVec w).symm
        _ = (Minv * Msub).mulVec w := by rw [hinv]
        _ = Minv.mulVec (Msub.mulVec w) := (Matrix.mulVec_mulVec w Minv Msub).symm
        _ = Minv.mulVec 0 := by rw [hmv]
        _ = 0 := Matrix.mulVec_zero Minv
    intro j; exact congr_fun hw0 j
  have hcard := LinearIndependent.fintype_card_le_finrank hli
  simpa [Matrix.rank, Fintype.card_fin] using hcard

/-- Any alternating polar matrix `W = polarMat B` whose column space lies in `span {u, v}`
(where `u, v` possess dual vectors `e₁, e₂`) MUST be either `0` or `wedgeMat u v`! -/
lemma alt_matrix_range_le_span2 {n : ℕ} {B : BFun n} (hBq : IsQuad B)
    (u v e₁ e₂ : Vec n)
    (h11 : dotProduct u e₁ = 1) (h12 : dotProduct v e₁ = 0)
    (h21 : dotProduct u e₂ = 0) (h22 : dotProduct v e₂ = 1)
    (hle : LinearMap.range (polarMat B).mulVecLin ≤ Submodule.span (ZMod 2) ({u, v} : Set (Vec n))) :
    polarMat B = 0 ∨ polarMat B = wedgeMat u v := by
  set W := polarMat B
  have horth : ∀ x : Vec n, dotProduct u x = 0 → dotProduct v x = 0 → W.mulVec x = 0 := by
    intro x hux hvx
    ext i
    have h1 : dotProduct (Pi.single i 1) (W.mulVec x) = W.mulVec x i := by simp [dotProduct, Pi.single_apply]
    rw [← h1, ← polarForm_eq_dotProduct_polarMat hBq, polarForm_symm, polarForm_eq_dotProduct_polarMat hBq]
    have hmem : W.mulVec (Pi.single i 1) ∈ Submodule.span (ZMod 2) ({u, v} : Set (Vec n)) :=
      hle (LinearMap.mem_range_self W.mulVecLin (Pi.single i 1))
    rw [Submodule.mem_span_pair] at hmem
    rcases hmem with ⟨a, b, hab⟩
    rw [← hab, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm x u,
      dotProduct_comm x v, hux, hvx]; simp
  have hdiag : ∀ z : Vec n, dotProduct z (W.mulVec z) = 0 := fun z => by
    rw [← polarForm_eq_dotProduct_polarMat hBq, polarForm_self]
  have hsym : ∀ x y : Vec n, dotProduct x (W.mulVec y) = dotProduct y (W.mulVec x) := fun x y => by
    rw [← polarForm_eq_dotProduct_polarMat hBq, polarForm_symm, polarForm_eq_dotProduct_polarMat hBq]
  let c : ZMod 2 := dotProduct e₁ (W.mulVec e₂)
  have hWeq : W = c • wedgeMat u v := by
    ext i j
    let x : Vec n := Pi.single i 1
    let y : Vec n := Pi.single j 1
    have hEntry : W i j = dotProduct x (W.mulVec y) := by
      simp [x, y, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hEntry]
    let xk : Vec n := x + dotProduct u x • e₁ + dotProduct v x • e₂
    let yk : Vec n := y + dotProduct u y • e₁ + dotProduct v y • e₂
    have hxk_u : dotProduct u xk = 0 := by
      simp only [xk, dotProduct_add, dotProduct_smul, smul_eq_mul, h11, h21, mul_one, mul_zero, add_zero, zmod2_add_self]
    have hxk_v : dotProduct v xk = 0 := by
      simp only [xk, dotProduct_add, dotProduct_smul, smul_eq_mul, h12, h22, mul_one, mul_zero, add_zero]
      exact zmod2_add_self _
    have hyk_u : dotProduct u yk = 0 := by
      simp only [yk, dotProduct_add, dotProduct_smul, smul_eq_mul, h11, h21, mul_one, mul_zero, add_zero, zmod2_add_self]
    have hyk_v : dotProduct v yk = 0 := by
      simp only [yk, dotProduct_add, dotProduct_smul, smul_eq_mul, h12, h22, mul_one, mul_zero, add_zero]
      exact zmod2_add_self _
    have hx_dec : x = xk + dotProduct u x • e₁ + dotProduct v x • e₂ := by
      ext t; simp only [xk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc x t = x t + 2 * (dotProduct u x * e₁ t + dotProduct v x * e₂ t) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    have hy_dec : y = yk + dotProduct u y • e₁ + dotProduct v y • e₂ := by
      ext t; simp only [yk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc y t = y t + 2 * (dotProduct u y * e₁ t + dotProduct v y * e₂ t) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    have hWy : W.mulVec y = dotProduct u y • W.mulVec e₁ + dotProduct v y • W.mulVec e₂ := by
      conv_lhs => rw [hy_dec]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, horth yk hyk_u hyk_v, zero_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hxk_zero : dotProduct xk (W.mulVec e₁) = 0 ∧ dotProduct xk (W.mulVec e₂) = 0 :=
      ⟨by rw [hsym, horth xk hxk_u hxk_v, dotProduct_zero],
       by rw [hsym, horth xk hxk_u hxk_v, dotProduct_zero]⟩
    rw [hWy]
    conv_lhs => rw [hx_dec]
    rw [add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      hxk_zero.1, hxk_zero.2, hdiag e₁, hdiag e₂, hsym e₂ e₁]
    have hux : dotProduct u x = u i := by simp [x, dotProduct, Pi.single_apply]
    have hvx : dotProduct v x = v i := by simp [x, dotProduct, Pi.single_apply]
    have huy : dotProduct u y = u j := by simp [y, dotProduct, Pi.single_apply]
    have hvy : dotProduct v y = v j := by simp [y, dotProduct, Pi.single_apply]
    simp only [hux, hvx, huy, hvy, Matrix.smul_apply, smul_eq_mul, wedgeMat, c, mul_zero, add_zero, zero_add]
    ring
  rcases zmod2_eq_zero_or_one c with hc | hc
  · left; rw [hWeq, hc, zero_smul]
  · right; rw [hWeq, hc, one_smul]

/-- `MCProgram.substAffine` preserves `wireSpan` membership! -/
lemma MCProgram.substAffine_wireSpan {n n' g : ℕ} (P : MCProgram n' g)
    (x₀ : Vec n') (ι : Vec n →ₗ[ZMod 2] Vec n') {s : ℕ} {f : BFun n'}
    (hf : f ∈ wireSpan P s) :
    (fun y => f (x₀ + ι y)) ∈ wireSpan (P.substAffine x₀ ι) s := by
  rw [wireSpan_mem_iff_exists_comb] at hf ⊢
  rcases hf with ⟨a, c, ha, hc, rfl⟩
  refine ⟨fun y => a (x₀ + ι y), c, isAffine_comp_affine x₀ ι ha, hc, ?_⟩
  ext y
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MCProgram.gateFun]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [P.substAffine_allWires_gate x₀ ι y t]

/-- `quadRank` is preserved under invertible affine change of variables! -/
lemma quadRank_comp_affine_eq {n : ℕ} {f : BFun n} (hf : IsQuad f)
    (x₀ : Vec n) (ι ιinv : Vec n →ₗ[ZMod 2] Vec n)
    (_hL : ∀ x, ιinv (ι x) = x) (hR : ∀ x, ι (ιinv x) = x) :
    quadRank (fun y => f (x₀ + ι y)) = quadRank f := by
  have hle1 : quadRank (fun y => f (x₀ + ι y)) ≤ quadRank f := by
    unfold quadRank
    rw [polarMat_comp_affine x₀ ι hf]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  have hle2 : quadRank f ≤ quadRank (fun y => f (x₀ + ι y)) := by
    let g : BFun n := fun y => f (x₀ + ι y)
    have hgq : IsQuad g := isQuad_comp_affine x₀ ι hf
    have hfeq : f = fun z => g (ιinv x₀ + ιinv z) := by
      ext z; simp only [g, map_add, hR, ← add_assoc, vec_add_self, zero_add]
    change quadRank f ≤ quadRank g
    conv_lhs => rw [hfeq]
    unfold quadRank
    rw [polarMat_comp_affine (ιinv x₀) ιinv hgq]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle1 hle2

/-! ### Fast `Fin 256 ↔ Vec 8` and `Bool ↔ ZMod 2` Bridge -/

def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma boolToZ2_and (a b : Bool) : boolToZ2 (and a b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> decide

lemma zmod2_eq_boolToZ2 (a : ZMod 2) : a = boolToZ2 (a == 1) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

def bit8 (m i : Nat) : Bool := m.testBit i

lemma forall_fin256_of_16x16 (P : Fin 256 → Prop)
    (h : ∀ (hi lo : Fin 16), P ⟨hi.val * 16 + lo.val, by omega⟩) : ∀ m : Fin 256, P m := fun m => by
  have heq : m = ⟨(m.val / 16) * 16 + m.val % 16, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq]; exact h ⟨m.val / 16, by omega⟩ ⟨m.val % 16, by omega⟩

def allFin256 (p : Fin 256 → Bool) : Bool :=
  (List.finRange 16).all fun hi => (List.finRange 16).all fun lo => p ⟨hi.val * 16 + lo.val, by omega⟩

lemma allFin256_eq_true (p : Fin 256 → Bool) :
    allFin256 p = true ↔ ∀ m : Fin 256, p m = true := by
  constructor
  · intro h m
    have heq : m = ⟨(m.val / 16) * 16 + m.val % 16, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    have h1 := List.all_eq_true.mp h ⟨m.val / 16, by omega⟩ (List.mem_finRange _)
    exact List.all_eq_true.mp h1 ⟨m.val % 16, by omega⟩ (List.mem_finRange _)
  · intro h
    rw [allFin256, List.all_eq_true]
    intro hi _
    rw [List.all_eq_true]
    intro lo _
    exact h ⟨hi.val * 16 + lo.val, by omega⟩

def fin256ToVec (m : Fin 256) : Vec 8 := fun i => boolToZ2 (bit8 m.val i.val)

def vecToFin256 (v : Vec 8) : Fin 256 :=
  ⟨∑ i : Fin 8, if v i = 1 then 2 ^ i.val else 0, by
    have h : ∑ i : Fin 8, (if v i = 1 then 2 ^ i.val else 0) ≤ ∑ i : Fin 8, 2 ^ i.val :=
      Finset.sum_le_sum fun i _ => by by_cases hv : v i = 1 <;> simp [hv]
    have hsum : ∑ i : Fin 8, 2 ^ i.val = 255 := by decide
    omega⟩

lemma vecToFin256_bit8 (v : Vec 8) (i : Fin 8) :
    boolToZ2 (bit8 (vecToFin256 v).val i.val) = v i := by
  have hdec : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : ZMod 2) (i : Fin 8),
      let val := (if b0 = 1 then 1 else 0) + (if b1 = 1 then 2 else 0) +
                 (if b2 = 1 then 4 else 0) + (if b3 = 1 then 8 else 0) +
                 (if b4 = 1 then 16 else 0) + (if b5 = 1 then 32 else 0) +
                 (if b6 = 1 then 64 else 0) + (if b7 = 1 then 128 else 0)
      boolToZ2 (bit8 val i.val) = ![b0, b1, b2, b3, b4, b5, b6, b7] i := by decide
  have hsum : (vecToFin256 v).val =
      (if v 0 = 1 then 1 else 0) + (if v 1 = 1 then 2 else 0) +
      (if v 2 = 1 then 4 else 0) + (if v 3 = 1 then 8 else 0) +
      (if v 4 = 1 then 16 else 0) + (if v 5 = 1 then 32 else 0) +
      (if v 6 = 1 then 64 else 0) + (if v 7 = 1 then 128 else 0) := by
    simp only [vecToFin256, Fin.sum_univ_eight]; rfl
  rw [hsum, hdec (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) i]
  fin_cases i <;> rfl

lemma fin256ToVec_vecToFin256 (v : Vec 8) : fin256ToVec (vecToFin256 v) = v :=
  funext fun i => vecToFin256_bit8 v i

lemma vecToFin256_fin256ToVec (m : Fin 256) : vecToFin256 (fin256ToVec m) = m := by
  have hdec : ∀ m : Fin 256,
      (if bit8 m.val 0 then 1 else 0) + (if bit8 m.val 1 then 2 else 0) +
      (if bit8 m.val 2 then 4 else 0) + (if bit8 m.val 3 then 8 else 0) +
      (if bit8 m.val 4 then 16 else 0) + (if bit8 m.val 5 then 32 else 0) +
      (if bit8 m.val 6 then 64 else 0) + (if bit8 m.val 7 then 128 else 0) = m.val :=
    forall_fin256_of_16x16 _ (by decide)
  apply Fin.ext
  have h1 : ∀ i : Fin 8, (if fin256ToVec m i = 1 then 2 ^ i.val else 0) =
      if bit8 m.val i.val then 2 ^ i.val else 0 := fun i => by
    by_cases h : bit8 m.val i.val = true <;> simp [fin256ToVec, boolToZ2, h]
  simp only [vecToFin256, h1, Fin.sum_univ_eight]
  exact hdec m

lemma vecToFin256_eq_zero_iff (v : Vec 8) : vecToFin256 v = 0 ↔ v = 0 := by
  constructor
  · intro h; rw [← fin256ToVec_vecToFin256 v, h]; ext i; fin_cases i <;> decide
  · rintro rfl; apply Fin.ext; decide

lemma vecToFin256_injective : Function.Injective vecToFin256 := fun a b h => by
  rw [← fin256ToVec_vecToFin256 a, ← fin256ToVec_vecToFin256 b, h]

def fin256Xor (a b : Fin 256) : Fin 256 :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 8) a.isLt b.isLt⟩

lemma fin256ToVec_xor (a b : Fin 256) :
    fin256ToVec (fin256Xor a b) = fin256ToVec a + fin256ToVec b := by
  ext i; simp only [fin256ToVec, fin256Xor, bit8, Pi.add_apply, Nat.testBit_xor, boolToZ2_xor]

lemma vecToFin256_add (u v : Vec 8) :
    vecToFin256 (u + v) = fin256Xor (vecToFin256 u) (vecToFin256 v) := by
  have h1 := fin256ToVec_xor (vecToFin256 u) (vecToFin256 v)
  rw [fin256ToVec_vecToFin256, fin256ToVec_vecToFin256] at h1
  rw [← h1, vecToFin256_fin256ToVec]

/-! ## Section 4.1: Orbit 3 Lower Bound (`MC(det₃|_{tr=0}) ≥ 6`) -/

def tr0Bool (m : Nat) : Bool :=
  let a := bit8 m 0; let b := bit8 m 1; let c := bit8 m 2; let d := bit8 m 3
  let e := bit8 m 4; let f := bit8 m 5; let g := bit8 m 6; let h := bit8 m 7
  xor (and a (and f h))
    (xor (and b (xor (and d (xor a e)) (and f g)))
         (and c (xor (and d h) (and e g))))

lemma det3_rk3_tr0_eq_tr0Bool (x : Vec 8) :
    det3_rk3_tr0 x = boolToZ2 (tr0Bool (vecToFin256 x).val) := by
  have hb0 : boolToZ2 (bit8 (vecToFin256 x).val 0) = x 0 := vecToFin256_bit8 x 0
  have hb1 : boolToZ2 (bit8 (vecToFin256 x).val 1) = x 1 := vecToFin256_bit8 x 1
  have hb2 : boolToZ2 (bit8 (vecToFin256 x).val 2) = x 2 := vecToFin256_bit8 x 2
  have hb3 : boolToZ2 (bit8 (vecToFin256 x).val 3) = x 3 := vecToFin256_bit8 x 3
  have hb4 : boolToZ2 (bit8 (vecToFin256 x).val 4) = x 4 := vecToFin256_bit8 x 4
  have hb5 : boolToZ2 (bit8 (vecToFin256 x).val 5) = x 5 := vecToFin256_bit8 x 5
  have hb6 : boolToZ2 (bit8 (vecToFin256 x).val 6) = x 6 := vecToFin256_bit8 x 6
  have hb7 : boolToZ2 (bit8 (vecToFin256 x).val 7) = x 7 := vecToFin256_bit8 x 7
  simp only [tr0Bool, boolToZ2_xor, boolToZ2_and]
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  simp only [det3_rk3_tr0]
  have ha : x 0 * x 0 = x 0 := zmod2_mul_self _
  have he : x 4 * x 4 = x 4 := zmod2_mul_self _
  have h04 : x 0 * (x 4 * (x 0 + x 4)) = 0 := by
    calc x 0 * (x 4 * (x 0 + x 4)) = (x 0 * x 0) * x 4 + x 0 * (x 4 * x 4) := by ring
      _ = x 0 * x 4 + x 0 * x 4 := by rw [ha, he]
      _ = 0 := zmod2_add_self _
  calc x 0 * (x 4 * (x 0 + x 4) + x 5 * x 7) + x 1 * (x 3 * (x 0 + x 4) + x 5 * x 6) +
        x 2 * (x 3 * x 7 + x 4 * x 6)
      = x 0 * (x 4 * (x 0 + x 4)) + x 0 * (x 5 * x 7) + x 1 * (x 3 * (x 0 + x 4) + x 5 * x 6) +
        x 2 * (x 3 * x 7 + x 4 * x 6) := by ring
    _ = _ := by rw [h04, zero_add]; ring

def tr0DerivBool (h x : Nat) : Bool := xor (tr0Bool (x ^^^ h)) (tr0Bool x)

lemma tr0_f2Deriv_eq_bool (h x : Vec 8) :
    f2Deriv h det3_rk3_tr0 x = boolToZ2 (tr0DerivBool (vecToFin256 h).val (vecToFin256 x).val) := by
  have hadd : vecToFin256 (x + h) = fin256Xor (vecToFin256 x) (vecToFin256 h) := by
    have h1 := fin256ToVec_xor (vecToFin256 x) (vecToFin256 h)
    rw [fin256ToVec_vecToFin256, fin256ToVec_vecToFin256] at h1
    rw [← h1, vecToFin256_fin256ToVec]
  simp only [f2Deriv, tr0DerivBool, boolToZ2_xor, det3_rk3_tr0_eq_tr0Bool, hadd, fin256Xor]

/-- Four linear involution generators of `Aut(det3_rk3_tr0)` (order 336). -/
def tr0GenFun (g : Fin 4) (x : Vec 8) : Vec 8 :=
  match g.val with
  | 0 => ![x 4, x 3, x 5, x 1, x 0, x 2, x 7, x 6]
  | 1 => ![x 0, x 2, x 1, x 6, x 0 + x 4, x 7, x 3, x 5]
  | 2 => ![x 0 + x 3, x 0 + x 1 + x 3 + x 4, x 2 + x 5, x 3, x 3 + x 4, x 5, x 6, x 6 + x 7]
  | _ => ![x 0, x 3, x 6, x 1, x 4, x 7, x 2, x 5]

def tr0GenLin (g : Fin 4) : Vec 8 →ₗ[ZMod 2] Vec 8 where
  toFun := tr0GenFun g
  map_add' x y := by
    fin_cases g <;> (ext i; fin_cases i <;> simp [tr0GenFun] <;> ring)
  map_smul' r x := by
    fin_cases g <;> (ext i; fin_cases i <;> simp [tr0GenFun] <;> ring)

lemma tr0GenLin_invol (g : Fin 4) (x : Vec 8) : tr0GenLin g (tr0GenLin g x) = x := by
  fin_cases g
  · ext i; fin_cases i <;> simp [tr0GenLin, tr0GenFun]
  · ext i; fin_cases i <;> simp [tr0GenLin, tr0GenFun]
    rw [← add_assoc, zmod2_add_self, zero_add]
  · ext i; fin_cases i <;> simp [tr0GenLin, tr0GenFun]
    · rw [add_assoc, zmod2_add_self, add_zero]
    · have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc x 0 + x 3 + (x 0 + x 1 + x 3 + x 4) + x 3 + (x 3 + x 4)
          = x 1 + 2 * (x 0 + 2 * x 3 + x 4) := by ring
        _ = x 1 := by rw [h2, zero_mul, add_zero]
    · rw [add_assoc, zmod2_add_self, add_zero]
    · rw [← add_assoc, zmod2_add_self, zero_add]
    · rw [← add_assoc, zmod2_add_self, zero_add]
  · ext i; fin_cases i <;> simp [tr0GenLin, tr0GenFun]

def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 256 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
   (if b6 then 64 else 0) + (if b7 then 128 else 0), by
     cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
     cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide⟩

lemma fin256ToVec_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    fin256ToVec (pack8 b0 b1 b2 b3 b4 b5 b6 b7) =
      ![boolToZ2 b0, boolToZ2 b1, boolToZ2 b2, boolToZ2 b3,
        boolToZ2 b4, boolToZ2 b5, boolToZ2 b6, boolToZ2 b7] := by
  have hdec : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8),
      bit8 (pack8 b0 b1 b2 b3 b4 b5 b6 b7).val i.val = ![b0, b1, b2, b3, b4, b5, b6, b7] i := by
    decide
  ext i; simp only [fin256ToVec, hdec]
  fin_cases i <;> rfl

def tr0GenFin (g : Fin 4) (m : Fin 256) : Fin 256 :=
  let b0 := bit8 m.val 0; let b1 := bit8 m.val 1; let b2 := bit8 m.val 2; let b3 := bit8 m.val 3
  let b4 := bit8 m.val 4; let b5 := bit8 m.val 5; let b6 := bit8 m.val 6; let b7 := bit8 m.val 7
  match g.val with
  | 0 => pack8 b4 b3 b5 b1 b0 b2 b7 b6
  | 1 => pack8 b0 b2 b1 b6 (xor b0 b4) b7 b3 b5
  | 2 => pack8 (xor b0 b3) (xor (xor (xor b0 b1) b3) b4) (xor b2 b5) b3 (xor b3 b4) b5 b6 (xor b6 b7)
  | _ => pack8 b0 b3 b6 b1 b4 b7 b2 b5

lemma tr0GenLin_fin256ToVec (g : Fin 4) (m : Fin 256) :
    tr0GenLin g (fin256ToVec m) = fin256ToVec (tr0GenFin g m) := by
  fin_cases g <;>
    (simp only [tr0GenLin, LinearMap.coe_mk, AddHom.coe_mk, tr0GenFun, tr0GenFin,
      fin256ToVec_pack8, boolToZ2_xor]
     ext i; fin_cases i <;> simp [fin256ToVec])

lemma tr0GenLin_preserves (g : Fin 4) (x : Vec 8) :
    det3_rk3_tr0 (tr0GenLin g x) = det3_rk3_tr0 x := by
  have hdec : ∀ (g : Fin 4), ∀ m : Fin 256, tr0Bool (tr0GenFin g m).val = tr0Bool m.val :=
    fun g => forall_fin256_of_16x16 _ (by revert g; decide)
  rw [← fin256ToVec_vecToFin256 x, tr0GenLin_fin256ToVec, det3_rk3_tr0_eq_tr0Bool,
    det3_rk3_tr0_eq_tr0Bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hdec g]

def tr0ApplyWordFin (w : List (Fin 4)) (m : Fin 256) : Fin 256 :=
  w.foldl (fun acc g => tr0GenFin g acc) m

def tr0ApplyWordLin (w : List (Fin 4)) : Vec 8 →ₗ[ZMod 2] Vec 8 :=
  w.foldl (fun acc g => (tr0GenLin g).comp acc) LinearMap.id

lemma tr0ApplyWordLin_nil : tr0ApplyWordLin [] = LinearMap.id := rfl

lemma tr0ApplyWordLin_append (w₁ w₂ : List (Fin 4)) (x : Vec 8) :
    tr0ApplyWordLin (w₁ ++ w₂) x = tr0ApplyWordLin w₂ (tr0ApplyWordLin w₁ x) := by
  have haux : ∀ (w : List (Fin 4)) (A : Vec 8 →ₗ[ZMod 2] Vec 8) (y : Vec 8),
      (w.foldl (fun acc g => (tr0GenLin g).comp acc) A) y = tr0ApplyWordLin w (A y) := by
    intro w; induction w with
    | nil => intro A y; rfl
    | cons g rest ih =>
      intro A y
      simp only [tr0ApplyWordLin, List.foldl_cons]
      rw [ih ((tr0GenLin g).comp A) y, ih ((tr0GenLin g).comp LinearMap.id) (A y)]
      rfl
  simp only [tr0ApplyWordLin, List.foldl_append]
  exact haux w₂ (w₁.foldl (fun acc g => (tr0GenLin g).comp acc) LinearMap.id) x

lemma tr0ApplyWordLin_cons (g : Fin 4) (w : List (Fin 4)) (x : Vec 8) :
    tr0ApplyWordLin (g :: w) x = tr0ApplyWordLin w (tr0GenLin g x) := by
  simpa [tr0ApplyWordLin] using tr0ApplyWordLin_append [g] w x

lemma tr0ApplyWordLin_preserves (w : List (Fin 4)) (x : Vec 8) :
    det3_rk3_tr0 (tr0ApplyWordLin w x) = det3_rk3_tr0 x := by
  induction w generalizing x with
  | nil => rfl
  | cons g rest ih => rw [tr0ApplyWordLin_cons, ih, tr0GenLin_preserves]

lemma tr0ApplyWordLin_inv (w : List (Fin 4)) (x : Vec 8) :
    tr0ApplyWordLin w.reverse (tr0ApplyWordLin w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g rest ih =>
    rw [List.reverse_cons, tr0ApplyWordLin_cons, tr0ApplyWordLin_append, ih]
    exact tr0GenLin_invol g x

lemma tr0ApplyWordLin_fin256ToVec (w : List (Fin 4)) (m : Fin 256) :
    tr0ApplyWordLin w (fin256ToVec m) = fin256ToVec (tr0ApplyWordFin w m) := by
  induction w generalizing m with
  | nil => rfl
  | cons g rest ih =>
    rw [tr0ApplyWordLin_cons, tr0GenLin_fin256ToVec, ih]
    rfl

def tr0NormWord (m : Fin 256) : List (Fin 4) :=
  match m.val with
  | 0 => [] | 1 => [] | 2 => [] | 3 => [2]
  | 4 => [1] | 5 => [] | 6 => [0, 1, 2, 1, 0] | 7 => [2]
  | 8 => [0] | 9 => [3, 2] | 10 => [2, 0, 1] | 11 => []
  | 12 => [] | 13 => [0, 2, 1, 2, 1, 0] | 14 => [0, 2, 1, 2, 3] | 15 => [2, 0, 1, 2, 1]
  | 16 => [0] | 17 => [1] | 18 => [2, 0] | 19 => [1]
  | 20 => [1, 2, 0] | 21 => [1, 2] | 22 => [2, 1, 2, 0] | 23 => [1, 2]
  | 24 => [0, 2] | 25 => [0, 1] | 26 => [0] | 27 => [2, 0]
  | 28 => [1, 2, 1, 0, 2] | 29 => [3, 2, 1, 0, 2, 0] | 30 => [0, 1, 2, 1] | 31 => [2]
  | 32 => [0, 1] | 33 => [0, 1, 2, 0] | 34 => [0] | 35 => [2, 0, 1, 2, 1, 0]
  | 36 => [2, 0, 1] | 37 => [0, 1, 2, 1, 0] | 38 => [2, 0] | 39 => [2, 0, 1, 2, 0]
  | 40 => [1, 2, 1, 0] | 41 => [0, 2, 1, 2, 0] | 42 => [2, 1, 2, 3] | 43 => [1, 2, 1]
  | 44 => [0, 2, 0] | 45 => [0, 2, 0] | 46 => [2, 0, 1, 2] | 47 => [0, 1, 2, 1, 0]
  | 48 => [0] | 49 => [0, 1, 2] | 50 => [2, 1, 2, 1, 0] | 51 => [2, 0, 1, 2, 3]
  | 52 => [1, 2, 1, 0] | 53 => [2, 0, 1, 2] | 54 => [2, 0] | 55 => [0, 1, 2, 3]
  | 56 => [0, 2] | 57 => [0, 1, 2] | 58 => [2, 0, 1, 2, 1, 0] | 59 => [0, 2]
  | 60 => [1, 2, 1, 0, 2] | 61 => [1, 2, 3] | 62 => [1, 2, 1, 0] | 63 => [2, 1, 2, 1, 0]
  | 64 => [1, 0] | 65 => [3] | 66 => [1] | 67 => [2, 0, 1, 0, 2]
  | 68 => [1, 2, 0, 1] | 69 => [1, 2, 0] | 70 => [2, 1, 2, 0, 1, 2] | 71 => [1, 2]
  | 72 => [0, 1, 2, 0, 1] | 73 => [3, 2] | 74 => [2, 0, 1, 0, 2, 0] | 75 => [2, 3, 1, 2, 1, 0]
  | 76 => [1, 2, 0, 1, 0, 2, 0] | 77 => [3, 1, 2] | 78 => [0, 1, 2, 0, 1, 0] | 79 => []
  | 80 => [1, 0, 2] | 81 => [3, 1, 2] | 82 => [2, 1, 0, 2] | 83 => [2, 1, 0, 2, 0]
  | 84 => [1, 0] | 85 => [1] | 86 => [0, 1, 0, 2, 1] | 87 => [1, 2, 0, 1, 2, 1]
  | 88 => [3, 2, 1, 2, 0] | 89 => [3, 1, 2] | 90 => [3, 0, 1, 2, 1] | 91 => [3, 2]
  | 92 => [0, 1, 2, 0, 1] | 93 => [0, 2, 1, 2, 0, 1, 0] | 94 => [2, 0, 1, 2, 0, 1, 2, 0] | 95 => [1]
  | 96 => [0, 1, 0] | 97 => [0, 2, 1, 2, 0] | 98 => [2, 1, 0, 2, 1, 0, 2, 1, 0] | 99 => [2, 0, 1, 0]
  | 100 => [3, 2, 1, 2, 0, 1] | 101 => [1, 2, 3, 0] | 102 => [3, 2, 1] | 103 => [0, 2, 1, 0, 2, 1]
  | 104 => [0, 1, 2, 0] | 105 => [0, 1, 2, 0] | 106 => [1, 2, 1] | 107 => [0, 1, 2, 0, 1, 0, 2]
  | 108 => [1, 2, 3, 1, 2] | 109 => [3, 2, 1, 2, 0] | 110 => [2, 1, 0, 2, 1, 0] | 111 => [2, 1, 2, 0, 1, 2, 0]
  | 112 => [3, 2, 1, 2, 0] | 113 => [1, 0, 2, 1, 0, 2] | 114 => [2, 1, 0] | 115 => [2, 1, 2, 0]
  | 116 => [0, 2, 1, 2, 0, 1] | 117 => [3, 2, 1] | 118 => [2, 0, 1, 0, 2] | 119 => [2, 1, 2, 0, 1, 2]
  | 120 => [3, 1, 2, 0] | 121 => [1, 0, 2, 1, 0, 2] | 122 => [1, 2, 3, 1, 2] | 123 => [1, 2, 0, 1, 2, 0, 1]
  | 124 => [3, 2, 1, 0] | 125 => [0, 1, 2, 0, 1, 0] | 126 => [1, 2] | 127 => [2, 0, 1, 2, 0, 1, 2]
  | 128 => [0, 1, 0] | 129 => [0, 1, 0, 2] | 130 => [1, 2, 0, 1] | 131 => [2, 0, 1, 0, 2]
  | 132 => [1, 0] | 133 => [2, 3, 0, 1, 2, 0] | 134 => [1, 2, 0] | 135 => [3, 0, 1, 2, 0]
  | 136 => [3, 0] | 137 => [0, 2, 1, 0, 2] | 138 => [3, 2, 1, 2, 3] | 139 => [3, 1, 2, 1]
  | 140 => [2, 1, 0, 2, 1, 0, 2, 1] | 141 => [0, 2, 1, 0] | 142 => [0, 1, 2, 1] | 143 => [0, 1, 2, 3, 1, 2]
  | 144 => [1, 0] | 145 => [3, 0, 1, 2] | 146 => [2, 1, 0] | 147 => [3, 0, 1, 2]
  | 148 => [2, 1, 2, 0] | 149 => [1, 2, 0, 1, 2, 1, 0] | 150 => [1, 2, 0] | 151 => [1, 2, 0, 1, 2, 0]
  | 152 => [3, 2, 1, 2, 1, 0] | 153 => [0, 2, 1, 0, 2, 0] | 154 => [2, 3, 1, 2, 1] | 155 => [2, 3, 0]
  | 156 => [1, 2, 1, 0] | 157 => [1, 2, 0, 1, 0] | 158 => [1, 2, 0, 1, 0, 2] | 159 => [1, 0, 2, 1, 0, 2, 1]
  | 160 => [0, 1, 2, 0, 1] | 161 => [0, 1, 0] | 162 => [1, 2, 0, 1, 2, 0, 1] | 163 => [1, 2, 0, 1]
  | 164 => [2, 0, 1, 2, 0, 1] | 165 => [2, 1, 2, 0, 1] | 166 => [0, 1, 2, 3, 1, 2] | 167 => [2, 0, 1, 0]
  | 168 => [1, 0, 2, 1, 2, 0, 1] | 169 => [1, 0, 2, 1] | 170 => [1, 2, 0, 1, 0] | 171 => [2, 3, 1, 2, 0, 1, 2, 0]
  | 172 => [2, 0, 1] | 173 => [2, 0, 1, 2] | 174 => [0, 2, 1, 0, 2, 1, 0] | 175 => [2, 0]
  | 176 => [0, 1, 2, 0] | 177 => [0, 1] | 178 => [3, 0, 1, 2] | 179 => [2, 1, 2, 0, 1, 0]
  | 180 => [0, 1, 2, 3, 0] | 181 => [2, 0, 1] | 182 => [2, 0, 1, 2, 0] | 183 => [1, 2, 0, 1, 0]
  | 184 => [0, 1, 2] | 185 => [3, 2, 1, 2, 0, 1, 0] | 186 => [0] | 187 => [0, 1]
  | 188 => [2, 1, 0, 2, 1] | 189 => [2, 1, 2, 0, 1, 0] | 190 => [3, 1, 2, 0, 1, 2, 0] | 191 => [1, 0, 2, 0, 1, 2, 0]
  | 192 => [2, 1, 0] | 193 => [0, 1, 0, 2] | 194 => [2, 1] | 195 => [2, 3]
  | 196 => [2, 1, 2, 0, 1] | 197 => [1, 0, 2] | 198 => [1, 2, 0, 1, 2] | 199 => [2, 1, 2, 0]
  | 200 => [3, 2, 0] | 201 => [0, 2, 1, 0, 2] | 202 => [2, 3, 1, 2] | 203 => [3, 0, 1, 2, 1, 0]
  | 204 => [2, 1] | 205 => [2, 0, 1, 2, 0, 1] | 206 => [1, 2, 1, 0, 2, 1, 0] | 207 => [0, 1, 2, 0, 1, 2, 0]
  | 208 => [1, 0, 2] | 209 => [2, 3, 1, 2] | 210 => [2, 1, 0, 2] | 211 => [1, 0, 2, 0]
  | 212 => [2, 0, 1, 0, 2, 1] | 213 => [2, 1] | 214 => [2, 1, 0] | 215 => [0, 1, 0, 2, 1, 0]
  | 216 => [3, 2, 0] | 217 => [0, 1, 0, 2, 0] | 218 => [3, 1, 2, 1, 0] | 219 => [3, 2, 1, 2, 1, 0]
  | 220 => [2, 3, 1, 2] | 221 => [0, 1, 2, 0, 1, 2] | 222 => [2] | 223 => [0, 1, 2, 3, 1, 2, 0]
  | 224 => [0, 2, 1, 2, 0, 1] | 225 => [3, 2, 1, 2, 0, 1] | 226 => [0, 2, 1] | 227 => [2, 1, 2, 3, 0]
  | 228 => [2, 0, 1, 0] | 229 => [0, 1, 0] | 230 => [1, 0, 2, 1, 0, 2, 1, 0] | 231 => [0, 2, 0, 1, 2, 0]
  | 232 => [0, 1, 2, 0, 1, 2] | 233 => [0, 2, 1, 0] | 234 => [2, 0, 1, 2, 0, 1, 0] | 235 => [0, 2]
  | 236 => [1, 2, 0, 1, 2, 0, 1, 0] | 237 => [2, 3, 1, 2, 0] | 238 => [2, 1, 0, 2, 1, 0, 2] | 239 => [1, 2, 0, 1, 2, 0]
  | 240 => [0, 1, 0, 2] | 241 => [0, 2, 1] | 242 => [1, 2, 1, 0, 2, 1] | 243 => [1, 2, 0, 1, 2]
  | 244 => [1, 0] | 245 => [2, 1, 0, 2, 1, 0, 2] | 246 => [3, 2, 0, 1, 2, 0] | 247 => [1, 2, 0]
  | 248 => [0, 2, 1, 2, 0] | 249 => [1, 0, 2, 1, 0] | 250 => [1, 2, 0, 1, 2, 0] | 251 => [1, 2, 3, 1, 2, 0]
  | 252 => [2, 0, 1, 2, 0] | 253 => [1, 0, 2] | 254 => [0, 1, 2, 0, 1, 2, 0] | _ => [2, 0, 1, 2, 0]

lemma tr0NormWord_spec : ∀ m : Fin 256, m ≠ 0 →
    let r := tr0ApplyWordFin (tr0NormWord m) m
    r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 11 ∨ r = 12 ∨ r = 79 :=
  forall_fin256_of_16x16 _ (by decide)

/-- Every cubic monomial `x_i * x_j * x_k` is `IsCubic` (helper for all orbits!). -/
lemma isCubic_coord_mul3 {n : ℕ} (i j k : Fin n) :
    IsCubic (fun x : Vec n => x i * x j * x k) := by
  intro h a b c; ext x
  have hlin : ∀ (u v : Vec n) (t : Fin n), (u + v) t = u t + v t := fun _ _ _ => rfl
  simp only [f2Deriv, Pi.zero_apply, hlin]
  have hpoly : ∀ (xi ai bi ci hi xj aj bj cj hj xk ak bk ck hk : ZMod 2),
      (((xi + ai + bi + ci + hi) * (xj + aj + bj + cj + hj) * (xk + ak + bk + ck + hk) +
        (xi + ai + bi + ci) * (xj + aj + bj + cj) * (xk + ak + bk + ck)) +
       ((xi + ai + bi + hi) * (xj + aj + bj + hj) * (xk + ak + bk + hk) +
        (xi + ai + bi) * (xj + aj + bj) * (xk + ak + bk))) +
      (((xi + ai + ci + hi) * (xj + aj + cj + hj) * (xk + ak + ck + hk) +
        (xi + ai + ci) * (xj + aj + cj) * (xk + ak + ck)) +
       ((xi + ai + hi) * (xj + aj + hj) * (xk + ak + hk) +
        (xi + ai) * (xj + aj) * (xk + ak))) +
      ((((xi + bi + ci + hi) * (xj + bj + cj + hj) * (xk + bk + ck + hk) +
         (xi + bi + ci) * (xj + bj + cj) * (xk + bk + ck)) +
        ((xi + bi + hi) * (xj + bj + hj) * (xk + bk + hk) +
         (xi + bi) * (xj + bj) * (xk + bk))) +
       (((xi + ci + hi) * (xj + cj + hj) * (xk + ck + hk) +
         (xi + ci) * (xj + cj) * (xk + ck)) +
        ((xi + hi) * (xj + hj) * (xk + hk) + xi * xj * xk))) = 0 := by
    intro xi ai bi ci hi xj aj bj cj hj xk ak bk ck hk
    have hneg : ∀ z : ZMod 2, -z = z := by decide
    have halt :
        (((xi + ai + bi + ci + hi) * (xj + aj + bj + cj + hj) * (xk + ak + bk + ck + hk) -
          (xi + ai + bi + ci) * (xj + aj + bj + cj) * (xk + ak + bk + ck)) -
         ((xi + ai + bi + hi) * (xj + aj + bj + hj) * (xk + ak + bk + hk) -
          (xi + ai + bi) * (xj + aj + bj) * (xk + ak + bk))) -
        (((xi + ai + ci + hi) * (xj + aj + cj + hj) * (xk + ak + ck + hk) -
          (xi + ai + ci) * (xj + aj + cj) * (xk + ak + ck)) -
         ((xi + ai + hi) * (xj + aj + hj) * (xk + ak + hk) -
          (xi + ai) * (xj + aj) * (xk + ak))) -
        ((((xi + bi + ci + hi) * (xj + bj + cj + hj) * (xk + bk + ck + hk) -
           (xi + bi + ci) * (xj + bj + cj) * (xk + bk + ck)) -
          ((xi + bi + hi) * (xj + bj + hj) * (xk + bk + hk) -
           (xi + bi) * (xj + bj) * (xk + bk))) -
         (((xi + ci + hi) * (xj + cj + hj) * (xk + ck + hk) -
           (xi + ci) * (xj + cj) * (xk + ck)) -
          ((xi + hi) * (xj + hj) * (xk + hk) - xi * xj * xk))) = 0 := by ring
    simpa [sub_eq_add_neg, hneg] using halt
  exact hpoly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

lemma isCubic_det3_rk3_tr0 : IsCubic det3_rk3_tr0 := by
  have heq : det3_rk3_tr0 =
      (fun x : Vec 8 => x 0 * x 5 * x 7) + (fun x => x 1 * x 3 * x 0) +
      (fun x => x 1 * x 3 * x 4) + (fun x => x 1 * x 5 * x 6) +
      (fun x => x 2 * x 3 * x 7) + (fun x => x 2 * x 4 * x 6) := by
    ext x; simp only [det3_rk3_tr0, Pi.add_apply]
    have h04 : x 0 * (x 4 * (x 0 + x 4)) = 0 := by
      calc x 0 * (x 4 * (x 0 + x 4)) = (x 0 * x 0) * x 4 + x 0 * (x 4 * x 4) := by ring
        _ = x 0 * x 4 + x 0 * x 4 := by rw [zmod2_mul_self, zmod2_mul_self]
        _ = 0 := zmod2_add_self _
    calc x 0 * (x 4 * (x 0 + x 4) + x 5 * x 7) + x 1 * (x 3 * (x 0 + x 4) + x 5 * x 6) +
          x 2 * (x 3 * x 7 + x 4 * x 6)
        = x 0 * (x 4 * (x 0 + x 4)) + (x 0 * x 5 * x 7 + x 1 * x 3 * x 0 + x 1 * x 3 * x 4 +
          x 1 * x 5 * x 6 + x 2 * x 3 * x 7 + x 2 * x 4 * x 6) := by ring
      _ = _ := by rw [h04, zero_add]
  rw [heq]
  exact isCubic_add (isCubic_add (isCubic_add (isCubic_add (isCubic_add
    (isCubic_coord_mul3 0 5 7) (isCubic_coord_mul3 1 3 0))
    (isCubic_coord_mul3 1 3 4)) (isCubic_coord_mul3 1 5 6))
    (isCubic_coord_mul3 2 3 7)) (isCubic_coord_mul3 2 4 6)

/-- Polar matrix entry of `f2Deriv (fin256ToVec h) det3_rk3_tr0` computed in `Bool`! -/
def tr0DerivPolarBool (h : Fin 256) (i j : Fin 8) : Bool :=
  xor (xor (tr0DerivBool h.val ((1 <<< i.val) ^^^ (1 <<< j.val))) (tr0DerivBool h.val (1 <<< i.val)))
      (xor (tr0DerivBool h.val (1 <<< j.val)) (tr0DerivBool h.val 0))

lemma tr0_polarMat_eq_bool (h : Fin 256) (i j : Fin 8) :
    polarMat (f2Deriv (fin256ToVec h) det3_rk3_tr0) i j = boolToZ2 (tr0DerivPolarBool h i j) := by
  have hsingle : ∀ k : Fin 8, (vecToFin256 (Pi.single k 1)).val = 1 <<< k.val := fun k => by
    fin_cases k <;> decide
  have hzero : (vecToFin256 0).val = 0 := by decide
  have hadd : (vecToFin256 (Pi.single i 1 + Pi.single j 1)).val = (1 <<< i.val) ^^^ (1 <<< j.val) := by
    have h1 := fin256ToVec_xor (vecToFin256 (Pi.single i 1)) (vecToFin256 (Pi.single j 1))
    rw [fin256ToVec_vecToFin256, fin256ToVec_vecToFin256] at h1
    have h2 : vecToFin256 (Pi.single i 1 + Pi.single j 1) =
        fin256Xor (vecToFin256 (Pi.single i 1)) (vecToFin256 (Pi.single j 1)) := by
      rw [← h1, vecToFin256_fin256ToVec]
    rw [h2]; simp only [fin256Xor, hsingle]
  simp only [polarMat, polarForm, tr0_f2Deriv_eq_bool, vecToFin256_fin256ToVec, hsingle, hzero,
    hadd, tr0DerivPolarBool, boolToZ2_xor]
  ring

/-- `quadRank (f2Deriv r det3_rk3_tr0) ≥ 4` for all 6 orbit reps `{1, 2, 5, 11, 12, 79}`! -/
lemma tr0_rep_rank_ge_4 (r : Fin 256) (hr : r = 1 ∨ r = 2 ∨ r = 5 ∨ r = 11 ∨ r = 12 ∨ r = 79) :
    4 ≤ quadRank (f2Deriv (fin256ToVec r) det3_rk3_tr0) := by
  have hpf : ∀ (r : Fin 256) (i j k l : Fin 8),
      (xor (xor (and (tr0DerivPolarBool r i j) (tr0DerivPolarBool r k l))
                (and (tr0DerivPolarBool r i k) (tr0DerivPolarBool r j l)))
           (and (tr0DerivPolarBool r i l) (tr0DerivPolarBool r j k)) = true) →
      4 ≤ quadRank (f2Deriv (fin256ToVec r) det3_rk3_tr0) := by
    intro r i j k l hdec
    refine pf4_eq_one_imp_rank_ge_4 (polarMat (f2Deriv (fin256ToVec r) det3_rk3_tr0))
      (fun a => polarForm_self _ _) (fun a b => polarForm_symm _ _ _) i j k l ?_
    simp only [pf4, tr0_polarMat_eq_bool, ← boolToZ2_and, ← boolToZ2_xor, hdec]; rfl
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpf 1 1 3 5 7 (by decide)
  · exact hpf 2 0 3 5 6 (by decide)
  · exact hpf 5 1 3 4 6 (by decide)
  · exact hpf 11 0 1 2 7 (by decide)
  · exact hpf 12 0 1 2 7 (by decide)
  · exact hpf 79 0 1 2 4 (by decide)

/-- `quadRank (f2Deriv h det3_rk3_tr0) ≥ 4` for EVERY nonzero `h : Vec 8`! -/
lemma tr0_all_deriv_rank_ge_4 (h : Vec 8) (hh : h ≠ 0) :
    4 ≤ quadRank (f2Deriv h det3_rk3_tr0) := by
  let m := vecToFin256 h
  have hm : m ≠ 0 := fun h0 => hh ((vecToFin256_eq_zero_iff h).mp h0)
  let w := tr0NormWord m
  let r := tr0ApplyWordFin w m
  have hr := tr0NormWord_spec m hm
  have h4 := tr0_rep_rank_ge_4 r hr
  have heq : f2Deriv (fin256ToVec r) det3_rk3_tr0 =
      fun y => f2Deriv h det3_rk3_tr0 (tr0ApplyWordLin w.reverse y) := by
    ext y
    have hr_vec : fin256ToVec r = tr0ApplyWordLin w h := by
      simp only [r, ← tr0ApplyWordLin_fin256ToVec, m, fin256ToVec_vecToFin256]
    simp only [f2Deriv, hr_vec]
    have h1 : det3_rk3_tr0 (y + tr0ApplyWordLin w h) =
        det3_rk3_tr0 (tr0ApplyWordLin w.reverse y + h) := by
      rw [← tr0ApplyWordLin_preserves w.reverse (y + tr0ApplyWordLin w h), map_add,
        tr0ApplyWordLin_inv w h]
    have h2 : det3_rk3_tr0 y = det3_rk3_tr0 (tr0ApplyWordLin w.reverse y) :=
      (tr0ApplyWordLin_preserves w.reverse y).symm
    rw [h1, h2]
  have hqr : quadRank (f2Deriv (fin256ToVec r) det3_rk3_tr0) = quadRank (f2Deriv h det3_rk3_tr0) := by
    rw [heq]
    simpa using quadRank_comp_affine_eq (isCubic_det3_rk3_tr0 h) 0
      (tr0ApplyWordLin w.reverse) (tr0ApplyWordLin w)
      (fun x => by simpa [List.reverse_reverse] using tr0ApplyWordLin_inv w.reverse x)
      (tr0ApplyWordLin_inv w)
  omega

lemma hasNoLinStruct_det3_rk3_tr0 : HasNoLinStruct det3_rk3_tr0 := by
  intro h hh haff
  have h4 := tr0_all_deriv_rank_ge_4 h hh
  have h0 : quadRank (f2Deriv h det3_rk3_tr0) = 0 :=
    (quadRank_eq_zero_iff (isCubic_det3_rk3_tr0 h)).mpr haff
  omega

/-- Helper to certify `quadRank (f2Deriv (fin256ToVec r) det3_rk3_tr0) ≥ 6` from a `6×6` Bool inverse. -/
lemma tr0_rep_rank_ge_6_of_inv (r : Fin 256) (idx : Fin 6 → Fin 8)
    (invB : Fin 6 → Fin 6 → Bool)
    (hdec : ∀ a b : Fin 6,
      (List.finRange 6).foldl (fun acc k => xor acc (and (invB a k) (tr0DerivPolarBool r (idx k) (idx b)))) false =
        (a == b)) :
    6 ≤ quadRank (f2Deriv (fin256ToVec r) det3_rk3_tr0) := by
  let Minv : Matrix (Fin 6) (Fin 6) (ZMod 2) := Matrix.of fun i j => boolToZ2 (invB i j)
  refine matrix_rank_ge_of_submatrix_left_inv (polarMat (f2Deriv (fin256ToVec r) det3_rk3_tr0)) idx Minv ?_
  ext a b
  rw [Matrix.mul_apply]
  simp only [Minv, Matrix.of_apply, tr0_polarMat_eq_bool, Matrix.one_apply]
  have hfold : ∀ (l : List (Fin 6)) (f : Fin 6 → Bool) (init : Bool),
      boolToZ2 (l.foldl (fun acc k => xor acc (f k)) init) =
      boolToZ2 init + (l.map (fun k => boolToZ2 (f k))).sum := by
    intro l f; induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor]; ring
  have hsum : ∑ k : Fin 6, boolToZ2 (invB a k) * boolToZ2 (tr0DerivPolarBool r (idx k) (idx b)) =
      boolToZ2 ((List.finRange 6).foldl (fun acc k => xor acc (and (invB a k) (tr0DerivPolarBool r (idx k) (idx b)))) false) := by
    rw [hfold]
    simp only [boolToZ2, Bool.false_eq_true, ↓reduceIte, zero_add]
    have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    rw [hfr, Fin.sum_univ_six]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hand : ∀ u v : Bool, (if (u && v) = true then (1 : ZMod 2) else 0) =
        (if u = true then 1 else 0) * (if v = true then 1 else 0) := fun u v => by cases u <;> cases v <;> decide
    simp only [hand]; ring
  rw [hsum, hdec a b]
  by_cases hab : a = b <;> simp [hab, boolToZ2]

lemma tr0_rep_rank_ge_6 (r : Fin 256) (hr : r = 5 ∨ r = 11 ∨ r = 12 ∨ r = 79) :
    6 ≤ quadRank (f2Deriv (fin256ToVec r) det3_rk3_tr0) := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact tr0_rep_rank_ge_6_of_inv 5
      (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | _ => 7)
      (fun r c => match r.val, c.val with
        | 0, 1 | 0, 3 | 1, 0 | 2, 4 | 3, 0 | 3, 5 | 4, 2 | 5, 3 => true | _, _ => false)
      (by decide)
  · exact tr0_rep_rank_ge_6_of_inv 11
      (fun i => match i.val with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | _ => 7)
      (fun r c => match r.val, c.val with
        | 0, 4 | 0, 5 | 1, 2 | 2, 1 | 3, 4 | 4, 0 | 4, 3 | 5, 0 => true | _, _ => false)
      (by decide)
  · exact tr0_rep_rank_ge_6_of_inv 12
      (fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 6 | _ => 7)
      (fun r c => match r.val, c.val with
        | 0, 1 | 0, 4 | 1, 0 | 2, 5 | 3, 4 | 4, 0 | 4, 3 | 5, 2 => true | _, _ => false)
      (by decide)
  · exact tr0_rep_rank_ge_6_of_inv 79
      (fun i => match i.val with | 0 => 1 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | _ => 7)
      (fun r c => match r.val, c.val with
        | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
        | 1, 0 | 1, 4
        | 2, 0 | 2, 5
        | 3, 0 | 3, 4 | 3, 5
        | 4, 0 | 4, 1 | 4, 3 | 4, 5
        | 5, 0 | 5, 2 | 5, 3 | 5, 4 => true | _, _ => false)
      (by decide)

/-- Fast 2-level Bool witness finder for Case B1 on `tr0` (max recursion depth 16, checks `x < 128`). -/
def tr0B1Step (r b x : Nat) (st : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  let (s00, s01, s10, s11) := st
  if s00 && s01 && s10 && s11 then st
  else
    let d1 := tr0DerivBool r x
    let d2 := tr0DerivBool b x
    (s00 || (!d1 && !d2), s01 || (!d1 && d2), s10 || (d1 && !d2), s11 || (d1 && d2))

def tr0B1PairOk (r b : Nat) : Bool :=
  let st := (List.finRange 8).foldl (fun acc hi =>
    if acc.1 && acc.2.1 && acc.2.2.1 && acc.2.2.2 then acc
    else (List.finRange 16).foldl (fun acc2 lo => tr0B1Step r b (hi.val * 16 + lo.val) acc2) acc)
    (false, false, false, false)
  st.1 && st.2.1 && st.2.2.1 && st.2.2.2

lemma tr0B1PairOk_sound (r b : Nat) (hok : tr0B1PairOk r b = true) (c1 c2 : Bool) :
    ∃ x : Fin 256, tr0DerivBool r x.val = c1 ∧ tr0DerivBool b x.val = c2 := by
  let flag : Bool × Bool × Bool × Bool → Bool := fun st =>
    match c1, c2 with
    | false, false => st.1
    | false, true => st.2.1
    | true, false => st.2.2.1
    | true, true => st.2.2.2
  have hstep : ∀ (x : Nat), x < 256 → ∀ st, flag (tr0B1Step r b x st) = true →
      flag st = true ∨ (tr0DerivBool r x = c1 ∧ tr0DerivBool b x = c2) := by
    intro x _ ⟨s00, s01, s10, s11⟩ h
    unfold tr0B1Step at h
    by_cases hall : (s00 && s01 && s10 && s11) = true
    · left; cases c1 <;> cases c2 <;> simp_all [flag]
    · simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hhit : tr0DerivBool r x = c1 ∧ tr0DerivBool b x = c2
      · exact Or.inr hhit
      · left
        cases c1 <;> cases c2 <;> cases hd1 : tr0DerivBool r x <;> cases hd2 : tr0DerivBool b x <;>
          simp_all [flag]
  have hlo : ∀ (l : List (Fin 16)) (hi : Fin 8) (st : Bool × Bool × Bool × Bool),
      flag (l.foldl (fun acc2 lo => tr0B1Step r b (hi.val * 16 + lo.val) acc2) st) = true →
      flag st = true ∨ ∃ x : Fin 256, tr0DerivBool r x.val = c1 ∧ tr0DerivBool b x.val = c2 := by
    intro l hi; induction l with
    | nil => intro st h; exact Or.inl h
    | cons lo rest ih =>
      intro st h; simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | hex
      · rcases hstep (hi.val * 16 + lo.val) (by omega) st h1 with hst | hhit
        · exact Or.inl hst
        · exact Or.inr ⟨⟨hi.val * 16 + lo.val, by omega⟩, hhit⟩
      · exact Or.inr hex
  have h4 : ∀ st : Bool × Bool × Bool × Bool, (st.1 && st.2.1 && st.2.2.1 && st.2.2.2) = true → flag st = true := by
    rintro ⟨a, b, c, d⟩ h; cases c1 <;> cases c2 <;> simp_all [flag]
  have hhi : ∀ (l : List (Fin 8)) (st : Bool × Bool × Bool × Bool),
      flag (l.foldl (fun acc hi =>
        if acc.1 && acc.2.1 && acc.2.2.1 && acc.2.2.2 then acc
        else (List.finRange 16).foldl (fun acc2 lo => tr0B1Step r b (hi.val * 16 + lo.val) acc2) acc) st) = true →
      flag st = true ∨ ∃ x : Fin 256, tr0DerivBool r x.val = c1 ∧ tr0DerivBool b x.val = c2 := by
    intro l; induction l with
    | nil => intro st h; exact Or.inl h
    | cons hi rest ih =>
      intro st h; simp only [List.foldl_cons] at h
      rcases ih _ h with h1 | hex
      · by_cases hall : (st.1 && st.2.1 && st.2.2.1 && st.2.2.2) = true
        · exact Or.inl (h4 st hall)
        · simp only [hall, Bool.false_eq_true, ↓reduceIte] at h1
          exact hlo (List.finRange 16) hi st h1
      · exact Or.inr hex
  unfold tr0B1PairOk at hok
  have hflag : flag ((List.finRange 8).foldl (fun acc hi =>
      if acc.1 && acc.2.1 && acc.2.2.1 && acc.2.2.2 then acc
      else (List.finRange 16).foldl (fun acc2 lo => tr0B1Step r b (hi.val * 16 + lo.val) acc2) acc)
      (false, false, false, false)) = true := h4 _ hok
  rcases hhi (List.finRange 8) (false, false, false, false) hflag with hfalse | hex
  · cases c1 <;> cases c2 <;> simp [flag] at hfalse
  · exact hex

lemma tr0_B1_all_ok :
    ∀ r ∈ ([1, 2, 5, 11, 12, 79] : List (Fin 256)),
    ∀ b : Fin 256, b ≠ 0 → b ≠ r → tr0B1PairOk r.val b.val = true := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact forall_fin256_of_16x16 _ (by decide)
  · exact forall_fin256_of_16x16 _ (by decide)
  · exact forall_fin256_of_16x16 _ (by decide)
  · exact forall_fin256_of_16x16 _ (by decide)
  · exact forall_fin256_of_16x16 _ (by decide)
  · exact forall_fin256_of_16x16 _ (by decide)

/-- Fast 9-point check whether affine `D_{h₁} D_{h₂} det3_rk3_tr0` equals `c` on `{0, e₀..e₇}`! -/
def tr0SecondDerivConst (h1 h2 : Nat) (c : Bool) : Bool :=
  ([0, 1, 2, 4, 8, 16, 32, 64, 128] : List (Fin 256)).all fun x =>
    xor (tr0DerivBool h1 (x.val ^^^ h2)) (tr0DerivBool h1 x.val) == c

lemma tr0_c1_only_79 :
    ∀ r ∈ ([1, 2, 5, 11, 12] : List (Fin 256)),
    ∀ h2 : Fin 256, tr0SecondDerivConst r.val h2.val true = false := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact forall_fin256_of_16x16 _ (by decide)
  · exact forall_fin256_of_16x16 _ (by decide)
  · exact forall_fin256_of_16x16 _ (by decide)
  · exact forall_fin256_of_16x16 _ (by decide)
  · exact forall_fin256_of_16x16 _ (by decide)

lemma tr0_rk4_planes_h1_1 :
    ∀ h2 : Fin 256, h2 ≠ 0 → h2 ≠ 1 →
      tr0SecondDerivConst 1 h2.val false = true →
      (tr0ApplyWordFin (tr0NormWord h2) h2 = 1 ∨ tr0ApplyWordFin (tr0NormWord h2) h2 = 2) →
      (tr0ApplyWordFin (tr0NormWord (fin256Xor 1 h2)) (fin256Xor 1 h2) = 1 ∨
       tr0ApplyWordFin (tr0NormWord (fin256Xor 1 h2)) (fin256Xor 1 h2) = 2) →
      h2 = 16 ∨ h2 = 17 ∨ h2 = 20 ∨ h2 = 21 ∨ h2 = 80 ∨ h2 = 81 :=
  forall_fin256_of_16x16 _ (by decide)

lemma tr0_rk4_planes_h1_2 :
    ∀ h2 : Fin 256, h2 ≠ 0 → h2 ≠ 2 →
      tr0SecondDerivConst 2 h2.val false = true →
      (tr0ApplyWordFin (tr0NormWord h2) h2 = 1 ∨ tr0ApplyWordFin (tr0NormWord h2) h2 = 2) →
      (tr0ApplyWordFin (tr0NormWord (fin256Xor 2 h2)) (fin256Xor 2 h2) = 1 ∨
       tr0ApplyWordFin (tr0NormWord (fin256Xor 2 h2)) (fin256Xor 2 h2) = 2) →
      h2 = 4 ∨ h2 = 6 ∨ h2 = 128 ∨ h2 = 130 :=
  forall_fin256_of_16x16 _ (by decide)

/-- Helper: verify a `List (Fin 256)` dual witness refutes quadratic agreement of `det3_rk3_tr0`
on `{x | f2Deriv (fin256ToVec r) det3_rk3_tr0 x = boolToZ2 c}`! -/
lemma tr0_dual_witness_refutes (r : Fin 256) (c : Bool) (L : List (Fin 256))
    (hmem : L.all (fun x => tr0DerivBool r.val x.val == c) = true)
    (h0 : L.length % 2 = 0)
    (h1 : (List.finRange 8).all (fun i => (L.filter (fun x => bit8 x.val i.val)).length % 2 == 0) = true)
    (h2 : (List.finRange 8).all (fun i => (List.finRange 8).all (fun j =>
      (L.filter (fun x => bit8 x.val i.val && bit8 x.val j.val)).length % 2 == 0)) = true)
    (hf : (L.filter (fun x => tr0Bool x.val)).length % 2 = 1) :
    ¬ ∃ Q : BFun 8, IsQuad Q ∧ ∀ x, f2Deriv (fin256ToVec r) det3_rk3_tr0 x = boolToZ2 c →
        det3_rk3_tr0 x = Q x := by
  have hsum_bool : ∀ (p : Fin 256 → Bool) (S : List (Fin 256)),
      (S.map (fun x => boolToZ2 (p x))).sum = if (S.filter p).length % 2 = 1 then 1 else 0 := by
    intro p S; induction S with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases hp : p a
      · simp [boolToZ2]
      · simp only [boolToZ2, ↓reduceIte, List.length_cons]
        have hmod := Nat.mod_two_eq_zero_or_one (t.filter p).length
        rcases hmod with h | h <;> simp [Nat.add_mod, h, zmod2_add_self]
  refine dual_witness_refutes_quad_on (fun x => f2Deriv (fin256ToVec r) det3_rk3_tr0 x = boolToZ2 c)
    det3_rk3_tr0 (L.map fin256ToVec) ?_ ?_ ?_ ?_ ?_
  · intro x hx; rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
    rw [tr0_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec]
    have hmc := List.all_eq_true.mp hmem m hm
    simp only [beq_iff_eq] at hmc; rw [hmc]
  · rw [List.map_map]
    have hsum := hsum_bool (fun _ => true) L
    have hf1 : L.filter (fun _ => true) = L := List.filter_eq_self.mpr fun _ _ => rfl
    simp only [hf1, h0, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hsum
    rw [← hsum]; congr 1
  · intro i; rw [List.map_map]
    have hi := List.all_eq_true.mp h1 i (List.mem_finRange i)
    simp only [beq_iff_eq] at hi
    have hsum := hsum_bool (fun x => bit8 x.val i.val) L
    simp only [hi, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hsum
    rw [← hsum]; congr 1
  · intro i j; rw [List.map_map]
    have hij := List.all_eq_true.mp (List.all_eq_true.mp h2 i (List.mem_finRange i)) j (List.mem_finRange j)
    simp only [beq_iff_eq] at hij
    have hsum := hsum_bool (fun x => bit8 x.val i.val && bit8 x.val j.val) L
    simp only [hij, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hsum
    rw [← hsum]; congr 1
    exact List.map_congr_left fun x _ => by simp [Function.comp, fin256ToVec, boolToZ2_and]
  · rw [List.map_map]
    have := hsum_bool (fun x => tr0Bool x.val) L
    rw [hf] at this
    have hmap : L.map (det3_rk3_tr0 ∘ fin256ToVec) = L.map (fun x => boolToZ2 (tr0Bool x.val)) :=
      List.map_congr_left fun x _ => by simp [Function.comp, det3_rk3_tr0_eq_tr0Bool, vecToFin256_fin256ToVec]
    rw [hmap]; simpa using this

namespace Internal

/-- **Headline Orbit 3 Lower Bound (`mc_det3_rk3_tr0_ge_6`):**
Every unrestricted Boolean circuit over `𝔽₂` computing `det₃|_{a+e+i=0}` requires at least `6` AND gates! -/
theorem mc_det3_rk3_tr0_ge_6 (C : MCCircuit 8 1)
    (hC : C.computes (fun _ => det3_rk3_tr0)) : 6 ≤ C.mcSize := by
  by_contra hlt
  have hge4 : 4 ≤ C.mcSize := by
    have := mcSize_ge_half_of_noLinStruct hasNoLinStruct_det3_rk3_tr0 C hC; omega
  have h5 : ∃ C5 : MCCircuit 8 1, C5.mcSize = 5 ∧ C5.computes (fun _ => det3_rk3_tr0) := by
    have h45 : C.mcSize = 4 ∨ C.mcSize = 5 := by omega
    rcases h45 with h4 | h5
    · rcases C.padOne with ⟨C', hsz', hcomp'⟩
      exact ⟨C', by omega, hcomp' _ hC⟩
    · exact ⟨C, h5, hC⟩
  rcases h5 with ⟨C5, hsz5, hC5⟩
  rcases penultimate_gate_kernel_dichotomy isCubic_det3_rk3_tr0 hasNoLinStruct_det3_rk3_tr0 C5 hC5 hsz5 with
    ⟨P3, h₁, h₂, hh1ne, hh2ne, hh12ne, hinv, hcases⟩
  -- Helper: transport (P3, h₁, h₂) along any Aut(tr0) word w!
  have htrans : ∀ (w : List (Fin 4)) (g : BFun 8) (h : Vec 8),
      f2Deriv (tr0ApplyWordLin w h) det3_rk3_tr0 =
      fun y => f2Deriv h det3_rk3_tr0 (tr0ApplyWordLin w.reverse y) := fun w _ h => by
    ext y; simp only [f2Deriv]
    rw [← tr0ApplyWordLin_preserves w.reverse (y + tr0ApplyWordLin w h), map_add,
      tr0ApplyWordLin_inv w h, tr0ApplyWordLin_preserves w.reverse y]
  rcases hcases with hA | hB1 | hB2 | hB3 | hBrk2
  · -- CASE A: f2Deriv h₁, f2Deriv h₂ ∈ wireSpan P3 3, and f = Q₀ + L₃ R₃ + L₄ R₄!
    rcases hA with ⟨hD1_mem, hD2_mem, Q₀, L₃, R₃, L₄, R₄, hQ₀, hL₃, hR₃, hL₄, hR₄, hfeq⟩
    have hh12_ne0 : h₁ + h₂ ≠ 0 := by
      intro h; apply hh12ne
      calc h₁ = (h₁ + h₂) + h₂ := by rw [add_assoc, vec_add_self, add_zero]
        _ = h₂ := by rw [h, zero_add]
    -- Since every nonzero derivative has rank ≥ 4, all 3 gates of P3 MUST be quadratic!
    have hD12_const : ∃ c : ZMod 2, f2Deriv h₂ (f2Deriv h₁ det3_rk3_tr0) = fun _ => c :=
      invariant_wireSpan_deriv_const (fun t _ => (hinv t).2) hD1_mem
    rcases hD12_const with ⟨c12, hc12⟩
    have hD12_eq : f2Deriv (h₁ + h₂) det3_rk3_tr0 =
        f2Deriv h₁ det3_rk3_tr0 + f2Deriv h₂ det3_rk3_tr0 + fun _ => c12 := by
      ext x; rw [f2Deriv_add_dir, f2Deriv_comm h₁ h₂, hc12]; rfl
    have h4_sum : 4 ≤ quadRank (f2Deriv h₁ det3_rk3_tr0 + f2Deriv h₂ det3_rk3_tr0) := by
      have h4 := tr0_all_deriv_rank_ge_4 (h₁ + h₂) hh12_ne0
      rwa [hD12_eq, quadRank_add_affine _ _ (isAffine_const c12)] at h4
    have hallq := three_gate_all_quad_of_rk4_pair P3 hD1_mem hD2_mem
      (isCubic_det3_rk3_tr0 h₁) (isCubic_det3_rk3_tr0 h₂)
      (tr0_all_deriv_rank_ge_4 h₁ hh1ne) (tr0_all_deriv_rank_ge_4 h₂ hh2ne) h4_sum
    rcases three_gate_all_quad_span3 P3 hallq.1 hallq.2.1 hallq.2.2 with
      ⟨B₀, B₁, B₂, hB0q, hB1q, hB2q, hr0, hr1, hr2, hspan3, _⟩
    -- By rank4_pair_middle_wedge, h₁, h₂, h₁+h₂ MUST ALL have quadRank ≤ 4!
    rcases hspan3 _ hD1_mem with ⟨a₀, a₁, a₂, hpm1⟩
    rcases hspan3 _ hD2_mem with ⟨b₀, b₁, b₂, hpm2⟩
    rcases rank4_pair_middle_wedge (tr0_all_deriv_rank_ge_4 h₁ hh1ne)
      (tr0_all_deriv_rank_ge_4 h₂ hh2ne) (by simpa [quadRank, polarMat_add] using h4_sum)
      hr0 hr1 hr2 ⟨a₀, a₁, a₂, hpm1⟩ ⟨b₀, b₁, b₂, hpm2⟩ with
      ⟨_, _, hle4_1, hle4_2, hle4_12, _, _, _, _⟩
    -- Normalize h₁ via w := tr0NormWord (vecToFin256 h₁) to r₁ ∈ {1, 2}!
    let m1 := vecToFin256 h₁
    have hm1 : m1 ≠ 0 := fun h0 => hh1ne ((vecToFin256_eq_zero_iff h₁).mp h0)
    let w := tr0NormWord m1
    let r1 := tr0ApplyWordFin w m1
    let r2 := tr0ApplyWordFin w (vecToFin256 h₂)
    -- Helper: any direction with quadRank ≤ 4 has norm rep ∈ {1, 2}!
    have hrep12 : ∀ m : Fin 256, m ≠ 0 → quadRank (f2Deriv (fin256ToVec m) det3_rk3_tr0) ≤ 4 →
        tr0ApplyWordFin (tr0NormWord m) m = 1 ∨ tr0ApplyWordFin (tr0NormWord m) m = 2 := by
      intro m hm hle
      have hspec := tr0NormWord_spec m hm
      rcases hspec with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have h6 := tr0_rep_rank_ge_6 (tr0ApplyWordFin (tr0NormWord m) m) (Or.inl h)
        have hqr : quadRank (f2Deriv (fin256ToVec (tr0ApplyWordFin (tr0NormWord m) m)) det3_rk3_tr0) =
            quadRank (f2Deriv (fin256ToVec m) det3_rk3_tr0) := by
          rw [← tr0ApplyWordLin_fin256ToVec, htrans (tr0NormWord m) det3_rk3_tr0 (fin256ToVec m)]
          simpa using quadRank_comp_affine_eq (isCubic_det3_rk3_tr0 (fin256ToVec m)) 0
            (tr0ApplyWordLin (tr0NormWord m).reverse) (tr0ApplyWordLin (tr0NormWord m))
            (fun x => by simpa [List.reverse_reverse] using tr0ApplyWordLin_inv (tr0NormWord m).reverse x)
            (tr0ApplyWordLin_inv (tr0NormWord m))
        omega
      · exfalso
        have h6 := tr0_rep_rank_ge_6 (tr0ApplyWordFin (tr0NormWord m) m) (Or.inr (Or.inl h))
        have hqr : quadRank (f2Deriv (fin256ToVec (tr0ApplyWordFin (tr0NormWord m) m)) det3_rk3_tr0) =
            quadRank (f2Deriv (fin256ToVec m) det3_rk3_tr0) := by
          rw [← tr0ApplyWordLin_fin256ToVec, htrans (tr0NormWord m) det3_rk3_tr0 (fin256ToVec m)]
          simpa using quadRank_comp_affine_eq (isCubic_det3_rk3_tr0 (fin256ToVec m)) 0
            (tr0ApplyWordLin (tr0NormWord m).reverse) (tr0ApplyWordLin (tr0NormWord m))
            (fun x => by simpa [List.reverse_reverse] using tr0ApplyWordLin_inv (tr0NormWord m).reverse x)
            (tr0ApplyWordLin_inv (tr0NormWord m))
        omega
      · exfalso
        have h6 := tr0_rep_rank_ge_6 (tr0ApplyWordFin (tr0NormWord m) m) (Or.inr (Or.inr (Or.inl h)))
        have hqr : quadRank (f2Deriv (fin256ToVec (tr0ApplyWordFin (tr0NormWord m) m)) det3_rk3_tr0) =
            quadRank (f2Deriv (fin256ToVec m) det3_rk3_tr0) := by
          rw [← tr0ApplyWordLin_fin256ToVec, htrans (tr0NormWord m) det3_rk3_tr0 (fin256ToVec m)]
          simpa using quadRank_comp_affine_eq (isCubic_det3_rk3_tr0 (fin256ToVec m)) 0
            (tr0ApplyWordLin (tr0NormWord m).reverse) (tr0ApplyWordLin (tr0NormWord m))
            (fun x => by simpa [List.reverse_reverse] using tr0ApplyWordLin_inv (tr0NormWord m).reverse x)
            (tr0ApplyWordLin_inv (tr0NormWord m))
        omega
      · exfalso
        have h6 := tr0_rep_rank_ge_6 (tr0ApplyWordFin (tr0NormWord m) m) (Or.inr (Or.inr (Or.inr h)))
        have hqr : quadRank (f2Deriv (fin256ToVec (tr0ApplyWordFin (tr0NormWord m) m)) det3_rk3_tr0) =
            quadRank (f2Deriv (fin256ToVec m) det3_rk3_tr0) := by
          rw [← tr0ApplyWordLin_fin256ToVec, htrans (tr0NormWord m) det3_rk3_tr0 (fin256ToVec m)]
          simpa using quadRank_comp_affine_eq (isCubic_det3_rk3_tr0 (fin256ToVec m)) 0
            (tr0ApplyWordLin (tr0NormWord m).reverse) (tr0ApplyWordLin (tr0NormWord m))
            (fun x => by simpa [List.reverse_reverse] using tr0ApplyWordLin_inv (tr0NormWord m).reverse x)
            (tr0ApplyWordLin_inv (tr0NormWord m))
        omega
    have hr1_12 : r1 = 1 ∨ r1 = 2 := by
      have hle4_1' : quadRank (f2Deriv h₁ det3_rk3_tr0) ≤ 4 := hle4_1
      exact hrep12 m1 hm1 (by simpa [m1, fin256ToVec_vecToFin256] using hle4_1')
    -- Transport the Case A data along any Aut(tr0) word `u`!
    have hKillPair : ∀ (u : List (Fin 4)) (p q : Fin 256),
        tr0ApplyWordLin u h₁ = fin256ToVec p → tr0ApplyWordLin u h₂ = fin256ToVec q →
        (p = 1 ∧ q = 16) ∨ (p = 2 ∧ q = 4) → False := by
      intro u p q hp hq hpq
      let P3' := P3.substAffine 0 (tr0ApplyWordLin u.reverse)
      have hws_tr : ∀ g ∈ wireSpan P3 3, (fun y => g (tr0ApplyWordLin u.reverse y)) ∈ wireSpan P3' 3 :=
        fun g hg => by simpa using P3.substAffine_wireSpan 0 (tr0ApplyWordLin u.reverse) hg
      have hDp_mem : f2Deriv (fin256ToVec p) det3_rk3_tr0 ∈ wireSpan P3' 3 := by
        rw [← hp, htrans u det3_rk3_tr0 h₁]; exact hws_tr _ hD1_mem
      have hDq_mem : f2Deriv (fin256ToVec q) det3_rk3_tr0 ∈ wireSpan P3' 3 := by
        rw [← hq, htrans u det3_rk3_tr0 h₂]; exact hws_tr _ hD2_mem
      have hq_gate : ∀ t : Fin 3, IsQuad (P3'.gateFun t) := fun t => by
        have hgt : P3'.gateFun t = fun y => P3.gateFun t (0 + tr0ApplyWordLin u.reverse y) := by
          ext y; simp [P3', MCProgram.gateFun, P3.substAffine_allWires_gate]
        rw [hgt]
        fin_cases t
        · exact isQuad_comp_affine 0 _ hallq.1
        · exact isQuad_comp_affine 0 _ hallq.2.1
        · exact isQuad_comp_affine 0 _ hallq.2.2
      rcases three_gate_all_quad_span3 P3' (hq_gate 0) (hq_gate 1) (hq_gate 2) with
        ⟨C₀, C₁, C₂, hC0q, hC1q, hC2q, hcr0, hcr1, hcr2, hcspan, _⟩
      rcases hcspan _ hDp_mem with ⟨x₀, x₁, x₂, hpmp⟩
      rcases hcspan _ hDq_mem with ⟨y₀, y₁, y₂, hpmq⟩
      have hp_ne : fin256ToVec p ≠ 0 := by rw [← hp]; intro h0; apply hh1ne; rw [← tr0ApplyWordLin_inv u h₁, h0, map_zero]
      have hq_ne : fin256ToVec q ≠ 0 := by rw [← hq]; intro h0; apply hh2ne; rw [← tr0ApplyWordLin_inv u h₂, h0, map_zero]
      have hpq_ne : fin256ToVec p + fin256ToVec q ≠ 0 := by
        rw [← hp, ← hq, ← map_add]; intro h0; apply hh12_ne0; rw [← tr0ApplyWordLin_inv u (h₁ + h₂), h0, map_zero]
      have hrk_pq : 4 ≤ (polarMat (f2Deriv (fin256ToVec p) det3_rk3_tr0) + polarMat (f2Deriv (fin256ToVec q) det3_rk3_tr0)).rank := by
        have hDpq_const : f2Deriv (fin256ToVec q) (f2Deriv (fin256ToVec p) det3_rk3_tr0) = fun _ => c12 := by
          ext y
          rw [← hp, ← hq, htrans u det3_rk3_tr0 h₁]
          have h1 : f2Deriv (tr0ApplyWordLin u h₂) (fun z => f2Deriv h₁ det3_rk3_tr0 (tr0ApplyWordLin u.reverse z)) y =
              f2Deriv h₂ (f2Deriv h₁ det3_rk3_tr0) (tr0ApplyWordLin u.reverse y) := by
            simp only [f2Deriv, map_add, tr0ApplyWordLin_inv]
          rw [h1, hc12]
        have hsum_eq : f2Deriv (fin256ToVec p + fin256ToVec q) det3_rk3_tr0 =
            f2Deriv (fin256ToVec p) det3_rk3_tr0 + f2Deriv (fin256ToVec q) det3_rk3_tr0 + fun _ => c12 := by
          ext x; rw [f2Deriv_add_dir, f2Deriv_comm (fin256ToVec p) (fin256ToVec q), hDpq_const]; rfl
        have h4 := tr0_all_deriv_rank_ge_4 _ hpq_ne
        rw [hsum_eq, quadRank_add_affine _ _ (isAffine_const c12)] at h4
        simpa [quadRank, polarMat_add] using h4
      rcases rank4_pair_middle_wedge (tr0_all_deriv_rank_ge_4 _ hp_ne) (tr0_all_deriv_rank_ge_4 _ hq_ne)
        hrk_pq hcr0 hcr1 hcr2 ⟨x₀, x₁, x₂, hpmp⟩ ⟨y₀, y₁, y₂, hpmq⟩ with
        ⟨W, hWmem, _, _, _, hAW, hBW, hWrange, hWspan⟩
      have hWq : ∃ B : BFun 8, IsQuad B ∧ W = polarMat B := by
        rcases hWmem with rfl | rfl | rfl
        · exact ⟨C₀, hC0q, rfl⟩
        · exact ⟨C₁, hC1q, rfl⟩
        · exact ⟨C₂, hC2q, rfl⟩
      rcases hWq with ⟨Bw, hBwq, rfl⟩
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- (1, 16) Cartan kill!
        -- Show range(D_1) ∩ range(D_16) ≤ span {e_1, e_3}!
        have h1_rows : ∀ v ∈ LinearMap.range (polarMat (f2Deriv (fin256ToVec 1) det3_rk3_tr0)).mulVecLin,
            v 0 = 0 ∧ v 2 = 0 ∧ v 4 = 0 ∧ v 6 = 0 := by
          rintro _ ⟨x, rfl⟩
          have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) →
              ∀ j : Fin 8, tr0DerivPolarBool 1 i j = false := by decide
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            (simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, tr0_polarMat_eq_bool]
             refine Finset.sum_eq_zero fun j _ => ?_
             rw [hdec _ (by simp) j]; simp [boolToZ2])
        have h16_rows : ∀ v ∈ LinearMap.range (polarMat (f2Deriv (fin256ToVec 16) det3_rk3_tr0)).mulVecLin,
            v 5 = 0 ∧ v 7 = 0 := by
          rintro _ ⟨x, rfl⟩
          have hdec : ∀ (i : Fin 8), (i = 5 ∨ i = 7) →
              ∀ j : Fin 8, tr0DerivPolarBool 16 i j = false := by decide
          refine ⟨?_, ?_⟩ <;>
            (simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, tr0_polarMat_eq_bool]
             refine Finset.sum_eq_zero fun j _ => ?_
             rw [hdec _ (by simp) j]; simp [boolToZ2])
        have hle_sp : LinearMap.range (polarMat Bw).mulVecLin ≤
            Submodule.span (ZMod 2) ({Pi.single (1 : Fin 8) (1 : ZMod 2), Pi.single 3 1} : Set (Vec 8)) := by
          intro v hv
          have hv1 := h1_rows v (hWrange hv).1
          have hv16 := h16_rows v (hWrange hv).2
          rw [Submodule.mem_span_pair]
          refine ⟨v 1, v 3, ?_⟩
          ext i; fin_cases i <;> simp [hv1, hv16]
        have hW_eq := alt_matrix_range_le_span2 hBwq (Pi.single 1 1) (Pi.single 3 1)
          (Pi.single 1 1) (Pi.single 3 1) (by decide) (by decide) (by decide) (by decide) hle_sp
        have hW_w : polarMat Bw = wedgeMat (Pi.single 1 1) (Pi.single 3 1) := by
          rcases hW_eq with h0 | hw
          · exfalso; rw [h0, add_zero] at hAW; have := tr0_rep_rank_ge_4 1 (Or.inl rfl); unfold quadRank at this; omega
          · exact hw
        -- Restrict to the 3-var subspace ι (b, f, g) = ![0, b, 0, 0, 0, f, g, 0]!
        let ι : Vec 3 →ₗ[ZMod 2] Vec 8 :=
          { toFun := fun v => ![0, v 0, 0, 0, 0, v 1, v 2, 0]
            map_add' := fun x y => by ext i; fin_cases i <;> simp
            map_smul' := fun r x => by ext i; fin_cases i <;> simp }
        -- On {1, 5, 6} × {1, 5, 6}, ALL THREE of polarMat Bw, D_1 + polarMat Bw, D_16 + polarMat Bw vanish!
        have hvan : ∀ i j : Fin 8, (i = 1 ∨ i = 5 ∨ i = 6) → (j = 1 ∨ j = 5 ∨ j = 6) →
            polarMat Bw i j = 0 ∧
            (polarMat (f2Deriv (fin256ToVec 1) det3_rk3_tr0) + polarMat Bw) i j = 0 ∧
            (polarMat (f2Deriv (fin256ToVec 16) det3_rk3_tr0) + polarMat Bw) i j = 0 := by
          intro i j hi hj
          rw [hW_w]
          have hdec1 : ∀ i j : Fin 8, (i = 1 ∨ i = 5 ∨ i = 6) → (j = 1 ∨ j = 5 ∨ j = 6) →
              tr0DerivPolarBool 1 i j = false ∧ tr0DerivPolarBool 16 i j = false := by decide
          have hdec2 : ∀ i j : Fin 8, (i = 1 ∨ i = 5 ∨ i = 6) → (j = 1 ∨ j = 5 ∨ j = 6) →
              wedgeMat (Pi.single (1 : Fin 8) (1 : ZMod 2)) (Pi.single 3 1) i j = 0 := by
            intro a b ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              simp [wedgeMat]
          have ⟨hd1, hd16⟩ := hdec1 i j hi hj
          have hw0 := hdec2 i j hi hj
          refine ⟨hw0, ?_, ?_⟩
          · simp [tr0_polarMat_eq_bool, hd1, hw0, boolToZ2]
          · simp [tr0_polarMat_eq_bool, hd16, hw0, boolToZ2]
        -- Therefore EVERY Q ∈ wireSpan P3' 3 has polarMat (Q ∘ ι) = 0, so Q ∘ ι is AFFINE!
        have hws_aff : ∀ Q ∈ wireSpan P3' 3, IsAffine (fun v => Q (ι v)) := by
          intro Q hQm
          have hQq : IsQuad Q := by
            rw [wireSpan_mem_iff_exists_comb] at hQm
            rcases hQm with ⟨a', c', ha', _, rfl⟩
            rw [Fin.sum_univ_three]
            exact isQuad_add (isQuad_of_isAffine ha')
              (isQuad_add (isQuad_add (isQuad_smul _ (hq_gate 0)) (isQuad_smul _ (hq_gate 1))) (isQuad_smul _ (hq_gate 2)))
          rw [isAffine_iff_isQuad_polarMat_zero]
          refine ⟨by simpa using isQuad_comp_affine 0 ι hQq, ?_⟩
          rcases hcspan Q hQm with ⟨c0, c1, c2, hpmQ⟩
          rcases hWspan c0 c1 c2 with ⟨d0, d1, d2, hdQ⟩
          have hpmQ' : polarMat Q = d0 • polarMat Bw +
              d1 • (polarMat (f2Deriv (fin256ToVec 1) det3_rk3_tr0) + polarMat Bw) +
              d2 • (polarMat (f2Deriv (fin256ToVec 16) det3_rk3_tr0) + polarMat Bw) := hpmQ.trans hdQ
          ext a b
          have hcomp := polarMat_comp_affine 0 ι hQq
          simp only [zero_add] at hcomp
          rw [hcomp, hpmQ']
          have hι_idx : ∀ k : Fin 3, ∃ idx : Fin 8, (idx = 1 ∨ idx = 5 ∨ idx = 6) ∧
              ι (Pi.single k 1) = Pi.single idx 1 := fun k => by
            fin_cases k
            · exact ⟨1, Or.inl rfl, by ext t; fin_cases t <;> decide⟩
            · exact ⟨5, Or.inr (Or.inl rfl), by ext t; fin_cases t <;> decide⟩
            · exact ⟨6, Or.inr (Or.inr rfl), by ext t; fin_cases t <;> decide⟩
          rcases hι_idx a with ⟨ia, hia, hia_eq⟩
          rcases hι_idx b with ⟨ib, hib, hib_eq⟩
          have hmul : ∀ M : Matrix (Fin 8) (Fin 8) (ZMod 2),
              ((linMat ι)ᵀ * M * linMat ι) a b = M ia ib := fun M => by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, linMat]
            have h1 : ∀ r : Fin 8, ι (Pi.single a 1) r = if r = ia then 1 else 0 := fun r => by
              rw [hia_eq]; simp [Pi.single_apply]
            have h2 : ∀ r : Fin 8, ι (Pi.single b 1) r = if r = ib then 1 else 0 := fun r => by
              rw [hib_eq]; simp [Pi.single_apply]
            simp only [h1, h2]
            rw [Finset.sum_eq_single ib]
            · simp only [↓reduceIte, mul_one]
              rw [Finset.sum_eq_single ia]
              · simp
              · intro r _ hne; simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro r _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hmul]
          have ⟨hv0, hv1, hv2⟩ := hvan ia ib hia hib
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hv1 hv2 ⊢
          rw [hv0, add_zero] at hv1 hv2
          simp [hv0, hv1, hv2]
        -- Hence det3_rk3_tr0 ∘ ι is quadratic!
        have hcomp_eq : (fun v : Vec 3 => det3_rk3_tr0 (ι v)) =
            (fun v => Q₀ (tr0ApplyWordLin u.reverse (ι v))) +
            (fun v => L₃ (tr0ApplyWordLin u.reverse (ι v))) * (fun v => R₃ (tr0ApplyWordLin u.reverse (ι v))) +
            (fun v => L₄ (tr0ApplyWordLin u.reverse (ι v))) * (fun v => R₄ (tr0ApplyWordLin u.reverse (ι v))) := by
          ext v
          rw [← tr0ApplyWordLin_preserves u.reverse (ι v), hfeq]; rfl
        have htr_q : IsQuad (fun v : Vec 3 => det3_rk3_tr0 (ι v)) := by
          rw [hcomp_eq]
          exact isQuad_add (isQuad_add (isQuad_of_isAffine (hws_aff _ (hws_tr _ hQ₀)))
            (isAffine_mul_isQuad (hws_aff _ (hws_tr _ hL₃)) (hws_aff _ (hws_tr _ hR₃))))
            (isAffine_mul_isQuad (hws_aff _ (hws_tr _ hL₄)) (hws_aff _ (hws_tr _ hR₄)))
        -- Contradiction: (det3_rk3_tr0 ∘ ι) (b, f, g) = b * f * g has nonzero 3rd derivative!
        have h0 := congr_fun (htr_q ![1, 0, 0] ![0, 1, 0] ![0, 0, 1]) 0
        have h1 : f2Deriv ![1, 0, 0] (f2Deriv ![0, 1, 0] (f2Deriv ![0, 0, 1] (fun v : Vec 3 => det3_rk3_tr0 (ι v)))) 0 = 1 := by
          simp [f2Deriv, det3_rk3_tr0, ι]
        rw [h1] at h0; exact one_ne_zero h0
      · -- (2, 4) single-pf4 kill!
        have h2_rows : ∀ v ∈ LinearMap.range (polarMat (f2Deriv (fin256ToVec 2) det3_rk3_tr0)).mulVecLin,
            v 1 = 0 ∧ v 2 = 0 ∧ v 7 = 0 ∧ v 0 = v 4 := by
          rintro _ ⟨x, rfl⟩
          have hdec0 : ∀ (i : Fin 8), (i = 1 ∨ i = 2 ∨ i = 7) →
              ∀ j : Fin 8, tr0DerivPolarBool 2 i j = false := by decide
          have hdec04 : ∀ j : Fin 8, tr0DerivPolarBool 2 0 j = tr0DerivPolarBool 2 4 j := by decide
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, tr0_polarMat_eq_bool]
            exact Finset.sum_eq_zero fun j _ => by rw [hdec0 1 (Or.inl rfl) j]; simp [boolToZ2]
          · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, tr0_polarMat_eq_bool]
            exact Finset.sum_eq_zero fun j _ => by rw [hdec0 2 (Or.inr (Or.inl rfl)) j]; simp [boolToZ2]
          · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, tr0_polarMat_eq_bool]
            exact Finset.sum_eq_zero fun j _ => by rw [hdec0 7 (Or.inr (Or.inr rfl)) j]; simp [boolToZ2]
          · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, tr0_polarMat_eq_bool]
            exact Finset.sum_congr rfl fun j _ => by rw [hdec04 j]
        have h4_rows : ∀ v ∈ LinearMap.range (polarMat (f2Deriv (fin256ToVec 4) det3_rk3_tr0)).mulVecLin,
            v 0 = 0 ∧ v 5 = 0 := by
          rintro _ ⟨x, rfl⟩
          have hdec : ∀ (i : Fin 8), (i = 0 ∨ i = 5) →
              ∀ j : Fin 8, tr0DerivPolarBool 4 i j = false := by decide
          refine ⟨?_, ?_⟩ <;>
            (simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, tr0_polarMat_eq_bool]
             exact Finset.sum_eq_zero fun j _ => by rw [hdec _ (by simp) j]; simp [boolToZ2])
        have hle_sp : LinearMap.range (polarMat Bw).mulVecLin ≤
            Submodule.span (ZMod 2) ({Pi.single (3 : Fin 8) (1 : ZMod 2), Pi.single 6 1} : Set (Vec 8)) := by
          intro v hv
          rcases h2_rows v (hWrange hv).1 with ⟨h1, h2, h7, h04⟩
          rcases h4_rows v (hWrange hv).2 with ⟨h0, h5⟩
          have h4 : v 4 = 0 := h04.symm.trans h0
          rw [Submodule.mem_span_pair]
          refine ⟨v 3, v 6, ?_⟩
          ext i; fin_cases i <;> simp [h0, h1, h2, h4, h5, h7]
        have hW_eq := alt_matrix_range_le_span2 hBwq (Pi.single 3 1) (Pi.single 6 1)
          (Pi.single 3 1) (Pi.single 6 1) (by decide) (by decide) (by decide) (by decide) hle_sp
        rcases hW_eq with h0 | hw
        · rw [h0, add_zero] at hAW
          have := tr0_rep_rank_ge_4 2 (Or.inr (Or.inl rfl)); unfold quadRank at this; omega
        · rw [hw] at hAW
          have h4 : 4 ≤ (polarMat (f2Deriv (fin256ToVec 2) det3_rk3_tr0) +
              wedgeMat (Pi.single 3 1) (Pi.single 6 1)).rank := by
            refine pf4_eq_one_imp_rank_ge_4 _
              (fun a => by
                simp only [Matrix.add_apply, polarMat, polarForm_self, zero_add, wedgeMat]
                fin_cases a <;> decide)
              (fun a b => by simp [Matrix.add_apply, polarMat, polarForm_symm, wedgeMat, mul_comm, add_comm])
              0 3 5 6 ?_
            simp only [pf4, Matrix.add_apply, tr0_polarMat_eq_bool, wedgeMat, Pi.single_apply]
            decide
          omega
    -- Check that c12 = 0 (since r1 ∈ {1, 2} has NO c=1 partner!) and normalize (r1, r2) to (1,16) or (2,4)!
    have hD12_tr : ∀ x : Vec 8, f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk3_tr0) x = c12 := by
      intro x
      have hr1_v : fin256ToVec r1 = tr0ApplyWordLin w h₁ := by
        simp only [r1, ← tr0ApplyWordLin_fin256ToVec, m1, fin256ToVec_vecToFin256]
      have hr2_v : fin256ToVec r2 = tr0ApplyWordLin w h₂ := by
        simp only [r2, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      rw [hr1_v, hr2_v, htrans w det3_rk3_tr0 h₁]
      have h1 : f2Deriv (tr0ApplyWordLin w h₂) (fun z => f2Deriv h₁ det3_rk3_tr0 (tr0ApplyWordLin w.reverse z)) x =
          f2Deriv h₂ (f2Deriv h₁ det3_rk3_tr0) (tr0ApplyWordLin w.reverse x) := by
        simp only [f2Deriv, map_add, tr0ApplyWordLin_inv]
      rw [h1, hc12]
    have hD12_bool : tr0SecondDerivConst r1.val r2.val (c12 == 1) = true := by
      rw [tr0SecondDerivConst, List.all_eq_true]
      intro x _
      have hx := hD12_tr (fin256ToVec x)
      have h1 : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk3_tr0) (fin256ToVec x) =
          boolToZ2 (xor (tr0DerivBool r1.val (x.val ^^^ r2.val)) (tr0DerivBool r1.val x.val)) := by
        change f2Deriv (fin256ToVec r1) det3_rk3_tr0 (fin256ToVec x + fin256ToVec r2) +
               f2Deriv (fin256ToVec r1) det3_rk3_tr0 (fin256ToVec x) = _
        have hadd : vecToFin256 (fin256ToVec x + fin256ToVec r2) = fin256Xor x r2 := by
          rw [← fin256ToVec_xor, vecToFin256_fin256ToVec]
        rw [tr0_f2Deriv_eq_bool, tr0_f2Deriv_eq_bool, hadd, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec,
          boolToZ2_xor]; rfl
      rw [h1, zmod2_eq_boolToZ2 c12] at hx
      simp only [beq_iff_eq]
      cases hL : xor (tr0DerivBool r1.val (x.val ^^^ r2.val)) (tr0DerivBool r1.val x.val) <;>
        cases hR : (c12 == 1) <;> simp_all [boolToZ2]
    have hc12_0 : c12 = 0 := by
      rcases zmod2_eq_zero_or_one c12 with rfl | rfl
      · rfl
      · exfalso
        have hfalse := tr0_c1_only_79 r1 (by rcases hr1_12 with h | h <;> simp [h]) r2
        simp [hfalse] at hD12_bool
    have hr2_ne0 : r2 ≠ 0 := by
      intro h0
      have hv : tr0ApplyWordLin w h₂ = 0 := by
        calc tr0ApplyWordLin w h₂ = fin256ToVec r2 := by simp [r2, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
          _ = 0 := by rw [h0]; ext i; fin_cases i <;> decide
      apply hh2ne; rw [← tr0ApplyWordLin_inv w h₂, hv, map_zero]
    have hr12_ne : r2 ≠ r1 := by
      intro heq
      have hv : tr0ApplyWordLin w h₁ = tr0ApplyWordLin w h₂ := by
        calc tr0ApplyWordLin w h₁ = fin256ToVec r1 := by simp [r1, ← tr0ApplyWordLin_fin256ToVec, m1, fin256ToVec_vecToFin256]
          _ = fin256ToVec r2 := by rw [heq]
          _ = tr0ApplyWordLin w h₂ := by simp [r2, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      apply hh12ne; rw [← tr0ApplyWordLin_inv w h₁, ← tr0ApplyWordLin_inv w h₂, hv]
    have hr2_le4 : quadRank (f2Deriv (fin256ToVec r2) det3_rk3_tr0) ≤ 4 := by
      have hv : fin256ToVec r2 = tr0ApplyWordLin w h₂ := by simp [r2, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      rw [hv, htrans w det3_rk3_tr0 h₂]
      have hqr : quadRank (fun y => f2Deriv h₂ det3_rk3_tr0 (tr0ApplyWordLin w.reverse y)) =
          quadRank (f2Deriv h₂ det3_rk3_tr0) := by
        simpa using quadRank_comp_affine_eq (isCubic_det3_rk3_tr0 h₂) 0
          (tr0ApplyWordLin w.reverse) (tr0ApplyWordLin w)
          (fun x => by simpa [List.reverse_reverse] using tr0ApplyWordLin_inv w.reverse x)
          (tr0ApplyWordLin_inv w)
      rw [hqr]; exact hle4_2
    have hr12_le4 : quadRank (f2Deriv (fin256ToVec (fin256Xor r1 r2)) det3_rk3_tr0) ≤ 4 := by
      have hv : fin256ToVec (fin256Xor r1 r2) = tr0ApplyWordLin w (h₁ + h₂) := by
        rw [fin256ToVec_xor, map_add]; simp [r1, r2, m1, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      rw [hv, htrans w det3_rk3_tr0 (h₁ + h₂)]
      have hqr : quadRank (fun y => f2Deriv (h₁ + h₂) det3_rk3_tr0 (tr0ApplyWordLin w.reverse y)) =
          quadRank (f2Deriv (h₁ + h₂) det3_rk3_tr0) := by
        simpa using quadRank_comp_affine_eq (isCubic_det3_rk3_tr0 (h₁ + h₂)) 0
          (tr0ApplyWordLin w.reverse) (tr0ApplyWordLin w)
          (fun x => by simpa [List.reverse_reverse] using tr0ApplyWordLin_inv w.reverse x)
          (tr0ApplyWordLin_inv w)
      have hle_sum : quadRank (f2Deriv (h₁ + h₂) det3_rk3_tr0) ≤ 4 := by
        rw [hD12_eq, quadRank_add_affine _ _ (isAffine_const c12)]
        simpa [quadRank, polarMat_add] using hle4_12
      rw [hqr]; exact hle_sum
    have hr12_ne0 : fin256Xor r1 r2 ≠ 0 := by
      intro h0; apply hr12_ne
      have := fin256ToVec_xor r1 r2; rw [h0] at this
      have hzero : fin256ToVec 0 = 0 := by ext i; fin_cases i <;> decide
      rw [hzero] at this
      have heq : fin256ToVec r2 = fin256ToVec r1 := by
        ext i; have hi := congr_fun this i; simp only [Pi.zero_apply, Pi.add_apply] at hi
        calc fin256ToVec r2 i = (fin256ToVec r1 i + fin256ToVec r2 i) + fin256ToVec r1 i := by
              rw [add_comm (fin256ToVec r1 i), add_assoc, zmod2_add_self, add_zero]
          _ = fin256ToVec r1 i := by rw [← hi, zero_add]
      rw [← vecToFin256_fin256ToVec r2, ← vecToFin256_fin256ToVec r1, heq]
    have hD12_false : tr0SecondDerivConst r1.val r2.val false = true := by
      have h01 : ((0 : ZMod 2) == 1) = false := by decide
      simpa [hc12_0, h01] using hD12_bool
    have hr1_vec : tr0ApplyWordLin w h₁ = fin256ToVec r1 := by simp [r1, m1, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
    have hr2_vec : tr0ApplyWordLin w h₂ = fin256ToVec r2 := by simp [r2, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
    rcases hr1_12 with hr1 | hr1
    · rw [hr1] at hD12_false hr12_ne hr12_ne0 hr12_le4 hr1_vec
      have hcand := tr0_rk4_planes_h1_1 r2 hr2_ne0 hr12_ne hD12_false (hrep12 r2 hr2_ne0 hr2_le4)
        (hrep12 (fin256Xor 1 r2) hr12_ne0 hr12_le4)
      have hstab : ∀ (s : List (Fin 4)), tr0ApplyWordFin s 1 = 1 → tr0ApplyWordFin s r2 = 16 → False := by
        intro s hs1 hs2
        refine hKillPair (w ++ s) 1 16 ?_ ?_ (Or.inl ⟨rfl, rfl⟩)
        · rw [tr0ApplyWordLin_append, hr1_vec, tr0ApplyWordLin_fin256ToVec, hs1]
        · rw [tr0ApplyWordLin_append, hr2_vec, tr0ApplyWordLin_fin256ToVec, hs2]
      rcases hcand with h | h | h | h | h | h
      · exact hstab [] (by decide) (by rw [h]; decide)
      · exact hstab [0, 1, 0] (by decide) (by rw [h]; decide)
      · exact hstab [1, 2, 1] (by decide) (by rw [h]; decide)
      · exact hstab [1, 2, 0, 1] (by decide) (by rw [h]; decide)
      · exact hstab [1, 3, 2, 1] (by decide) (by rw [h]; decide)
      · exact hstab [1, 0, 2, 1] (by decide) (by rw [h]; decide)
    · rw [hr1] at hD12_false hr12_ne hr12_ne0 hr12_le4 hr1_vec
      have hcand := tr0_rk4_planes_h1_2 r2 hr2_ne0 hr12_ne hD12_false (hrep12 r2 hr2_ne0 hr2_le4)
        (hrep12 (fin256Xor 2 r2) hr12_ne0 hr12_le4)
      have hstab : ∀ (s : List (Fin 4)), tr0ApplyWordFin s 2 = 2 → tr0ApplyWordFin s r2 = 4 → False := by
        intro s hs1 hs2
        refine hKillPair (w ++ s) 2 4 ?_ ?_ (Or.inr ⟨rfl, rfl⟩)
        · rw [tr0ApplyWordLin_append, hr1_vec, tr0ApplyWordLin_fin256ToVec, hs1]
        · rw [tr0ApplyWordLin_append, hr2_vec, tr0ApplyWordLin_fin256ToVec, hs2]
      rcases hcand with h | h | h | h
      · exact hstab [] (by decide) (by rw [h]; decide)
      · exact hstab [0, 1, 0, 2, 0, 1, 0] (by decide) (by rw [h]; decide)
      · exact hstab [0, 3] (by decide) (by rw [h]; decide)
      · exact hstab [1, 2, 1, 0, 3] (by decide) (by rw [h]; decide)
  · -- CASE B1: ∀ x, D_a f x = c1 → D_b f x = c2! Normalize a to one of the 6 reps!
    rcases hB1 with ⟨a, b, hane, hbne, habne, c1, c2, himp⟩
    let ma := vecToFin256 a
    have hma : ma ≠ 0 := fun h0 => hane ((vecToFin256_eq_zero_iff a).mp h0)
    let w := tr0NormWord ma
    let ra := tr0ApplyWordFin w ma
    let rb := tr0ApplyWordFin w (vecToFin256 b)
    have hra : ra ∈ ([1, 2, 5, 11, 12, 79] : List (Fin 256)) := by
      rcases tr0NormWord_spec ma hma with h | h | h | h | h | h <;> simp [ra, w, h]
    have hrb0 : rb ≠ 0 := by
      intro h0
      have hv : tr0ApplyWordLin w b = 0 := by
        calc tr0ApplyWordLin w b = fin256ToVec rb := by simp [rb, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
          _ = 0 := by rw [h0]; ext i; fin_cases i <;> decide
      apply hbne; rw [← tr0ApplyWordLin_inv w b, hv, map_zero]
    have hrba : rb ≠ ra := by
      intro heq
      have hv : tr0ApplyWordLin w a = tr0ApplyWordLin w b := by
        calc tr0ApplyWordLin w a = fin256ToVec ra := by simp [ra, ma, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
          _ = fin256ToVec rb := by rw [heq]
          _ = tr0ApplyWordLin w b := by simp [rb, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      apply habne; rw [← tr0ApplyWordLin_inv w a, ← tr0ApplyWordLin_inv w b, hv]
    have hok := tr0_B1_all_ok ra hra rb hrb0 hrba
    rcases tr0B1PairOk_sound ra.val rb.val hok (c1 == 1) (!(c2 == 1)) with ⟨x0, hx1, hx2⟩
    let y0 : Vec 8 := tr0ApplyWordLin w.reverse (fin256ToVec x0)
    have hda : f2Deriv a det3_rk3_tr0 y0 = c1 := by
      have h1 := congr_fun (htrans w det3_rk3_tr0 a) (fin256ToVec x0)
      have hra_v : tr0ApplyWordLin w a = fin256ToVec ra := by simp [ra, ma, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      rw [hra_v, tr0_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hx1] at h1
      rw [← h1, ← zmod2_eq_boolToZ2 c1]
    have hdb : f2Deriv b det3_rk3_tr0 y0 = c2 + 1 := by
      have h1 := congr_fun (htrans w det3_rk3_tr0 b) (fin256ToVec x0)
      have hrb_v : tr0ApplyWordLin w b = fin256ToVec rb := by simp [rb, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      rw [hrb_v, tr0_f2Deriv_eq_bool, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec, hx2] at h1
      rw [← h1]
      rcases zmod2_eq_zero_or_one c2 with rfl | rfl <;> decide
    have hcontra := himp y0 hda
    rw [hdb] at hcontra
    rcases zmod2_eq_zero_or_one c2 with rfl | rfl <;> (simp at hcontra)
  · -- CASE B2: c = 1 plane + D_{h₁} f ∈ wireSpan P3 3 + f = Q ∈ wireSpan P3 3 on {D_{h₁} f = c}!
    rcases hB2 with ⟨hD12, hD1_mem, c, Q, hQ_mem, hQeq⟩
    let m1 := vecToFin256 h₁
    have hm1 : m1 ≠ 0 := fun h0 => hh1ne ((vecToFin256_eq_zero_iff h₁).mp h0)
    let w := tr0NormWord m1
    let r1 := tr0ApplyWordFin w m1
    let r2 := tr0ApplyWordFin w (vecToFin256 h₂)
    -- Show r1 MUST be 79 (by tr0_c1_only_79)!
    have hD12_bool : tr0SecondDerivConst r1.val r2.val true = true := by
      rw [tr0SecondDerivConst, List.all_eq_true]
      intro x _
      have hr1_v : fin256ToVec r1 = tr0ApplyWordLin w h₁ := by simp [r1, m1, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      have hr2_v : fin256ToVec r2 = tr0ApplyWordLin w h₂ := by simp [r2, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      have hx : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk3_tr0) (fin256ToVec x) = 1 := by
        rw [hr1_v, hr2_v, htrans w det3_rk3_tr0 h₁]
        have h1 : f2Deriv (tr0ApplyWordLin w h₂) (fun z => f2Deriv h₁ det3_rk3_tr0 (tr0ApplyWordLin w.reverse z)) (fin256ToVec x) =
            f2Deriv h₂ (f2Deriv h₁ det3_rk3_tr0) (tr0ApplyWordLin w.reverse (fin256ToVec x)) := by
          simp only [f2Deriv, map_add, tr0ApplyWordLin_inv]
        rw [h1]; exact hD12 _
      have h1 : f2Deriv (fin256ToVec r2) (f2Deriv (fin256ToVec r1) det3_rk3_tr0) (fin256ToVec x) =
          boolToZ2 (xor (tr0DerivBool r1.val (x.val ^^^ r2.val)) (tr0DerivBool r1.val x.val)) := by
        change f2Deriv (fin256ToVec r1) det3_rk3_tr0 (fin256ToVec x + fin256ToVec r2) +
               f2Deriv (fin256ToVec r1) det3_rk3_tr0 (fin256ToVec x) = _
        have hadd : vecToFin256 (fin256ToVec x + fin256ToVec r2) = fin256Xor x r2 := by
          rw [← fin256ToVec_xor, vecToFin256_fin256ToVec]
        rw [tr0_f2Deriv_eq_bool, tr0_f2Deriv_eq_bool, hadd, vecToFin256_fin256ToVec, vecToFin256_fin256ToVec,
          boolToZ2_xor]; rfl
      rw [h1] at hx
      simp only [beq_iff_eq]
      cases hL : xor (tr0DerivBool r1.val (x.val ^^^ r2.val)) (tr0DerivBool r1.val x.val) <;> simp_all [boolToZ2]
    have hr1_79 : r1 = 79 := by
      rcases tr0NormWord_spec m1 hm1 with h | h | h | h | h | h
      · exfalso; have := tr0_c1_only_79 r1 (by simp [r1, w, h]) r2; simp_all
      · exfalso; have := tr0_c1_only_79 r1 (by simp [r1, w, h]) r2; simp_all
      · exfalso; have := tr0_c1_only_79 r1 (by simp [r1, w, h]) r2; simp_all
      · exfalso; have := tr0_c1_only_79 r1 (by simp [r1, w, h]) r2; simp_all
      · exfalso; have := tr0_c1_only_79 r1 (by simp [r1, w, h]) r2; simp_all
      · exact h
    -- Since quadRank (D_79 tr0) ≥ 6, three_gate_all_quad_of_rk6 forces Q to be quadratic!
    have hrk6 : 6 ≤ quadRank (f2Deriv h₁ det3_rk3_tr0) := by
      have h6 := tr0_rep_rank_ge_6 79 (Or.inr (Or.inr (Or.inr rfl)))
      have hqr : quadRank (f2Deriv (fin256ToVec 79) det3_rk3_tr0) = quadRank (f2Deriv h₁ det3_rk3_tr0) := by
        rw [← hr1_79]
        have hv : fin256ToVec r1 = tr0ApplyWordLin w h₁ := by simp [r1, m1, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
        rw [hv, htrans w det3_rk3_tr0 h₁]
        simpa using quadRank_comp_affine_eq (isCubic_det3_rk3_tr0 h₁) 0
          (tr0ApplyWordLin w.reverse) (tr0ApplyWordLin w)
          (fun x => by simpa [List.reverse_reverse] using tr0ApplyWordLin_inv w.reverse x)
          (tr0ApplyWordLin_inv w)
      omega
    have hallq := three_gate_all_quad_of_rk6 P3 hD1_mem (isCubic_det3_rk3_tr0 h₁) hrk6
    have hQq : IsQuad Q := by
      rw [wireSpan_mem_iff_exists_comb] at hQ_mem
      rcases hQ_mem with ⟨a', c', ha', _, rfl⟩
      rw [Fin.sum_univ_three]
      exact isQuad_add (isQuad_of_isAffine ha')
        (isQuad_add (isQuad_add (isQuad_smul _ hallq.1) (isQuad_smul _ hallq.2.1)) (isQuad_smul _ hallq.2.2))
    let Q' : BFun 8 := fun y => Q (tr0ApplyWordLin w.reverse y)
    have hQ'q : IsQuad Q' := by simpa [Q'] using isQuad_comp_affine 0 (tr0ApplyWordLin w.reverse) hQq
    have hQ'eq : ∀ y : Vec 8, f2Deriv (fin256ToVec 79) det3_rk3_tr0 y = c → det3_rk3_tr0 y = Q' y := by
      intro y hy
      rw [← hr1_79] at hy
      have hv : fin256ToVec r1 = tr0ApplyWordLin w h₁ := by simp [r1, m1, ← tr0ApplyWordLin_fin256ToVec, fin256ToVec_vecToFin256]
      rw [hv, htrans w det3_rk3_tr0 h₁] at hy
      rw [← tr0ApplyWordLin_preserves w.reverse y]
      exact hQeq (tr0ApplyWordLin w.reverse y) hy
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · exact tr0_dual_witness_refutes 79 false [1, 7, 10, 12, 17, 23, 26, 28]
        (by decide) (by decide) (by decide) (by decide) (by decide) ⟨Q', hQ'q, hQ'eq⟩
    · exact tr0_dual_witness_refutes 79 true [0, 4, 11, 15, 16, 18, 19, 21, 24, 25, 27, 30]
        (by decide) (by decide) (by decide) (by decide) (by decide) ⟨Q', hQ'q, hQ'eq⟩
  · -- CASE B3-rk2: impossible since EVERY nonzero derivative of tr0 has quadRank ≥ 4!
    have := tr0_all_deriv_rank_ge_4 h₁ hh1ne; omega
  · -- CASE B-rk2: impossible since EVERY nonzero derivative of tr0 has quadRank ≥ 4!
    have := tr0_all_deriv_rank_ge_4 h₁ hh1ne; omega


end Internal

/-! ## Section 4.2: Stage 4B — Orbit 1 (`det₃|_{a=0}`) Exact Lower Bound (`MC(det₃|_{a=0}) = 6`) -/

lemma isAffine_coord {n : ℕ} (i : Fin n) : IsAffine (fun x : Vec n => x i) :=
  ⟨0, Pi.single i 1, fun x => by simp [dotProduct, Pi.single_apply]⟩

lemma isQuad_mul_of_isAffine {n : ℕ} {f g : BFun n} (hf : IsAffine f) (hg : IsAffine g) :
    IsQuad (f * g) := by
  rcases hf with ⟨c₁, u₁, hf'⟩
  rcases hg with ⟨c₂, u₂, hg'⟩
  intro a b c; ext x
  simp only [f2Deriv, Pi.mul_apply, Pi.zero_apply, hf', hg', dotProduct_add]
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  calc _ = 2 * (4 * c₁ * c₂ + 4 * c₁ * (u₂ ⬝ᵥ x) + 2 * c₁ * (u₂ ⬝ᵥ a + u₂ ⬝ᵥ b + u₂ ⬝ᵥ c) +
          4 * (u₁ ⬝ᵥ x) * c₂ + 2 * (u₁ ⬝ᵥ a + u₁ ⬝ᵥ b + u₁ ⬝ᵥ c) * c₂ +
          4 * (u₁ ⬝ᵥ x) * (u₂ ⬝ᵥ x) +
          2 * (u₁ ⬝ᵥ x) * (u₂ ⬝ᵥ a + u₂ ⬝ᵥ b + u₂ ⬝ᵥ c) +
          2 * (u₁ ⬝ᵥ a + u₁ ⬝ᵥ b + u₁ ⬝ᵥ c) * (u₂ ⬝ᵥ x) +
          (u₁ ⬝ᵥ a) * (u₂ ⬝ᵥ b) + (u₁ ⬝ᵥ b) * (u₂ ⬝ᵥ a) +
          (u₁ ⬝ᵥ a) * (u₂ ⬝ᵥ c) + (u₁ ⬝ᵥ c) * (u₂ ⬝ᵥ a) +
          (u₁ ⬝ᵥ b) * (u₂ ⬝ᵥ c) + (u₁ ⬝ᵥ c) * (u₂ ⬝ᵥ b) +
          2 * ((u₁ ⬝ᵥ a) * (u₂ ⬝ᵥ a) + (u₁ ⬝ᵥ b) * (u₂ ⬝ᵥ b) + (u₁ ⬝ᵥ c) * (u₂ ⬝ᵥ c))) := by ring
    _ = 0 := by rw [h2, zero_mul]

lemma wireSpan_zero_isAffine {n k : ℕ} (P : MCProgram n k) (g : BFun n)
    (hg : g ∈ wireSpan P 0) : IsAffine g := by
  rw [wireSpan_mem_iff_exists_comb] at hg
  rcases hg with ⟨a, c, ha, hc, rfl⟩
  have h0 : (∑ i : Fin k, c i • P.gateFun i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hc i (Nat.zero_le _), zero_smul]
  rw [h0, add_zero]; exact ha

/-- For any two linearly independent vectors `a, b : Vec n` over `𝔽₂`, there exist dual witnesses
`v₁, v₂` with `a ⬝ᵥ v₁ = 1, b ⬝ᵥ v₁ = 0` and `a ⬝ᵥ v₂ = 0, b ⬝ᵥ v₂ = 1`. -/
lemma exists_dual_pair_of_indep {n : ℕ} {a b : Vec n} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ v₁ v₂ : Vec n, a ⬝ᵥ v₁ = 1 ∧ b ⬝ᵥ v₁ = 0 ∧ a ⬝ᵥ v₂ = 0 ∧ b ⬝ᵥ v₂ = 1 := by
  have hsingle : ∀ (u : Vec n) (i : Fin n), u ⬝ᵥ (Pi.single i (1 : ZMod 2)) = u i := by
    intro u i; simp [dotProduct, Pi.single_apply]
  by_cases h10 : ∃ i : Fin n, a i = 1 ∧ b i = 0
  · rcases h10 with ⟨i, hai, hbi⟩
    by_cases h01 : ∃ j : Fin n, a j = 0 ∧ b j = 1
    · rcases h01 with ⟨j, haj, hbj⟩
      exact ⟨Pi.single i 1, Pi.single j 1, by simp [hsingle, hai, hbi, haj, hbj]⟩
    · push Not at h01
      have hjb : ∃ j : Fin n, b j = 1 := by
        by_contra h; push Not at h; apply hb; ext j
        rcases zmod2_eq_zero_or_one (b j) with hj | hj; exact hj; exact (h j hj).elim
      rcases hjb with ⟨j, hbj⟩
      have haj : a j = 1 := by
        rcases zmod2_eq_zero_or_one (a j) with hj | hj
        · exact (h01 j hj hbj).elim
        · exact hj
      refine ⟨Pi.single i 1, Pi.single i 1 + Pi.single j 1, ?_, ?_, ?_, ?_⟩
      · rw [hsingle, hai]
      · rw [hsingle, hbi]
      · rw [dotProduct_add, hsingle, hsingle, hai, haj]; decide
      · rw [dotProduct_add, hsingle, hsingle, hbi, hbj]; decide
  · push Not at h10
    have hia : ∃ i : Fin n, a i = 1 := by
      by_contra h; push Not at h; apply ha; ext i
      rcases zmod2_eq_zero_or_one (a i) with hi | hi; exact hi; exact (h i hi).elim
    rcases hia with ⟨i, hai⟩
    have hbi : b i = 1 := by
      rcases zmod2_eq_zero_or_one (b i) with hi | hi
      · exact (h10 i hai hi).elim
      · exact hi
    have hdiff : ∃ j : Fin n, a j ≠ b j := by
      by_contra h; push Not at h; apply hab; ext j; exact h j
    rcases hdiff with ⟨j, hne⟩
    have haj : a j = 0 := by
      rcases zmod2_eq_zero_or_one (a j) with hj | hj
      · exact hj
      · exfalso
        rcases zmod2_eq_zero_or_one (b j) with hbj | hbj
        · exact h10 j hj hbj
        · exact hne (by rw [hj, hbj])
    have hbj : b j = 1 := by
      rcases zmod2_eq_zero_or_one (b j) with hj | hj
      · exact (hne (by rw [haj, hj])).elim
      · exact hj
    refine ⟨Pi.single i 1 + Pi.single j 1, Pi.single j 1, ?_, ?_, ?_, ?_⟩
    · rw [dotProduct_add, hsingle, hsingle, hai, haj]; decide
    · rw [dotProduct_add, hsingle, hsingle, hbi, hbj]; decide
    · rw [hsingle, haj]
    · rw [hsingle, hbj]

/-- **Homogeneous Rank-2 Multiplier Lemma (`mul_homog_rk2_isQuad_polarMat`):**
If `S(x) = (a ⬝ᵥ x) * (b ⬝ᵥ x)` (`a, b` linearly independent) and `P : BFun n` is ANY function
such that `P * S` is quadratic, then `polarMat (P * S) = 0 ∨ polarMat (P * S) = wedgeMat a b`! -/
theorem mul_homog_rk2_isQuad_polarMat {n : ℕ} {a b : Vec n} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (P : BFun n) (hQ : IsQuad (fun x => P x * ((a ⬝ᵥ x) * (b ⬝ᵥ x)))) :
    polarMat (fun x => P x * ((a ⬝ᵥ x) * (b ⬝ᵥ x))) = 0 ∨
    polarMat (fun x => P x * ((a ⬝ᵥ x) * (b ⬝ᵥ x))) = wedgeMat a b := by
  let Q : BFun n := fun x => P x * ((a ⬝ᵥ x) * (b ⬝ᵥ x))
  have hQ_zero_a : ∀ x : Vec n, a ⬝ᵥ x = 0 → Q x = 0 := fun x hx => by simp [Q, hx]
  have hQ_zero_b : ∀ x : Vec n, b ⬝ᵥ x = 0 → Q x = 0 := fun x hx => by simp [Q, hx]
  have hQ0 : Q 0 = 0 := by simp [Q]
  rcases exists_dual_pair_of_indep ha hb hab with ⟨v₁, v₂, hav1, hbv1, hav2, hbv2⟩
  have hker : ∀ u v : Vec n, a ⬝ᵥ u = 0 → b ⬝ᵥ u = 0 → polarForm Q u v = 0 := by
    intro u v hau hbu
    have hpf_a : ∀ w : Vec n, a ⬝ᵥ w = 0 → polarForm Q u w = 0 := by
      intro w haw
      unfold polarForm
      rw [hQ_zero_a (u + w) (by rw [dotProduct_add, hau, haw, add_zero]),
          hQ_zero_a u hau, hQ_zero_a w haw, hQ0]; simp
    have hpf_b : ∀ w : Vec n, b ⬝ᵥ w = 0 → polarForm Q u w = 0 := by
      intro w hbw
      unfold polarForm
      rw [hQ_zero_b (u + w) (by rw [dotProduct_add, hbu, hbw, add_zero]),
          hQ_zero_b u hbu, hQ_zero_b w hbw, hQ0]; simp
    have hvsplit : v = (v + (a ⬝ᵥ v) • v₁) + (a ⬝ᵥ v) • v₁ := by
      rw [add_assoc, vec_add_self, add_zero]
    rw [hvsplit, polarForm_add_right hQ]
    have ha1 : a ⬝ᵥ (v + (a ⬝ᵥ v) • v₁) = 0 := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hav1, mul_one, zmod2_add_self]
    have hb1 : b ⬝ᵥ ((a ⬝ᵥ v) • v₁) = 0 := by
      rw [dotProduct_smul, smul_eq_mul, hbv1, mul_zero]
    rw [hpf_a _ ha1, hpf_b _ hb1, add_zero]
  have hform : ∀ x y : Vec n,
      polarForm Q x y = polarForm Q v₁ v₂ * ((a ⬝ᵥ x) * (b ⬝ᵥ y) + (b ⬝ᵥ x) * (a ⬝ᵥ y)) := by
    intro x y
    let x₀ : Vec n := x + (a ⬝ᵥ x) • v₁ + (b ⬝ᵥ x) • v₂
    let y₀ : Vec n := y + (a ⬝ᵥ y) • v₁ + (b ⬝ᵥ y) • v₂
    have hax0 : a ⬝ᵥ x₀ = 0 := by
      simp only [x₀, dotProduct_add, dotProduct_smul, smul_eq_mul, hav1, hav2, mul_one, mul_zero, add_zero, zmod2_add_self]
    have hbx0 : b ⬝ᵥ x₀ = 0 := by
      simp only [x₀, dotProduct_add, dotProduct_smul, smul_eq_mul, hbv1, hbv2, mul_one, mul_zero, add_zero, zmod2_add_self]
    have hay0 : a ⬝ᵥ y₀ = 0 := by
      simp only [y₀, dotProduct_add, dotProduct_smul, smul_eq_mul, hav1, hav2, mul_one, mul_zero, add_zero, zmod2_add_self]
    have hby0 : b ⬝ᵥ y₀ = 0 := by
      simp only [y₀, dotProduct_add, dotProduct_smul, smul_eq_mul, hbv1, hbv2, mul_one, mul_zero, add_zero, zmod2_add_self]
    have hx : x = ((a ⬝ᵥ x) • v₁ + (b ⬝ᵥ x) • v₂) + x₀ := by
      ext i; simp only [x₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc x i = x i + 2 * (a ⬝ᵥ x * v₁ i + b ⬝ᵥ x * v₂ i) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    have hy : y = ((a ⬝ᵥ y) • v₁ + (b ⬝ᵥ y) • v₂) + y₀ := by
      ext i; simp only [y₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc y i = y i + 2 * (a ⬝ᵥ y * v₁ i + b ⬝ᵥ y * v₂ i) := by rw [h2, zero_mul, add_zero]
        _ = _ := by ring
    conv_lhs => rw [hx, hy]
    rw [polarForm_add_left hQ, hker x₀ _ hax0 hbx0, add_zero,
        polarForm_add_right hQ, polarForm_symm Q _ y₀, hker y₀ _ hay0 hby0, add_zero,
        polarForm_add_left hQ, polarForm_add_right hQ, polarForm_add_right hQ,
        polarForm_smul_left, polarForm_smul_left, polarForm_smul_left, polarForm_smul_left,
        polarForm_smul_right, polarForm_smul_right, polarForm_smul_right, polarForm_smul_right,
        polarForm_self, polarForm_self, polarForm_symm Q v₂ v₁]
    ring
  rcases zmod2_eq_zero_or_one (polarForm Q v₁ v₂) with hc | hc
  · left; ext i j
    change polarForm Q (Pi.single i 1) (Pi.single j 1) = 0
    rw [hform, hc, zero_mul]
  · right; ext i j
    change polarForm Q (Pi.single i 1) (Pi.single j 1) = a i * b j + b i * a j
    rw [hform, hc, one_mul]
    simp [dotProduct, Pi.single_apply]

/-- `T : Fin r → BFun n` has quadratic entries, linearly independent `polarMat`s, and every
nonzero combination with `quadRank ≤ 2` is a homogeneous rank-2 product `(a ⬝ᵥ x) * (b ⬝ᵥ x)`. -/
def IsHomogSpan {n r : ℕ} (T : Fin r → BFun n) : Prop :=
  (∀ t : Fin r, IsQuad (T t)) ∧
  (∀ v : Vec r, v ≠ 0 → polarMat (fun x => ∑ t : Fin r, v t * T t x) ≠ 0) ∧
  (∀ v : Vec r, v ≠ 0 → quadRank (fun x => ∑ t : Fin r, v t * T t x) ≤ 2 →
    ∃ a b : Vec n, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      (fun x => ∑ t : Fin r, v t * T t x) = fun x => (a ⬝ᵥ x) * (b ⬝ᵥ x))

/-- Base case `r = 2, k = 3` of `no_pure_x_gate_of_homog_z_coeffs`: if Gate 0 of a 3-AND circuit
for `F(x, z) = F₀ x + z₀ T₀ x + z₁ T₁ x` (`IsHomogSpan T`) does not depend on `z`, contradiction! -/
private theorem no_pure_x_gate_r2_k3 {n : ℕ} {F : BFun (n + 2)} (F₀ : BFun n) (T : Fin 2 → BFun n)
    (hlin : ∀ (x : Vec n) (z : Vec 2), F (Fin.append x z) = F₀ x + ∑ t : Fin 2, z t * T t x)
    (hT : IsHomogSpan T)
    (C : MCCircuit (n + 2) 1) (hC : C.computes (fun _ => F)) (hsz : C.mcSize = 3)
    (hg0_indep : ∀ (x : Vec n) (z : Vec 2),
      C.program.gateFun ⟨0, by omega⟩ (Fin.append x z) =
      C.program.gateFun ⟨0, by omega⟩ (Fin.append x 0)) : False := by
  rcases C with ⟨k, P, out⟩
  dsimp only at hC hsz hg0_indep
  subst hsz
  let t0 : Fin 3 := 0
  let t1 : Fin 3 := 1
  let t2 : Fin 3 := 2
  let g₀ : BFun n := fun x => P.gateFun t0 (Fin.append x 0)
  have hg₀_eq : ∀ (x : Vec n) (z : Vec 2), P.gateFun t0 (Fin.append x z) = g₀ x := hg0_indep
  have hg₀_quad : IsQuad g₀ := by
    have hq : IsQuad (P.gateFun t0) := by
      rw [P.gateFun_eq_mul t0]
      exact isQuad_mul_of_isAffine (wireSpan_zero_isAffine P _ (gateLhs_mem_wireSpan P t0))
        (wireSpan_zero_isAffine P _ (gateRhs_mem_wireSpan P t0))
    let ι : Vec n →ₗ[ZMod 2] Vec (n + 2) :=
      { toFun := fun x => Fin.append x 0
        map_add' := fun x y => by
          ext i; refine Fin.addCases (m := n) (n := 2) ?_ ?_ i
          · intro a; simp [Fin.append_left]
          · intro b; simp [Fin.append_right]
        map_smul' := fun c x => by
          ext i; refine Fin.addCases (m := n) (n := 2) ?_ ?_ i
          · intro a; simp [Fin.append_left]
          · intro b; simp [Fin.append_right] }
    simpa [g₀, ι] using isQuad_comp_affine 0 ι hq
  have hg₀_rk : quadRank g₀ ≤ 2 := by
    have hrk : quadRank (P.gateFun t0) ≤ 2 := by
      rw [P.gateFun_eq_mul t0]
      exact quadRank_aff_mul_le_two (wireSpan_zero_isAffine P _ (gateLhs_mem_wireSpan P t0))
        (wireSpan_zero_isAffine P _ (gateRhs_mem_wireSpan P t0))
    let ι : Vec n →ₗ[ZMod 2] Vec (n + 2) :=
      { toFun := fun x => Fin.append x 0
        map_add' := fun x y => by
          ext i; refine Fin.addCases (m := n) (n := 2) ?_ ?_ i
          · intro a; simp [Fin.append_left]
          · intro b; simp [Fin.append_right]
        map_smul' := fun c x => by
          ext i; refine Fin.addCases (m := n) (n := 2) ?_ ?_ i
          · intro a; simp [Fin.append_left]
          · intro b; simp [Fin.append_right] }
    have hq : IsQuad (P.gateFun t0) := by
      rw [P.gateFun_eq_mul t0]
      exact isQuad_mul_of_isAffine (wireSpan_zero_isAffine P _ (gateLhs_mem_wireSpan P t0))
        (wireSpan_zero_isAffine P _ (gateRhs_mem_wireSpan P t0))
    have hpm : polarMat g₀ = (linMat ι)ᵀ * polarMat (P.gateFun t0) * linMat ι := by
      simpa [g₀, ι] using polarMat_comp_affine 0 ι hq
    rw [quadRank, hpm]
    exact le_trans (Matrix.rank_mul_le_left _ _) (le_trans (Matrix.rank_mul_le_right _ _) hrk)
  -- Helper: any function in span(1, x, g₀) has `IsQuad` and `polarMat ∈ {0, polarMat g₀}`!
  let InSpan0 : BFun n → Prop := fun H => ∃ (a : BFun n) (c : ZMod 2), IsAffine a ∧ H = a + c • g₀
  have hSpan0_quad : ∀ H, InSpan0 H → IsQuad H := by
    rintro H ⟨a, c, ha, rfl⟩; exact isQuad_add (isQuad_of_isAffine ha) (isQuad_smul c hg₀_quad)
  have hSpan0_rk : ∀ H, InSpan0 H → quadRank H ≤ 2 := by
    rintro H ⟨a, c, ha, rfl⟩
    rw [add_comm, quadRank_add_affine _ _ ha]
    exact le_trans (quadRank_smul_le c g₀) hg₀_rk
  have hSpan0_pol : ∀ H, InSpan0 H → polarMat H = 0 ∨ polarMat H = polarMat g₀ := by
    rintro H ⟨a, c, ha, rfl⟩
    have ha0 : polarMat a = 0 := ((isAffine_iff_isQuad_polarMat_zero a).mp ha).2
    rw [polarMat_add, ha0, zero_add, polarMat_smul]
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · left; simp
    · right; simp
  have hSpan0_add : ∀ H₁ H₂, InSpan0 H₁ → InSpan0 H₂ → InSpan0 (H₁ + H₂) := by
    rintro _ _ ⟨a1, c1, ha1, rfl⟩ ⟨a2, c2, ha2, rfl⟩
    refine ⟨a1 + a2, c1 + c2, isAffine_add ha1 ha2, ?_⟩
    ext x; simp [add_smul]; ring
  have hSpan0_smul : ∀ (d : ZMod 2) H, InSpan0 H → InSpan0 (d • H) := by
    rintro d _ ⟨a, c, ha, rfl⟩
    refine ⟨d • a, d * c, isAffine_smul d ha, ?_⟩
    ext x; simp [mul_smul]; ring
  have hSpan0_const : ∀ d : ZMod 2, InSpan0 (fun _ => d) := fun d =>
    ⟨fun _ => d, 0, isAffine_const d, by ext x; simp⟩
  -- Decompose any MCAffine on `(n + 2) + 1` (inputs + g₀) as `H x + u ⬝ᵥ z` with `InSpan0 H`!
  have hdecomp1 : ∀ (L : MCAffine ((n + 2) + 1)),
      ∃ (H : BFun n) (u : Vec 2), InSpan0 H ∧
        ∀ (x : Vec n) (z : Vec 2),
          L.const + (∑ i : Fin (n + 2), L.mask (Fin.castAdd 1 i) * Fin.append x z i) +
            L.mask (Fin.natAdd (n + 2) 0) * P.allWires (Fin.append x z) (Fin.natAdd (n + 2) t0) =
          H x + u ⬝ᵥ z := by
    intro L
    let a : BFun n := fun x => L.const + ∑ i : Fin n, L.mask (Fin.castAdd 1 (Fin.castAdd 2 i)) * x i
    have ha : IsAffine a := ⟨L.const, fun i => L.mask (Fin.castAdd 1 (Fin.castAdd 2 i)), fun x => rfl⟩
    let c : ZMod 2 := L.mask (Fin.natAdd (n + 2) 0)
    let u : Vec 2 := fun s => L.mask (Fin.castAdd 1 (Fin.natAdd n s))
    refine ⟨a + c • g₀, u, ⟨a, c, ha, rfl⟩, fun x z => ?_⟩
    rw [Fin.sum_univ_add (a := n) (b := 2)]
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, c, u, dotProduct]
    change _ + _ + L.mask (Fin.natAdd (n + 2) 0) * P.gateFun t0 (Fin.append x z) = _
    rw [hg₀_eq x z]; ring
  -- Extract Gate 1: `g₁(x, z) = (A₁ x + u₁ ⬝ᵥ z) * (B₁ x + v₁ ⬝ᵥ z)` with `InSpan0 A₁, InSpan0 B₁`!
  rcases hdecomp1 (P.gateLhsAff t1) with ⟨A₁, u₁, hA₁, hL1⟩
  rcases hdecomp1 (P.gateRhsAff t1) with ⟨B₁, v₁, hB₁, hR1⟩
  have hg1_eq : ∀ (x : Vec n) (z : Vec 2),
      P.gateFun t1 (Fin.append x z) = (A₁ x + u₁ ⬝ᵥ z) * (B₁ x + v₁ ⬝ᵥ z) := by
    intro x z
    rw [P.gateFun_eq_mul t1, Pi.mul_apply, P.gateLhs_eq_aff t1, P.gateRhs_eq_aff t1]
    have hs1 : ∀ (L : MCAffine ((n + 2) + 1)),
        (∑ j : Fin 1, L.mask (Fin.natAdd (n + 2) j) *
          P.allWires (Fin.append x z) (Fin.natAdd (n + 2) ⟨j.val, by omega⟩)) =
        L.mask (Fin.natAdd (n + 2) 0) * P.allWires (Fin.append x z) (Fin.natAdd (n + 2) t0) := by
      intro L; rw [Fin.sum_univ_one]; rfl
    change ((P.gateLhsAff t1).const + (∑ i, (P.gateLhsAff t1).mask (Fin.castAdd 1 i) * Fin.append x z i) +
      (∑ j : Fin 1, (P.gateLhsAff t1).mask (Fin.natAdd (n + 2) j) *
        P.allWires (Fin.append x z) (Fin.natAdd (n + 2) ⟨j.val, by omega⟩))) *
      ((P.gateRhsAff t1).const + (∑ i, (P.gateRhsAff t1).mask (Fin.castAdd 1 i) * Fin.append x z i) +
      (∑ j : Fin 1, (P.gateRhsAff t1).mask (Fin.natAdd (n + 2) j) *
        P.allWires (Fin.append x z) (Fin.natAdd (n + 2) ⟨j.val, by omega⟩))) = _
    rw [hs1, hs1, hL1 x z, hR1 x z]
  -- Decompose any MCAffine on `(n + 2) + 2` (inputs + g₀ + g₁) as `H x + w ⬝ᵥ z + r * g₁(x, z)`!
  have hdecomp2 : ∀ (L : MCAffine ((n + 2) + 2)),
      ∃ (H : BFun n) (w : Vec 2) (r : ZMod 2), InSpan0 H ∧
        ∀ (x : Vec n) (z : Vec 2),
          L.const + (∑ i : Fin (n + 2), L.mask (Fin.castAdd 2 i) * Fin.append x z i) +
            (∑ j : Fin 2, L.mask (Fin.natAdd (n + 2) j) *
              P.allWires (Fin.append x z) (Fin.natAdd (n + 2) ⟨j.val, by omega⟩)) =
          H x + w ⬝ᵥ z + r * P.gateFun t1 (Fin.append x z) := by
    intro L
    let a : BFun n := fun x => L.const + ∑ i : Fin n, L.mask (Fin.castAdd 2 (Fin.castAdd 2 i)) * x i
    have ha : IsAffine a := ⟨L.const, fun i => L.mask (Fin.castAdd 2 (Fin.castAdd 2 i)), fun x => rfl⟩
    let c : ZMod 2 := L.mask (Fin.natAdd (n + 2) 0)
    let r : ZMod 2 := L.mask (Fin.natAdd (n + 2) 1)
    let w : Vec 2 := fun s => L.mask (Fin.castAdd 2 (Fin.natAdd n s))
    refine ⟨a + c • g₀, w, r, ⟨a, c, ha, rfl⟩, fun x z => ?_⟩
    rw [Fin.sum_univ_add (a := n) (b := 2), Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, c, r, w, dotProduct, Fin.sum_univ_two]
    have h0' : P.allWires (Fin.append x z) (Fin.natAdd (n + 2) ⟨(0 : Fin 2).val, by omega⟩) = g₀ x := hg₀_eq x z
    have h1' : P.allWires (Fin.append x z) (Fin.natAdd (n + 2) ⟨(1 : Fin 2).val, by omega⟩) = P.gateFun t1 (Fin.append x z) := rfl
    rw [h0', h1']; ring
  rcases hdecomp2 (P.gateLhsAff t2) with ⟨L₂0, p, r₁, hL₂0, hL2⟩
  rcases hdecomp2 (P.gateRhsAff t2) with ⟨R₂0, q, s₁, hR₂0, hR2⟩
  have hg2_eq : ∀ (x : Vec n) (z : Vec 2),
      P.gateFun t2 (Fin.append x z) =
        (L₂0 x + p ⬝ᵥ z + r₁ * P.gateFun t1 (Fin.append x z)) *
        (R₂0 x + q ⬝ᵥ z + s₁ * P.gateFun t1 (Fin.append x z)) := by
    intro x z
    rw [P.gateFun_eq_mul t2, Pi.mul_apply, P.gateLhs_eq_aff t2, P.gateRhs_eq_aff t2]
    exact congrArg₂ (· * ·) (hL2 x z) (hR2 x z)
  -- Decompose output `F(x, z) = M₀ x + α ⬝ᵥ z + β₁ * g₁(x, z) + δ * g₂(x, z)`!
  obtain ⟨M₀, α, β₁, δ, hM₀, hF_eq⟩ :
      ∃ (M₀ : BFun n) (α : Vec 2) (β₁ δ : ZMod 2), InSpan0 M₀ ∧
        ∀ (x : Vec n) (z : Vec 2),
          F (Fin.append x z) = M₀ x + α ⬝ᵥ z + β₁ * P.gateFun t1 (Fin.append x z) +
            δ * P.gateFun t2 (Fin.append x z) := by
    let O := out 0
    let a : BFun n := fun x => O.const + ∑ i : Fin n, O.mask (Fin.castAdd 3 (Fin.castAdd 2 i)) * x i
    have ha : IsAffine a := ⟨O.const, fun i => O.mask (Fin.castAdd 3 (Fin.castAdd 2 i)), fun x => rfl⟩
    let c0 : ZMod 2 := O.mask (Fin.natAdd (n + 2) t0)
    let β₁ : ZMod 2 := O.mask (Fin.natAdd (n + 2) t1)
    let δ : ZMod 2 := O.mask (Fin.natAdd (n + 2) t2)
    let α : Vec 2 := fun s => O.mask (Fin.castAdd 3 (Fin.natAdd n s))
    refine ⟨a + c0 • g₀, α, β₁, δ, ⟨a, c0, ha, rfl⟩, fun x z => ?_⟩
    have hC0 : (⟨3, P, out⟩ : MCCircuit (n + 2) 1).eval (Fin.append x z) 0 = F (Fin.append x z) :=
      hC (Fin.append x z) 0
    rw [← hC0]
    simp only [MCCircuit.eval, MCAffine.eval]
    rw [Fin.sum_univ_add (a := n + 2) (b := 3), Fin.sum_univ_add (a := n) (b := 2), Fin.sum_univ_three]
    have hin1 : ∀ i : Fin n, P.allWires (Fin.append x z) (Fin.castAdd 3 (Fin.castAdd 2 i)) = x i :=
      fun i => by rw [P.allWires_castAdd, Fin.append_left]
    have hin2 : ∀ s : Fin 2, P.allWires (Fin.append x z) (Fin.castAdd 3 (Fin.natAdd n s)) = z s :=
      fun s => by rw [P.allWires_castAdd, Fin.append_right]
    simp_rw [hin1, hin2]
    change _ + (_ + _ + (O.mask (Fin.natAdd (n + 2) t0) * P.gateFun t0 (Fin.append x z) +
      O.mask (Fin.natAdd (n + 2) t1) * P.gateFun t1 (Fin.append x z) +
      O.mask (Fin.natAdd (n + 2) t2) * P.gateFun t2 (Fin.append x z))) = _
    rw [hg₀_eq x z]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, c0, β₁, δ, α, dotProduct]; ring
  -- Now split into 3 cases on `(u₁, v₁)`!
  by_cases huv0 : u₁ = 0 ∧ v₁ = 0
  · -- Case A: Gate 1 is ALSO z-independent! Only Gate 2 depends on z!
    rcases huv0 with ⟨hu1, hv1⟩
    have hg1_z : ∀ (x : Vec n) (z : Vec 2), P.gateFun t1 (Fin.append x z) = A₁ x * B₁ x := by
      intro x z; rw [hg1_eq, hu1, hv1]; simp
    -- D_{e₀} D_{e₁} F = 0 forces `δ * (p 0 * q 1 + p 1 * q 0) = 0`, so `(p, q)` linearly dependent!
    have hd01 : ∀ x : Vec n, δ * (p 0 * q 1 + p 1 * q 0) = 0 := by
      intro x
      have h00 := hlin x ![0, 0]
      have h10 := hlin x ![1, 0]
      have h01 := hlin x ![0, 1]
      have h11 := hlin x ![1, 1]
      have hsumF : F (Fin.append x ![0, 0]) + F (Fin.append x ![1, 0]) +
          F (Fin.append x ![0, 1]) + F (Fin.append x ![1, 1]) = 0 := by
        rw [h00, h10, h01, h11]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc _ = 2 * (2 * F₀ x + T 0 x + T 1 x) := by ring
          _ = 0 := by rw [h2, zero_mul]
      rw [hF_eq, hF_eq, hF_eq, hF_eq, hg2_eq, hg2_eq, hg2_eq, hg2_eq] at hsumF
      simp only [hg1_z, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, mul_one, add_zero, zero_add] at hsumF
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc δ * (p 0 * q 1 + p 1 * q 0)
          = _ + 2 * (2 * M₀ x + α 0 + α 1 + 2 * (β₁ * (A₁ x * B₁ x)) +
              δ * (2 * (L₂0 x + r₁ * (A₁ x * B₁ x)) * (R₂0 x + s₁ * (A₁ x * B₁ x)) +
                (L₂0 x + r₁ * (A₁ x * B₁ x)) * (q 0 + q 1) +
                (R₂0 x + s₁ * (A₁ x * B₁ x)) * (p 0 + p 1) + p 0 * q 0 + p 1 * q 1)) := by
            rw [h2, zero_mul, add_zero]
        _ = 0 := by rw [← hsumF]; ring
    have hdet0 : δ * (p 0 * q 1 + p 1 * q 0) = 0 := hd01 0
    -- Compute T 0 and T 1:
    have hT_eq : ∀ (s : Fin 2) (x : Vec n),
        T s x = α s + δ * (p s * (R₂0 x + s₁ * (A₁ x * B₁ x)) +
          q s * (L₂0 x + r₁ * (A₁ x * B₁ x)) + p s * q s) := by
      intro s x
      have h1 := hlin x (Pi.single s 1)
      have h0 := hlin x 0
      have hdiff : F (Fin.append x (Pi.single s 1)) + F (Fin.append x 0) = T s x := by
        rw [h1, h0]
        simp only [Fin.sum_univ_two, Pi.zero_apply, zero_mul, add_zero]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        fin_cases s
        · simp only [Fin.zero_eta, Fin.isValue, Pi.single_eq_same, one_mul,
            Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_mul, add_zero]
          calc F₀ x + T 0 x + F₀ x = T 0 x + 2 * F₀ x := by ring
            _ = T 0 x := by rw [h2, zero_mul, add_zero]
        · simp only [Fin.mk_one, Fin.isValue, Pi.single_eq_same, one_mul,
            Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), zero_mul, zero_add]
          calc F₀ x + T 1 x + F₀ x = T 1 x + 2 * F₀ x := by ring
            _ = T 1 x := by rw [h2, zero_mul, add_zero]
      rw [← hdiff, hF_eq, hF_eq, hg2_eq, hg2_eq]
      simp only [hg1_z, dotProduct, Fin.sum_univ_two, Pi.zero_apply, mul_zero, add_zero]
      have hps : p 0 * (Pi.single s (1 : ZMod 2) : Vec 2) 0 + p 1 * (Pi.single s (1 : ZMod 2) : Vec 2) 1 = p s := by
        fin_cases s <;> simp
      have hqs : q 0 * (Pi.single s (1 : ZMod 2) : Vec 2) 0 + q 1 * (Pi.single s (1 : ZMod 2) : Vec 2) 1 = q s := by
        fin_cases s <;> simp
      have has : α 0 * (Pi.single s (1 : ZMod 2) : Vec 2) 0 + α 1 * (Pi.single s (1 : ZMod 2) : Vec 2) 1 = α s := by
        fin_cases s <;> simp
      rw [hps, hqs, has]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc _ = α s + δ * (p s * (R₂0 x + s₁ * (A₁ x * B₁ x)) +
              q s * (L₂0 x + r₁ * (A₁ x * B₁ x)) + p s * q s) +
              2 * (M₀ x + β₁ * (A₁ x * B₁ x) +
                δ * ((L₂0 x + r₁ * (A₁ x * B₁ x)) * (R₂0 x + s₁ * (A₁ x * B₁ x)))) := by ring
        _ = _ := by rw [h2, zero_mul, add_zero]
    -- Since δ * (p 0 * q 1 + p 1 * q 0) = 0, ∃ v ≠ 0 with `v 0 * (δ * p 0) + v 1 * (δ * p 1) = 0` AND `q`!
    have hex_v : ∃ v : Vec 2, v ≠ 0 ∧
        δ * (v 0 * p 0 + v 1 * p 1) = 0 ∧ δ * (v 0 * q 0 + v 1 * q 1) = 0 := by
      have hp0 := zmod2_eq_zero_or_one (p 0); have hp1 := zmod2_eq_zero_or_one (p 1)
      have hq0 := zmod2_eq_zero_or_one (q 0); have hq1 := zmod2_eq_zero_or_one (q 1)
      have hd := zmod2_eq_zero_or_one δ
      rcases hd with rfl | rfl
      · exact ⟨![1, 0], by decide, by simp, by simp⟩
      · rcases hp0 with hp0 | hp0 <;> rcases hp1 with hp1 | hp1 <;>
        rcases hq0 with hq0 | hq0 <;> rcases hq1 with hq1 | hq1
        all_goals
          try (rw [hp0, hp1, hq0, hq1] at hdet0; exfalso; revert hdet0; decide)
        · exact ⟨![1, 0], by decide, by simp [hp0, hp1], by simp [hq0, hq1]⟩
        · exact ⟨![1, 0], by decide, by simp [hp0, hp1], by simp [hq0, hq1]⟩
        · exact ⟨![0, 1], by decide, by simp [hp0, hp1], by simp [hq0, hq1]⟩
        · exact ⟨![1, 1], by decide, by simp [hp0, hp1], by simp [hq0, hq1]; decide⟩
        · exact ⟨![1, 0], by decide, by simp [hp0, hp1], by simp [hq0, hq1]⟩
        · exact ⟨![1, 0], by decide, by simp [hp0, hp1], by simp [hq0, hq1]⟩
        · exact ⟨![0, 1], by decide, by simp [hp0, hp1], by simp [hq0, hq1]⟩
        · exact ⟨![0, 1], by decide, by simp [hp0, hp1], by simp [hq0, hq1]⟩
        · exact ⟨![1, 1], by decide, by simp [hp0, hp1]; decide, by simp [hq0, hq1]⟩
        · exact ⟨![1, 1], by decide, by simp [hp0, hp1]; decide, by simp [hq0, hq1]; decide⟩
    rcases hex_v with ⟨v, hvne, hvp, hvq⟩
    apply hT.2.1 v hvne
    have hconst : (fun x => ∑ t : Fin 2, v t * T t x) =
        fun _ => v 0 * (α 0 + δ * (p 0 * q 0)) + v 1 * (α 1 + δ * (p 1 * q 1)) := by
      ext x; rw [Fin.sum_univ_two, hT_eq 0 x, hT_eq 1 x]
      calc v 0 * (α 0 + δ * (p 0 * (R₂0 x + s₁ * (A₁ x * B₁ x)) +
              q 0 * (L₂0 x + r₁ * (A₁ x * B₁ x)) + p 0 * q 0)) +
            v 1 * (α 1 + δ * (p 1 * (R₂0 x + s₁ * (A₁ x * B₁ x)) +
              q 1 * (L₂0 x + r₁ * (A₁ x * B₁ x)) + p 1 * q 1))
          = (v 0 * (α 0 + δ * (p 0 * q 0)) + v 1 * (α 1 + δ * (p 1 * q 1))) +
            (δ * (v 0 * p 0 + v 1 * p 1)) * (R₂0 x + s₁ * (A₁ x * B₁ x)) +
            (δ * (v 0 * q 0 + v 1 * q 1)) * (L₂0 x + r₁ * (A₁ x * B₁ x)) := by ring
        _ = _ := by rw [hvp, hvq]; ring
    rw [hconst]
    exact ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const _)).2
  · -- Gate 1 depends on `z` (`u₁ ≠ 0 ∨ v₁ ≠ 0`)!
    by_cases hind : u₁ ≠ 0 ∧ v₁ ≠ 0 ∧ u₁ ≠ v₁
    · -- Case B: `u₁, v₁` linearly independent in `Vec 2`!
      rcases hind with ⟨hu1ne, hv1ne, huvne⟩
      rcases exists_dual_pair_of_indep hu1ne hv1ne huvne with ⟨b₀, b₁, hub0, hvb0, hub1, hvb1⟩
      -- S₀ = ∑ b₀ t * T t, S₁ = ∑ b₁ t * T t!
      let S₀ : BFun n := fun x => ∑ t : Fin 2, b₀ t * T t x
      let S₁ : BFun n := fun x => ∑ t : Fin 2, b₁ t * T t x
      have hFb : ∀ (x : Vec n) (w0 w1 : ZMod 2),
          F (Fin.append x (w0 • b₀ + w1 • b₁)) = F₀ x + w0 * S₀ x + w1 * S₁ x := by
        intro x w0 w1; rw [hlin]
        simp only [S₀, S₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
      have hg1_b : ∀ (x : Vec n) (w0 w1 : ZMod 2),
          P.gateFun t1 (Fin.append x (w0 • b₀ + w1 • b₁)) = (A₁ x + w0) * (B₁ x + w1) := by
        intro x w0 w1
        rw [hg1_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul]
        simp [smul_eq_mul, hub0, hub1, hvb0, hvb1]
      -- Setting `w0 = A₁ x` kills `g₁` and puts `S₁ ∈ InSpan0`!
      have hS1_in : InSpan0 S₁ := by
        have hS1_eq : S₁ = (fun _ => α ⬝ᵥ b₁ + δ * ((p ⬝ᵥ b₁) * (q ⬝ᵥ b₁))) +
            (δ * (p ⬝ᵥ b₁)) • (R₂0 + (q ⬝ᵥ b₀) • A₁) +
            (δ * (q ⬝ᵥ b₁)) • (L₂0 + (p ⬝ᵥ b₀) • A₁) := by
          ext x
          have h1 := hFb x (A₁ x) 1; have h0 := hFb x (A₁ x) 0
          have hd : F (Fin.append x (A₁ x • b₀ + (1 : ZMod 2) • b₁)) +
              F (Fin.append x (A₁ x • b₀ + (0 : ZMod 2) • b₁)) = S₁ x := by
            rw [h1, h0]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc _ = S₁ x + 2 * (F₀ x + A₁ x * S₀ x) := by ring
              _ = _ := by rw [h2, zero_mul, add_zero]
          rw [← hd, hF_eq, hF_eq, hg2_eq, hg2_eq, hg1_b, hg1_b]
          have hkill : A₁ x + A₁ x = 0 := zmod2_add_self _
          simp only [hkill, zero_mul, mul_zero, add_zero, dotProduct_add, dotProduct_smul,
            smul_eq_mul, one_mul, Pi.add_apply, Pi.smul_apply]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc _ = α ⬝ᵥ b₁ + δ * (p ⬝ᵥ b₁ * (q ⬝ᵥ b₁)) +
              δ * (p ⬝ᵥ b₁) * (R₂0 x + q ⬝ᵥ b₀ * A₁ x) +
              δ * (q ⬝ᵥ b₁) * (L₂0 x + p ⬝ᵥ b₀ * A₁ x) +
              2 * (M₀ x + A₁ x * (α ⬝ᵥ b₀) +
                δ * ((L₂0 x + A₁ x * (p ⬝ᵥ b₀)) * (R₂0 x + A₁ x * (q ⬝ᵥ b₀)))) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        rw [hS1_eq]
        exact hSpan0_add _ _ (hSpan0_add _ _ (hSpan0_const _)
          (hSpan0_smul _ _ (hSpan0_add _ _ hR₂0 (hSpan0_smul _ _ hA₁))))
          (hSpan0_smul _ _ (hSpan0_add _ _ hL₂0 (hSpan0_smul _ _ hA₁)))
      -- Symmetrically, setting `w1 = B₁ x` kills `g₁` and puts `S₀ ∈ InSpan0`!
      have hS0_in : InSpan0 S₀ := by
        have hS0_eq : S₀ = (fun _ => α ⬝ᵥ b₀ + δ * ((p ⬝ᵥ b₀) * (q ⬝ᵥ b₀))) +
            (δ * (p ⬝ᵥ b₀)) • (R₂0 + (q ⬝ᵥ b₁) • B₁) +
            (δ * (q ⬝ᵥ b₀)) • (L₂0 + (p ⬝ᵥ b₁) • B₁) := by
          ext x
          have h1 := hFb x 1 (B₁ x); have h0 := hFb x 0 (B₁ x)
          have hd : F (Fin.append x ((1 : ZMod 2) • b₀ + B₁ x • b₁)) +
              F (Fin.append x ((0 : ZMod 2) • b₀ + B₁ x • b₁)) = S₀ x := by
            rw [h1, h0]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc _ = S₀ x + 2 * (F₀ x + B₁ x * S₁ x) := by ring
              _ = _ := by rw [h2, zero_mul, add_zero]
          rw [← hd, hF_eq, hF_eq, hg2_eq, hg2_eq, hg1_b, hg1_b]
          have hkill : B₁ x + B₁ x = 0 := zmod2_add_self _
          simp only [hkill, mul_zero, add_zero, dotProduct_add, dotProduct_smul,
            smul_eq_mul, one_mul, zero_mul, zero_add, Pi.add_apply, Pi.smul_apply]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc _ = α ⬝ᵥ b₀ + δ * (p ⬝ᵥ b₀ * (q ⬝ᵥ b₀)) +
              δ * (p ⬝ᵥ b₀) * (R₂0 x + q ⬝ᵥ b₁ * B₁ x) +
              δ * (q ⬝ᵥ b₀) * (L₂0 x + p ⬝ᵥ b₁ * B₁ x) +
              2 * (M₀ x + B₁ x * (α ⬝ᵥ b₁) +
                δ * ((L₂0 x + B₁ x * (p ⬝ᵥ b₁)) * (R₂0 x + B₁ x * (q ⬝ᵥ b₁)))) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        rw [hS0_eq]
        exact hSpan0_add _ _ (hSpan0_add _ _ (hSpan0_const _)
          (hSpan0_smul _ _ (hSpan0_add _ _ hR₂0 (hSpan0_smul _ _ hB₁))))
          (hSpan0_smul _ _ (hSpan0_add _ _ hL₂0 (hSpan0_smul _ _ hB₁)))
      have hb0ne : b₀ ≠ 0 := by intro h; rw [h, dotProduct_zero] at hub0; exact zero_ne_one hub0
      have hb1ne : b₁ ≠ 0 := by intro h; rw [h, dotProduct_zero] at hvb1; exact zero_ne_one hvb1
      have hb01ne : b₀ + b₁ ≠ 0 := by
        intro h
        have := congr_arg (fun w => u₁ ⬝ᵥ w) h
        rw [dotProduct_add, hub0, hub1, add_zero, dotProduct_zero] at this
        exact one_ne_zero this
      have hP0 : polarMat S₀ = polarMat g₀ :=
        (hSpan0_pol S₀ hS0_in).resolve_left (hT.2.1 b₀ hb0ne)
      have hP1 : polarMat S₁ = polarMat g₀ :=
        (hSpan0_pol S₁ hS1_in).resolve_left (hT.2.1 b₁ hb1ne)
      apply hT.2.1 (b₀ + b₁) hb01ne
      have hsum : (fun x => ∑ t : Fin 2, (b₀ + b₁) t * T t x) = S₀ + S₁ := by
        ext x; simp only [S₀, S₁, Pi.add_apply, Fin.sum_univ_two]; ring
      rw [hsum, polarMat_add, hP0, hP1]
      ext i j; exact zmod2_add_self _
    · -- Case C: `u₁, v₁` linearly dependent and not both zero!
      -- Normalize so `g₁(x, z) = (A₁' x + u ⬝ᵥ z) * (B₁' x + v₀ * (u ⬝ᵥ z))` with `u ≠ 0`!
      obtain ⟨A₁', B₁', u, v₀, hA₁', hB₁', hune, hg1_norm⟩ :
          ∃ (A₁' B₁' : BFun n) (u : Vec 2) (v₀ : ZMod 2),
            InSpan0 A₁' ∧ InSpan0 B₁' ∧ u ≠ 0 ∧
            ∀ (x : Vec n) (z : Vec 2),
              P.gateFun t1 (Fin.append x z) = (A₁' x + u ⬝ᵥ z) * (B₁' x + v₀ * (u ⬝ᵥ z)) := by
        by_cases hu0 : u₁ = 0
        · have hvne : v₁ ≠ 0 := fun h => huv0 ⟨hu0, h⟩
          refine ⟨B₁, A₁, v₁, 0, hB₁, hA₁, hvne, fun x z => ?_⟩
          rw [hg1_eq, hu0]; simp [mul_comm]
        · by_cases hv0 : v₁ = 0
          · refine ⟨A₁, B₁, u₁, 0, hA₁, hB₁, hu0, fun x z => ?_⟩
            rw [hg1_eq, hv0]; simp
          · have heq : v₁ = u₁ := by
              by_contra hne; exact hind ⟨hu0, hv0, Ne.symm hne⟩
            refine ⟨A₁, B₁, u₁, 1, hA₁, hB₁, hu0, fun x z => ?_⟩
            rw [hg1_eq, heq, one_mul]
      -- Pick a basis `(b₀, b₁)` of `Vec 2` with `u ⬝ᵥ b₀ = 1, u ⬝ᵥ b₁ = 0`, `b₀ ≠ 0, b₁ ≠ 0, b₀ + b₁ ≠ 0`!
      obtain ⟨b₀, b₁, hub0, hub1, hb0ne, hb1ne, hb01ne⟩ :
          ∃ b₀ b₁ : Vec 2, u ⬝ᵥ b₀ = 1 ∧ u ⬝ᵥ b₁ = 0 ∧ b₀ ≠ 0 ∧ b₁ ≠ 0 ∧ b₀ + b₁ ≠ 0 := by
        have h0 := zmod2_eq_zero_or_one (u 0); have h1 := zmod2_eq_zero_or_one (u 1)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exfalso; apply hune; ext i; fin_cases i <;> assumption
        · refine ⟨![0, 1], ![1, 0], ?_, ?_, by decide, by decide, by decide⟩ <;>
            simp [dotProduct, Fin.sum_univ_two, h0, h1]
        · refine ⟨![1, 0], ![0, 1], ?_, ?_, by decide, by decide, by decide⟩ <;>
            simp [dotProduct, Fin.sum_univ_two, h0, h1]
        · refine ⟨![1, 0], ![1, 1], ?_, ?_, by decide, by decide, by decide⟩
          · simp [dotProduct, Fin.sum_univ_two, h0, h1]
          · simp [dotProduct, Fin.sum_univ_two, h0, h1]; decide
      let S₀ : BFun n := fun x => ∑ t : Fin 2, b₀ t * T t x
      let S₁ : BFun n := fun x => ∑ t : Fin 2, b₁ t * T t x
      have hFb : ∀ (x : Vec n) (w0 w1 : ZMod 2),
          F (Fin.append x (w0 • b₀ + w1 • b₁)) = F₀ x + w0 * S₀ x + w1 * S₁ x := by
        intro x w0 w1; rw [hlin]
        simp only [S₀, S₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
      -- Expand `g₁(x, w0 • b₀ + w1 • b₁) = g₁0 x + w0 * K x` where `K ∈ InSpan0`!
      let g₁0 : BFun n := fun x => A₁' x * B₁' x
      let K : BFun n := B₁' + v₀ • A₁' + fun _ => v₀
      have hK_in : InSpan0 K :=
        hSpan0_add _ _ (hSpan0_add _ _ hB₁' (hSpan0_smul v₀ _ hA₁')) (hSpan0_const v₀)
      have hg1_b : ∀ (x : Vec n) (w0 w1 : ZMod 2),
          P.gateFun t1 (Fin.append x (w0 • b₀ + w1 • b₁)) = g₁0 x + w0 * K x := by
        intro x w0 w1
        rw [hg1_norm, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hub0, hub1, mul_one, mul_zero, add_zero]
        simp only [g₁0, K, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hsq : w0 * w0 = w0 := zmod2_mul_self w0
        calc (A₁' x + w0) * (B₁' x + v₀ * w0)
            = A₁' x * B₁' x + w0 * (B₁' x + v₀ * A₁' x) + v₀ * (w0 * w0) := by ring
          _ = A₁' x * B₁' x + w0 * (B₁' x + v₀ * A₁' x + v₀) := by rw [hsq]; ring
      -- Step 1: Setting `w0 = A₁' x` kills `g₁` and puts `S₁ ∈ InSpan0`!
      have hS1_in : InSpan0 S₁ := by
        have hkill_g1 : ∀ (x : Vec n) (w1 : ZMod 2),
            P.gateFun t1 (Fin.append x (A₁' x • b₀ + w1 • b₁)) = 0 := by
          intro x w1
          rw [hg1_norm, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            hub0, hub1, mul_one, mul_zero, add_zero, zmod2_add_self, zero_mul]
        have hS1_eq : S₁ = (fun _ => α ⬝ᵥ b₁ + δ * ((p ⬝ᵥ b₁) * (q ⬝ᵥ b₁))) +
            (δ * (p ⬝ᵥ b₁)) • (R₂0 + (q ⬝ᵥ b₀) • A₁') +
            (δ * (q ⬝ᵥ b₁)) • (L₂0 + (p ⬝ᵥ b₀) • A₁') := by
          ext x
          have h1 := hFb x (A₁' x) 1; have h0 := hFb x (A₁' x) 0
          have hd : F (Fin.append x (A₁' x • b₀ + (1 : ZMod 2) • b₁)) +
              F (Fin.append x (A₁' x • b₀ + (0 : ZMod 2) • b₁)) = S₁ x := by
            rw [h1, h0]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc _ = S₁ x + 2 * (F₀ x + A₁' x * S₀ x) := by ring
              _ = _ := by rw [h2, zero_mul, add_zero]
          rw [← hd, hF_eq, hF_eq, hg2_eq, hg2_eq, hkill_g1, hkill_g1]
          simp only [mul_zero, add_zero, dotProduct_add, dotProduct_smul,
            smul_eq_mul, one_mul, zero_mul, Pi.add_apply, Pi.smul_apply]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc _ = α ⬝ᵥ b₁ + δ * (p ⬝ᵥ b₁ * (q ⬝ᵥ b₁)) +
              δ * (p ⬝ᵥ b₁) * (R₂0 x + q ⬝ᵥ b₀ * A₁' x) +
              δ * (q ⬝ᵥ b₁) * (L₂0 x + p ⬝ᵥ b₀ * A₁' x) +
              2 * (M₀ x + A₁' x * (α ⬝ᵥ b₀) +
                δ * ((L₂0 x + A₁' x * (p ⬝ᵥ b₀)) * (R₂0 x + A₁' x * (q ⬝ᵥ b₀)))) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        rw [hS1_eq]
        exact hSpan0_add _ _ (hSpan0_add _ _ (hSpan0_const _)
          (hSpan0_smul _ _ (hSpan0_add _ _ hR₂0 (hSpan0_smul _ _ hA₁'))))
          (hSpan0_smul _ _ (hSpan0_add _ _ hL₂0 (hSpan0_smul _ _ hA₁')))
      have hP1 : polarMat S₁ = polarMat g₀ :=
        (hSpan0_pol S₁ hS1_in).resolve_left (hT.2.1 b₁ hb1ne)
      have hS1_rk : quadRank S₁ ≤ 2 := hSpan0_rk S₁ hS1_in
      -- By `IsHomogSpan`, `S₁(x) = (a ⬝ᵥ x) * (b ⬝ᵥ x)` with `a, b` linearly independent!
      rcases hT.2.2 b₁ hb1ne hS1_rk with ⟨a, b, ha_ne, hb_ne, hab_ne, hS1_homog⟩
      -- Step 2: Expand Gate 2 in `(w0, w1)` and compare the 3 coefficients (`w1`, `w0*w1`, `w0`)!
      let E : BFun n := fun x => L₂0 x + r₁ * g₁0 x
      let W : BFun n := fun x => R₂0 x + s₁ * g₁0 x
      let U : BFun n := (fun _ => p ⬝ᵥ b₀) + r₁ • K
      let V : BFun n := (fun _ => q ⬝ᵥ b₀) + s₁ • K
      have hU_in : InSpan0 U := hSpan0_add _ _ (hSpan0_const _) (hSpan0_smul r₁ _ hK_in)
      have hV_in : InSpan0 V := hSpan0_add _ _ (hSpan0_const _) (hSpan0_smul s₁ _ hK_in)
      let p₁ : ZMod 2 := p ⬝ᵥ b₁
      let q₁ : ZMod 2 := q ⬝ᵥ b₁
      let α₀ : ZMod 2 := α ⬝ᵥ b₀
      let α₁ : ZMod 2 := α ⬝ᵥ b₁
      have hg2_ew : ∀ (x : Vec n) (w0 w1 : ZMod 2),
          P.gateFun t2 (Fin.append x (w0 • b₀ + w1 • b₁)) =
            (E x + w0 * U x + w1 * p₁) * (W x + w0 * V x + w1 * q₁) := by
        intro x w0 w1
        rw [hg2_eq, hg1_b, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul]
        simp only [E, W, U, V, p₁, q₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      -- Eq (1): `S₁ x = α₁ + δ * (p₁ * W x + q₁ * E x + p₁ * q₁)`!
      have hEq1 : ∀ x : Vec n, S₁ x = α₁ + δ * (p₁ * W x + q₁ * E x + p₁ * q₁) := by
        intro x
        have h1 := hFb x 0 1; have h0 := hFb x 0 0
        have hd : F (Fin.append x ((0 : ZMod 2) • b₀ + (1 : ZMod 2) • b₁)) +
            F (Fin.append x ((0 : ZMod 2) • b₀ + (0 : ZMod 2) • b₁)) = S₁ x := by
          rw [h1, h0]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc _ = S₁ x + 2 * F₀ x := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        rw [← hd, hF_eq, hF_eq, hg2_ew, hg2_ew, hg1_b, hg1_b]
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, zero_mul, one_mul, add_zero]
        change _ = α₁ + δ * (p₁ * W x + q₁ * E x + p₁ * q₁)
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc _ = α₁ + δ * (p₁ * W x + q₁ * E x + p₁ * q₁) +
            2 * (M₀ x + β₁ * g₁0 x + δ * (E x * W x)) := by dsimp only [α₁]; ring
          _ = _ := by rw [h2, zero_mul, add_zero]
      -- Eq (2): `0 = δ * (p₁ * V x + q₁ * U x)`!
      have hEq2 : ∀ x : Vec n, δ * (p₁ * V x + q₁ * U x) = 0 := by
        intro x
        have h00 := hFb x 0 0; have h10 := hFb x 1 0; have h01 := hFb x 0 1; have h11 := hFb x 1 1
        have hsum : F (Fin.append x ((0 : ZMod 2) • b₀ + (0 : ZMod 2) • b₁)) +
            F (Fin.append x ((1 : ZMod 2) • b₀ + (0 : ZMod 2) • b₁)) +
            F (Fin.append x ((0 : ZMod 2) • b₀ + (1 : ZMod 2) • b₁)) +
            F (Fin.append x ((1 : ZMod 2) • b₀ + (1 : ZMod 2) • b₁)) = 0 := by
          rw [h00, h10, h01, h11]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc _ = 2 * (2 * F₀ x + S₀ x + S₁ x) := by ring
            _ = 0 := by rw [h2, zero_mul]
        rw [hF_eq, hF_eq, hF_eq, hF_eq, hg2_ew, hg2_ew, hg2_ew, hg2_ew,
          hg1_b, hg1_b, hg1_b, hg1_b] at hsum
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, zero_mul, one_mul, add_zero] at hsum
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc δ * (p₁ * V x + q₁ * U x)
            = _ + 2 * (2 * M₀ x + α₀ + α₁ + 2 * (β₁ * g₁0 x) + β₁ * K x +
                δ * (2 * (E x * W x) + E x * V x + W x * U x + U x * V x +
                  E x * q₁ + W x * p₁ + p₁ * q₁)) := by rw [h2, zero_mul, add_zero]
          _ = 0 := by rw [← hsum]; dsimp only [α₀, α₁]; ring
      -- Eq (3): `S₀ x = α₀ + β₁ * K x + δ * (U x * W x + V x * E x + U x * V x)`!
      have hEq3 : ∀ x : Vec n, S₀ x = α₀ + β₁ * K x + δ * (U x * W x + V x * E x + U x * V x) := by
        intro x
        have h1 := hFb x 1 0; have h0 := hFb x 0 0
        have hd : F (Fin.append x ((1 : ZMod 2) • b₀ + (0 : ZMod 2) • b₁)) +
            F (Fin.append x ((0 : ZMod 2) • b₀ + (0 : ZMod 2) • b₁)) = S₀ x := by
          rw [h1, h0]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc _ = S₀ x + 2 * F₀ x := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        rw [← hd, hF_eq, hF_eq, hg2_ew, hg2_ew, hg1_b, hg1_b]
        simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, zero_mul, one_mul, add_zero]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc _ = α₀ + β₁ * K x + δ * (U x * W x + V x * E x + U x * V x) +
            2 * (M₀ x + β₁ * g₁0 x + δ * (E x * W x)) := by dsimp only [α₀]; ring
          _ = _ := by rw [h2, zero_mul, add_zero]
      -- From Eq (1) and `polarMat S₁ ≠ 0`, we MUST have `δ = 1` and `(p₁, q₁) ≠ (0, 0)`!
      have hδ1 : δ = 1 := by
        rcases zmod2_eq_zero_or_one δ with rfl | h
        · exfalso; apply hT.2.1 b₁ hb1ne
          have hc : S₁ = fun _ => α₁ := funext fun x => by simpa using hEq1 x
          rw [show (fun x => ∑ t : Fin 2, b₁ t * T t x) = S₁ from rfl, hc]
          exact ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const _)).2
        · exact h
      have hpq_ne : p₁ = 1 ∨ q₁ = 1 := by
        rcases zmod2_eq_zero_or_one p₁ with hp0 | hp1
        · rcases zmod2_eq_zero_or_one q₁ with hq0 | hq1
          · exfalso; apply hT.2.1 b₁ hb1ne
            have hc : S₁ = fun _ => α₁ := funext fun x => by simpa [hp0, hq0] using hEq1 x
            rw [show (fun x => ∑ t : Fin 2, b₁ t * T t x) = S₁ from rfl, hc]
            exact ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const _)).2
          · exact Or.inr hq1
        · exact Or.inl hp1
      -- Deduce `∃ Z ∈ InSpan0, S₀ = α₀ + β₁ • K + α₁ • Z + Z * S₁`!
      obtain ⟨Z, hZ_in, hS0_rel⟩ : ∃ Z : BFun n, InSpan0 Z ∧
          ∀ x : Vec n, S₀ x = α₀ + β₁ * K x + α₁ * Z x + Z x * S₁ x := by
        rcases hpq_ne with hp1 | hq1
        · refine ⟨U, hU_in, fun x => ?_⟩
          have hVx : V x = q₁ * U x := by
            have h := hEq2 x; rw [hδ1, hp1, one_mul, one_mul] at h
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc V x = V x + (V x + q₁ * U x) := by rw [h, add_zero]
              _ = q₁ * U x + 2 * V x := by ring
              _ = q₁ * U x := by rw [h2, zero_mul, add_zero]
          have hWx : W x + q₁ * E x = S₁ x + α₁ + q₁ := by
            have h := hEq1 x; rw [hδ1, hp1, one_mul, one_mul, one_mul] at h
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc W x + q₁ * E x = W x + q₁ * E x + 2 * (α₁ + q₁) := by rw [h2, zero_mul, add_zero]
              _ = (α₁ + (W x + q₁ * E x + q₁)) + α₁ + q₁ := by ring
              _ = S₁ x + α₁ + q₁ := by rw [← h]
          rw [hEq3 x, hδ1, one_mul, hVx]
          have hUsq : U x * U x = U x := zmod2_mul_self (U x)
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc α₀ + β₁ * K x + (U x * W x + q₁ * U x * E x + U x * (q₁ * U x))
              = α₀ + β₁ * K x + U x * (W x + q₁ * E x) + q₁ * (U x * U x) := by ring
            _ = α₀ + β₁ * K x + U x * (S₁ x + α₁ + q₁) + q₁ * U x := by rw [hWx, hUsq]
            _ = α₀ + β₁ * K x + α₁ * U x + U x * S₁ x + 2 * (q₁ * U x) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
        · refine ⟨V, hV_in, fun x => ?_⟩
          have hUx : U x = p₁ * V x := by
            have h := hEq2 x; rw [hδ1, hq1, one_mul, one_mul] at h
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc U x = U x + (p₁ * V x + U x) := by rw [h, add_zero]
              _ = p₁ * V x + 2 * U x := by ring
              _ = p₁ * V x := by rw [h2, zero_mul, add_zero]
          have hEx : E x + p₁ * W x = S₁ x + α₁ + p₁ := by
            have h := hEq1 x; rw [hδ1, hq1, one_mul, one_mul, mul_one] at h
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc E x + p₁ * W x = E x + p₁ * W x + 2 * (α₁ + p₁) := by rw [h2, zero_mul, add_zero]
              _ = (α₁ + (p₁ * W x + E x + p₁)) + α₁ + p₁ := by ring
              _ = S₁ x + α₁ + p₁ := by rw [← h]
          rw [hEq3 x, hδ1, one_mul, hUx]
          have hVsq : V x * V x = V x := zmod2_mul_self (V x)
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          calc α₀ + β₁ * K x + (p₁ * V x * W x + V x * E x + p₁ * V x * V x)
              = α₀ + β₁ * K x + V x * (E x + p₁ * W x) + p₁ * (V x * V x) := by ring
            _ = α₀ + β₁ * K x + V x * (S₁ x + α₁ + p₁) + p₁ * V x := by rw [hEx, hVsq]
            _ = α₀ + β₁ * K x + α₁ * V x + V x * S₁ x + 2 * (p₁ * V x) := by ring
            _ = _ := by rw [h2, zero_mul, add_zero]
      -- Now `Z * S₁ = S₀ + α₀ + β₁ • K + α₁ • Z` is QUADRATIC!
      have hS0_q : IsQuad S₀ := by
        have h : S₀ = b₀ 0 • T 0 + b₀ 1 • T 1 := by ext x; simp [S₀, Fin.sum_univ_two]
        rw [h]; exact isQuad_add (isQuad_smul _ (hT.1 0)) (isQuad_smul _ (hT.1 1))
      have hZS1_eq : (fun x => Z x * ((a ⬝ᵥ x) * (b ⬝ᵥ x))) =
          S₀ + (fun _ => α₀) + β₁ • K + α₁ • Z := by
        ext x
        have hs1 : (a ⬝ᵥ x) * (b ⬝ᵥ x) = S₁ x := (congr_fun hS1_homog x).symm
        rw [hs1, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, hS0_rel x]
        have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
        calc Z x * S₁ x
            = Z x * S₁ x + 2 * (α₀ + β₁ * K x + α₁ * Z x) := by rw [h2, zero_mul, add_zero]
          _ = _ := by ring
      have hZS1_q : IsQuad (fun x => Z x * ((a ⬝ᵥ x) * (b ⬝ᵥ x))) := by
        rw [hZS1_eq]
        exact isQuad_add (isQuad_add (isQuad_add hS0_q (isQuad_const α₀))
          (isQuad_smul β₁ (hSpan0_quad K hK_in))) (isQuad_smul α₁ (hSpan0_quad Z hZ_in))
      have hZS1_pol : polarMat (fun x => Z x * ((a ⬝ᵥ x) * (b ⬝ᵥ x))) = 0 ∨
          polarMat (fun x => Z x * ((a ⬝ᵥ x) * (b ⬝ᵥ x))) = polarMat S₁ := by
        have hS1_w : polarMat S₁ = wedgeMat a b := by
          have : S₁ = fun x => (0 + a ⬝ᵥ x) * (0 + b ⬝ᵥ x) := by
            ext x; simpa [S₁] using congr_fun hS1_homog x
          rw [this, polarMat_aff_mul]
        rw [hS1_w]; exact mul_homog_rk2_isQuad_polarMat ha_ne hb_ne hab_ne Z hZS1_q
      -- Therefore `polarMat S₀ ∈ {0, polarMat S₁}`, contradicting `IsHomogSpan`!
      have hS0_eq_fn : S₀ = (fun _ => α₀) + β₁ • K + α₁ • Z + (fun x => Z x * ((a ⬝ᵥ x) * (b ⬝ᵥ x))) := by
        ext x
        have hs1 : (a ⬝ᵥ x) * (b ⬝ᵥ x) = S₁ x := (congr_fun hS1_homog x).symm
        change S₀ x = α₀ + β₁ * K x + α₁ * Z x + Z x * ((a ⬝ᵥ x) * (b ⬝ᵥ x))
        rw [hs1]; exact hS0_rel x
      have hPK : polarMat K = 0 ∨ polarMat K = polarMat S₁ := by rw [hP1]; exact hSpan0_pol K hK_in
      have hPZ : polarMat Z = 0 ∨ polarMat Z = polarMat S₁ := by rw [hP1]; exact hSpan0_pol Z hZ_in
      have hP1self : polarMat S₁ + polarMat S₁ = 0 := by ext i j; exact zmod2_add_self _
      have hP0_mem : polarMat S₀ = 0 ∨ polarMat S₀ = polarMat S₁ := by
        rw [hS0_eq_fn, polarMat_add, polarMat_add, polarMat_add, polarMat_smul, polarMat_smul,
          ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const α₀)).2, zero_add]
        rcases hPK with hK | hK <;> rcases hPZ with hZ | hZ <;> rcases hZS1_pol with hM | hM <;>
        rcases zmod2_eq_zero_or_one β₁ with hβ | hβ <;> rcases zmod2_eq_zero_or_one α₁ with hα | hα
        all_goals
          simp only [hK, hZ, hM, hβ, hα, zero_smul, one_smul, smul_zero, add_zero, zero_add,
            hP1self, true_or, or_true]
      rcases hP0_mem with h0 | h1
      · exact hT.2.1 b₀ hb0ne h0
      · apply hT.2.1 (b₀ + b₁) hb01ne
        have hsum : (fun x => ∑ t : Fin 2, (b₀ + b₁) t * T t x) = S₀ + S₁ := by
          ext x; simp only [S₀, S₁, Pi.add_apply, Fin.sum_univ_two]; ring
        rw [hsum, polarMat_add, h1, hP1self]

/-- **Pure-`x` Gate Impossibility Theorem (`no_pure_x_gate_of_homog_z_coeffs`):**
For `r ≥ 2`, if `F(x, z) = F₀ x + ∑_{t : Fin r} z_t * T_t x` with `IsHomogSpan T`, then in EVERY
unrestricted circuit `C` computing `F` with `C.mcSize ≤ r + 1`, Gate 0 MUST exist and MUST depend
on `z` (cannot be a pure-`x` gate)! -/
theorem no_pure_x_gate_of_homog_z_coeffs {n : ℕ} :
    ∀ (r : ℕ), 2 ≤ r →
      ∀ {F : BFun (n + r)} (F₀ : BFun n) (T : Fin r → BFun n),
        (∀ (x : Vec n) (z : Vec r), F (Fin.append x z) = F₀ x + ∑ t : Fin r, z t * T t x) →
        IsHomogSpan T →
        ∀ (C : MCCircuit (n + r) 1), C.computes (fun _ => F) → C.mcSize ≤ r + 1 →
          ∃ h0 : 0 < C.mcSize, ∃ (x : Vec n) (z : Vec r),
            C.program.gateFun ⟨0, h0⟩ (Fin.append x z) ≠ C.program.gateFun ⟨0, h0⟩ (Fin.append x 0) := by
  intro r hr
  induction r with
  | zero => omega
  | succ r' ih =>
    intro F F₀ T hlin hT C hC hsz
    by_cases hr2 : r' = 1
    · -- Base case `r' + 1 = 2`!
      subst hr2
      by_contra hno
      -- Pad `C` to exact size `3` keeping Gate 0 `z`-independent!
      have hpad : ∀ (m : ℕ) (D : MCCircuit (n + 2) 1), D.computes (fun _ => F) → D.mcSize = m → m ≤ 3 →
          (∀ (h0 : 0 < D.mcSize) (x : Vec n) (z : Vec 2),
            D.program.gateFun ⟨0, h0⟩ (Fin.append x z) = D.program.gateFun ⟨0, h0⟩ (Fin.append x 0)) →
          False := by
        intro m
        have hstep : ∀ d (D : MCCircuit (n + 2) 1), D.computes (fun _ => F) → D.mcSize + d = 3 →
            (∀ (h0 : 0 < D.mcSize) (x : Vec n) (z : Vec 2),
              D.program.gateFun ⟨0, h0⟩ (Fin.append x z) = D.program.gateFun ⟨0, h0⟩ (Fin.append x 0)) →
            False := by
          intro d
          induction d with
          | zero =>
            intro D hD hDsz hD0
            exact no_pure_x_gate_r2_k3 F₀ T hlin hT D hD (by omega) (hD0 (by omega))
          | succ d' ihd =>
            intro D hD hDsz hD0
            let zeroAff : MCAffine ((n + 2) + D.mcSize) := ⟨0, fun _ => 0⟩
            let prog' : MCProgram (n + 2) (D.mcSize + 1) := MCProgram.gate D.program ⟨zeroAff, zeroAff⟩
            let liftAff : MCAffine ((n + 2) + D.mcSize) → MCAffine ((n + 2) + (D.mcSize + 1)) :=
              fun a => ⟨a.const, Fin.lastCases 0 a.mask⟩
            let D' : MCCircuit (n + 2) 1 := ⟨D.mcSize + 1, prog', fun j => liftAff (D.outputs j)⟩
            have hD'comp : D'.computes (fun _ => F) := by
              intro v j
              have hev : (liftAff (D.outputs j)).eval (prog'.allWires v) =
                  (D.outputs j).eval (D.program.allWires v) := by
                simp only [MCAffine.eval, liftAff]; congr 1
                change ∑ i : Fin (((n + 2) + D.mcSize) + 1), Fin.lastCases 0 (D.outputs j).mask i * prog'.allWires v i = _
                rw [Fin.sum_univ_castSucc, Fin.lastCases_last, zero_mul, add_zero]
                refine Finset.sum_congr rfl fun i _ => by simp [prog', MCProgram.allWires, Fin.snoc_castSucc]
              exact hev.trans (hD v j)
            refine ihd D' hD'comp (by dsimp [D']; omega) ?_
            intro h0 x z
            by_cases hDpos : 0 < D.mcSize
            · have heq : ∀ v : Vec (n + 2), D'.program.gateFun ⟨0, h0⟩ v =
                  D.program.gateFun ⟨0, hDpos⟩ v := fun v => by
                change prog'.allWires v (Fin.natAdd (n + 2) (Fin.castSucc ⟨0, hDpos⟩)) = _
                simp only [prog', MCProgram.allWires]
                have hcs : Fin.natAdd (n + 2) (Fin.castSucc (⟨0, hDpos⟩ : Fin D.mcSize)) =
                    (Fin.natAdd (n + 2) (⟨0, hDpos⟩ : Fin D.mcSize)).castSucc := by ext; simp
                rw [hcs, Fin.snoc_castSucc]; rfl
              rw [heq, heq]; exact hD0 hDpos x z
            · have hDz : D.mcSize = 0 := by omega
              have hlast : ∀ v : Vec (n + 2), D'.program.gateFun ⟨0, h0⟩ v = 0 := by
                intro v
                change prog'.allWires v (Fin.natAdd (n + 2) ⟨0, h0⟩) = 0
                have hfl : Fin.natAdd (n + 2) (⟨0, h0⟩ : Fin (D.mcSize + 1)) = Fin.last ((n + 2) + D.mcSize) := by
                  ext; simp [hDz]
                rw [hfl]; simp [prog', MCProgram.allWires, Fin.snoc_last, zeroAff, MCAffine.eval]
              rw [hlast, hlast]
        intro D hD hDm hm hD0
        exact hstep (3 - m) D hD (by omega) hD0
      refine hpad C.mcSize C hC rfl hsz ?_
      intro h0 x z; by_contra hne; exact hno ⟨h0, x, z, hne⟩
    · -- Inductive step `r' ≥ 2`: suppose Gate 0 is `z`-independent (or `C.mcSize = 0`) and reduce `r'+1 → r'`!
      have hr'ge2 : 2 ≤ r' := by omega
      by_contra hno
      rcases C with ⟨k, P, out⟩
      dsimp only at hC hsz hno
      -- First: some gate MUST depend on `z`!
      let dep : Fin k → Prop := fun t => ∃ (x : Vec n) (z : Vec (r' + 1)),
        P.gateFun t (Fin.append x z) ≠ P.gateFun t (Fin.append x 0)
      have hex_dep : ∃ t : Fin k, dep t := by
        by_contra hall
        have hall' : ∀ (t : Fin k) (x : Vec n) (z : Vec (r' + 1)),
            P.gateFun t (Fin.append x z) = P.gateFun t (Fin.append x 0) := by
          intro t x z; by_contra hne; exact hall ⟨t, x, z, hne⟩
        let e0 : Vec (r' + 1) := Pi.single (0 : Fin (r' + 1)) (1 : ZMod 2)
        have he0 : e0 ≠ 0 := by intro h; have := congr_fun h 0; simp [e0] at this
        apply hT.2.1 e0 he0
        have hconst : (fun x => ∑ t : Fin (r' + 1), e0 t * T t x) =
            fun _ => (out 0).mask (Fin.castAdd k (Fin.natAdd n 0)) := by
          ext x
          have h1 := hlin x e0; have h0 := hlin x 0
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
          have hFdiff : F (Fin.append x e0) + F (Fin.append x 0) = ∑ t : Fin (r' + 1), e0 t * T t x := by
            rw [h1, h0]
            have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
            calc _ = (∑ t : Fin (r' + 1), e0 t * T t x) + 2 * F₀ x := by ring
              _ = _ := by rw [h2, zero_mul, add_zero]
          have hCe0 : (⟨k, P, out⟩ : MCCircuit (n + (r' + 1)) 1).eval (Fin.append x e0) 0 = F (Fin.append x e0) := hC _ 0
          have hC0 : (⟨k, P, out⟩ : MCCircuit (n + (r' + 1)) 1).eval (Fin.append x 0) 0 = F (Fin.append x 0) := hC _ 0
          rw [← hFdiff, ← hCe0, ← hC0]
          simp only [MCCircuit.eval, MCAffine.eval]
          rw [Fin.sum_univ_add (a := n + (r' + 1)) (b := k), Fin.sum_univ_add (a := n + (r' + 1)) (b := k)]
          have hxin : ∀ z : Vec (r' + 1),
              (∑ i : Fin (n + (r' + 1)), (out 0).mask (Fin.castAdd k i) *
                P.allWires (Fin.append x z) (Fin.castAdd k i)) =
              (∑ i : Fin n, (out 0).mask (Fin.castAdd k (Fin.castAdd (r' + 1) i)) * x i) +
              (∑ u : Fin (r' + 1), (out 0).mask (Fin.castAdd k (Fin.natAdd n u)) * z u) := by
            intro z; rw [Fin.sum_univ_add (a := n) (b := r' + 1)]; congr 1
            · refine Finset.sum_congr rfl fun i _ => by rw [P.allWires_castAdd, Fin.append_left]
            · refine Finset.sum_congr rfl fun u _ => by rw [P.allWires_castAdd, Fin.append_right]
          have hze0 : (∑ u : Fin (r' + 1), (out 0).mask (Fin.castAdd k (Fin.natAdd n u)) * e0 u) =
              (out 0).mask (Fin.castAdd k (Fin.natAdd n 0)) := by
            rw [Fin.sum_univ_succ]
            have h0' : e0 0 = 1 := by simp [e0]
            have hs' : ∀ u : Fin r', e0 u.succ = 0 := fun u => by simp [e0]
            simp only [h0', hs', mul_one, mul_zero, Finset.sum_const_zero, add_zero]
          rw [hxin e0, hxin 0, hze0]
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
          have hgeq : ∀ t : Fin k, P.allWires (Fin.append x e0) (Fin.natAdd (n + (r' + 1)) t) =
              P.allWires (Fin.append x 0) (Fin.natAdd (n + (r' + 1)) t) := fun t => hall' t x e0
          simp_rw [hgeq]
          have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
          set S1 := ∑ i : Fin n, (out 0).mask (Fin.castAdd k (Fin.castAdd (r' + 1) i)) * x i
          set S2 := ∑ t : Fin k, (out 0).mask (Fin.natAdd (n + (r' + 1)) t) *
            P.allWires (Fin.append x 0) (Fin.natAdd (n + (r' + 1)) t)
          set c := (out 0).const
          set d := (out 0).mask (Fin.castAdd k (Fin.natAdd n 0))
          calc c + (S1 + d + S2) + (c + (S1 + S2)) = d + 2 * (c + S1 + S2) := by ring
            _ = d := by rw [h2, zero_mul, add_zero]
        rw [hconst]
        exact ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const _)).2
      rcases hex_dep with ⟨t_any, ht_any⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := t_any.isLt; omega⟩
      -- Pick the LEAST gate `t₀` depending on `z`; by `hno`, `0 < t₀.val`!
      classical
      let P_nat : ℕ → Prop := fun idx => ∃ h : idx < k' + 1, dep ⟨idx, h⟩
      have hex_nat : ∃ idx, P_nat idx := ⟨t_any.val, t_any.isLt, ht_any⟩
      let idx₀ := Nat.find hex_nat
      have hspec := Nat.find_spec hex_nat
      let t₀ : Fin (k' + 1) := ⟨idx₀, hspec.1⟩
      have ht₀_dep : dep t₀ := hspec.2
      have ht₀_pos : 0 < t₀.val := by
        by_contra hle
        have h0lt : 0 < k' + 1 := Nat.zero_lt_succ k'
        have h0val : t₀.val = 0 := by omega
        have h0eq : t₀ = ⟨0, h0lt⟩ := Fin.ext h0val
        rw [h0eq] at ht₀_dep
        rcases ht₀_dep with ⟨x, z, hne⟩
        exact hno ⟨h0lt, x, z, hne⟩
      have hbefore : ∀ s : Fin (k' + 1), s.val < t₀.val →
          ∀ (x : Vec n) (z : Vec (r' + 1)),
            P.allWires (Fin.append x z) (Fin.natAdd (n + (r' + 1)) s) =
            P.allWires (Fin.append x 0) (Fin.natAdd (n + (r' + 1)) s) := by
        intro s hs x z; by_contra hne; exact Nat.find_min hex_nat hs ⟨s.isLt, x, z, hne⟩
      -- Extract an active factor `a` of `t₀` with `z`-mask = 1 at some `s₀ : Fin (r' + 1)`!
      have hmask_ex : ∃ (s₀ : Fin (r' + 1)),
          (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s₀)) = 1 ∨
          (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s₀)) = 1 := by
        by_contra hall; push Not at hall
        have hL0 : ∀ s : Fin (r' + 1), (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s)) = 0 := by
          intro s; rcases zmod2_eq_zero_or_one _ with h | h; exact h; exact ((hall s).1 h).elim
        have hR0 : ∀ s : Fin (r' + 1), (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val (Fin.natAdd n s)) = 0 := by
          intro s; rcases zmod2_eq_zero_or_one _ with h | h; exact h; exact ((hall s).2 h).elim
        rcases ht₀_dep with ⟨x, z, hne⟩
        apply hne
        rw [P.gateFun_eq_mul, Pi.mul_apply, Pi.mul_apply,
          P.gateLhs_eq_aff t₀, P.gateLhs_eq_aff t₀, P.gateRhs_eq_aff t₀, P.gateRhs_eq_aff t₀]
        have hsumL : (∑ i : Fin (n + (r' + 1)), (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x z i) =
            ∑ i : Fin (n + (r' + 1)), (P.gateLhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x 0 i := by
          rw [Fin.sum_univ_add (a := n) (b := r' + 1), Fin.sum_univ_add (a := n) (b := r' + 1)]
          simp only [Fin.append_left, Fin.append_right, hL0, zero_mul, Finset.sum_const_zero, add_zero]
        have hsumR : (∑ i : Fin (n + (r' + 1)), (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x z i) =
            ∑ i : Fin (n + (r' + 1)), (P.gateRhsAff t₀).mask (Fin.castAdd t₀.val i) * Fin.append x 0 i := by
          rw [Fin.sum_univ_add (a := n) (b := r' + 1), Fin.sum_univ_add (a := n) (b := r' + 1)]
          simp only [Fin.append_left, Fin.append_right, hR0, zero_mul, Finset.sum_const_zero, add_zero]
        have hgeq : ∀ j : Fin t₀.val,
            P.allWires (Fin.append x z) (Fin.natAdd (n + (r' + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) =
            P.allWires (Fin.append x 0) (Fin.natAdd (n + (r' + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) :=
          fun j => hbefore ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩ j.isLt x z
        simp_rw [hsumL, hsumR, hgeq]
      rcases hmask_ex with ⟨s₀, hs₀⟩
      obtain ⟨a, ha_s₀, ha_kill⟩ :
          ∃ a : MCAffine ((n + (r' + 1)) + t₀.val),
            a.mask (Fin.castAdd t₀.val (Fin.natAdd n s₀)) = 1 ∧
            ∀ (x : Vec n) (z : Vec (r' + 1)),
              (a.const + (∑ i : Fin (n + (r' + 1)), a.mask (Fin.castAdd t₀.val i) * Fin.append x z i) +
                ∑ j : Fin t₀.val, a.mask (Fin.natAdd (n + (r' + 1)) j) *
                  P.allWires (Fin.append x z) (Fin.natAdd (n + (r' + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) = 0) →
              P.allWires (Fin.append x z) (Fin.natAdd (n + (r' + 1)) t₀) = 0 := by
        rcases hs₀ with hL | hR
        · refine ⟨P.gateLhsAff t₀, hL, fun x z hz => ?_⟩
          change P.gateFun t₀ (Fin.append x z) = 0
          rw [P.gateFun_eq_mul, Pi.mul_apply, P.gateLhs_eq_aff t₀, hz, zero_mul]
        · refine ⟨P.gateRhsAff t₀, hR, fun x z hz => ?_⟩
          change P.gateFun t₀ (Fin.append x z) = 0
          rw [P.gateFun_eq_mul, Pi.mul_apply, P.gateRhs_eq_aff t₀, hz, mul_zero]
      -- Shear by `zShearLin n r' s₀ l` and drop gate `t₀` via `substLastAndDrop`!
      let l : Vec (r' + 1) := fun s => a.mask (Fin.castAdd t₀.val (Fin.natAdd n s))
      let A : Vec ((n + r') + 1) →ₗ[ZMod 2] Vec (n + (r' + 1)) := zShearLin n r' s₀ l
      let PA : MCProgram ((n + r') + 1) (k' + 1) := P.substAffine 0 A
      let outA : Fin 1 → MCAffine (((n + r') + 1) + (k' + 1)) := fun j => (out j).substAffine 0 A
      have hCA_comp : (⟨k' + 1, PA, outA⟩ : MCCircuit ((n + r') + 1) 1).computes (fun _ v => F (A v)) := by
        simpa [PA, outA, MCCircuit.substAffine, zero_add] using MCCircuit.substAffine_computes 0 A ⟨k' + 1, P, out⟩ hC
      have hA_snoc : ∀ (x : Vec n) (z' : Vec r') (zl : ZMod 2),
          A (Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl) =
          Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (zl + ∑ u : Fin r', l (s₀.succAbove u) * z' u) z') := by
        intro x z' zl
        dsimp only [A, zShearLin, LinearMap.coe_mk, AddHom.coe_mk]
        have hx : (fun i : Fin n => Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl (Fin.castAdd r' i).castSucc) = x := by
          ext i; rw [Fin.snoc_castSucc, Fin.append_left]
        have hz' : (fun u : Fin r' => Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl (Fin.natAdd n u).castSucc) = z' := by
          ext u; rw [Fin.snoc_castSucc, Fin.append_right]
        have hzl : Fin.snoc (α := fun _ => ZMod 2) (Fin.append x z') zl (Fin.last (n + r')) = zl := Fin.snoc_last _ _
        rw [hx, hz', hzl]; simp_rw [Fin.snoc_castSucc, Fin.append_right]
      let r_aff : MCAffine ((n + r') + t₀.val) :=
        ⟨a.const, Fin.addCases
          (Fin.addCases (fun i : Fin n => a.mask (Fin.castAdd t₀.val (Fin.castAdd (r' + 1) i)))
            (fun _ : Fin r' => (0 : ZMod 2)))
          (fun j : Fin t₀.val => a.mask (Fin.natAdd (n + (r' + 1)) j))⟩
      let p₁ : BFun n := fun x =>
        a.const + (∑ i : Fin n, a.mask (Fin.castAdd t₀.val (Fin.castAdd (r' + 1) i)) * x i) +
        ∑ j : Fin t₀.val, a.mask (Fin.natAdd (n + (r' + 1)) j) *
          P.allWires (Fin.append x 0) (Fin.natAdd (n + (r' + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩)
      have hPA_gate : ∀ (v : Vec ((n + r') + 1)) (s : Fin (k' + 1)),
          PA.allWires v (Fin.natAdd ((n + r') + 1) s) = P.allWires (A v) (Fin.natAdd (n + (r' + 1)) s) := fun v s => by
        simpa [PA] using P.substAffine_allWires_gate 0 A v s
      have hPA_before : ∀ (x : Vec n) (z' : Vec r') (zl : ZMod 2) (s : Fin (k' + 1)), s.val < t₀.val →
          PA.allWires (Fin.snoc (Fin.append x z') zl) (Fin.natAdd ((n + r') + 1) s) =
          P.allWires (Fin.append x 0) (Fin.natAdd (n + (r' + 1)) s) := fun x z' zl s hs => by
        rw [hPA_gate, hA_snoc, hbefore s hs x]
      have hPA_indep : ∀ (x : Vec n) (z' : Vec r') (s : Fin (k' + 1)), s.val < t₀.val →
          PA.allWires (Fin.snoc (Fin.append x z') (p₁ x)) (Fin.natAdd ((n + r') + 1) s) =
          PA.allWires (Fin.snoc (Fin.append x z') 0) (Fin.natAdd ((n + r') + 1) s) := fun x z' s hs => by
        rw [hPA_before x z' (p₁ x) s hs, hPA_before x z' 0 s hs]
      have hPA_hz : ∀ (x : Vec n) (z' : Vec r'),
          p₁ x = r_aff.const + (∑ i : Fin (n + r'), r_aff.mask (Fin.castAdd t₀.val i) * Fin.append x z' i) +
            ∑ j : Fin t₀.val, r_aff.mask (Fin.natAdd (n + r') j) *
              PA.allWires (Fin.snoc (Fin.append x z') (p₁ x))
                (Fin.natAdd ((n + r') + 1) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) := by
        intro x z'
        simp only [r_aff, p₁, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
          Fin.append_left, Fin.append_right, zero_mul, Finset.sum_const_zero, add_zero]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [hPA_before x z' (p₁ x) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩ j.isLt]
      have hPA_gt0 : ∀ (x : Vec n) (z' : Vec r'),
          PA.allWires (Fin.snoc (Fin.append x z') (p₁ x)) (Fin.natAdd ((n + r') + 1) t₀) = 0 := by
        intro x z'
        rw [hPA_gate, hA_snoc]
        refine ha_kill x (s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r', l (s₀.succAbove u) * z' u) z') ?_
        rw [Fin.sum_univ_add (a := n) (b := r' + 1)]
        simp only [Fin.append_left, Fin.append_right]
        have hzsum : (∑ s : Fin (r' + 1), a.mask (Fin.castAdd t₀.val (Fin.natAdd n s)) *
            s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r', l (s₀.succAbove u) * z' u) z' s) = p₁ x := by
          rw [Fin.sum_univ_succAbove _ s₀]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ha_s₀, one_mul]
          change (p₁ x + ∑ u : Fin r', l (s₀.succAbove u) * z' u) +
            ∑ u : Fin r', l (s₀.succAbove u) * z' u = p₁ x
          rw [add_assoc, zmod2_add_self, add_zero]
        rw [hzsum]
        have hg_eq : ∀ j : Fin t₀.val,
            P.allWires (Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r', l (s₀.succAbove u) * z' u) z'))
              (Fin.natAdd (n + (r' + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) =
            P.allWires (Fin.append x 0)
              (Fin.natAdd (n + (r' + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩) :=
          fun j => hbefore ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩ j.isLt x _
        simp_rw [hg_eq]
        calc a.const + ((∑ i : Fin n, a.mask (Fin.castAdd t₀.val (Fin.castAdd (r' + 1) i)) * x i) + p₁ x) +
              (∑ j : Fin t₀.val, a.mask (Fin.natAdd (n + (r' + 1)) j) *
                P.allWires (Fin.append x 0) (Fin.natAdd (n + (r' + 1)) ⟨j.val, Nat.lt_trans j.isLt t₀.isLt⟩))
            = p₁ x + p₁ x := by dsimp only [p₁]; ring
          _ = 0 := zmod2_add_self _
      let C₁ : MCCircuit (n + r') 1 :=
        ⟨k', PA.substLastAndDrop t₀ r_aff, fun j => (outA j).substLastAndDrop t₀ r_aff⟩
      let F₁ : BFun (n + r') := fun y =>
        let x : Vec n := fun i => y (Fin.castAdd r' i)
        let z' : Vec r' := fun u => y (Fin.natAdd n u)
        F (Fin.append x (s₀.insertNth (α := fun _ => ZMod 2) (p₁ x + ∑ u : Fin r', l (s₀.succAbove u) * z' u) z'))
      have hC₁_comp : C₁.computes (fun _ => F₁) := by
        intro y j
        let x : Vec n := fun i => y (Fin.castAdd r' i)
        let z' : Vec r' := fun u => y (Fin.natAdd n u)
        have hy : y = Fin.append x z' := by
          ext i; refine Fin.addCases (m := n) (n := r') ?_ ?_ i
          · intro a'; simp [x, Fin.append_left]
          · intro b'; simp [z', Fin.append_right]
        change C₁.eval y j = F (Fin.append x (s₀.insertNth (α := fun _ => ZMod 2)
          (p₁ x + ∑ u : Fin r', l (s₀.succAbove u) * z' u) z'))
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
      let F₀' : BFun n := fun x => F₀ x + p₁ x * T s₀ x
      let T' : Fin r' → BFun n := fun u x => T (s₀.succAbove u) x + l (s₀.succAbove u) * T s₀ x
      have hlin' : ∀ (x : Vec n) (z' : Vec r'),
          F₁ (Fin.append x z') = F₀' x + ∑ u : Fin r', z' u * T' u x := by
        intro x z'
        dsimp only [F₁, F₀', T']
        simp_rw [Fin.append_left, Fin.append_right]
        rw [hlin, Fin.sum_univ_succAbove _ s₀]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have hmul : ∀ u : Fin r', z' u * (T (s₀.succAbove u) x + l (s₀.succAbove u) * T s₀ x) =
            z' u * T (s₀.succAbove u) x + l (s₀.succAbove u) * z' u * T s₀ x := fun u => by ring
        simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, add_mul]; ring
      have hT'_homog : IsHomogSpan T' := by
        have hlift : ∀ (w : Vec r'), w ≠ 0 → ∃ v : Vec (r' + 1), v ≠ 0 ∧
            (fun x => ∑ u : Fin r', w u * T' u x) = (fun x => ∑ t : Fin (r' + 1), v t * T t x) := by
          intro w hw
          let v : Vec (r' + 1) := s₀.insertNth (α := fun _ => ZMod 2)
            (∑ u : Fin r', w u * l (s₀.succAbove u)) w
          have hvne : v ≠ 0 := by
            intro hv0; apply hw; ext u
            have := congr_fun hv0 (s₀.succAbove u)
            simpa [v] using this
          refine ⟨v, hvne, ?_⟩
          ext x; rw [Fin.sum_univ_succAbove _ s₀]
          simp only [v, T', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hmul : ∀ u : Fin r', w u * (T (s₀.succAbove u) x + l (s₀.succAbove u) * T s₀ x) =
              w u * T (s₀.succAbove u) x + w u * l (s₀.succAbove u) * T s₀ x := fun u => by ring
          simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
        refine ⟨fun u => isQuad_add (hT.1 _) (isQuad_smul _ (hT.1 _)), ?_, ?_⟩
        · intro w hw; rcases hlift w hw with ⟨v, hv, heq⟩; rw [heq]; exact hT.2.1 v hv
        · intro w hw hrk; rcases hlift w hw with ⟨v, hv, heq⟩; rw [heq] at hrk ⊢; exact hT.2.2 v hv hrk
      -- Apply IH to `C₁`: Gate 0 of `C₁` MUST depend on `z'`!
      rcases ih hr'ge2 F₀' T' hlin' hT'_homog C₁ hC₁_comp (by dsimp [C₁]; omega) with ⟨h0', x, z', hne'⟩
      -- Contradiction! Gate 0 of `C₁` equals Gate 0 of `P` at `(x, 0)`, independent of `z'`!
      apply hne'
      have hg0_C1 : ∀ z'' : Vec r',
          C₁.program.gateFun ⟨0, h0'⟩ (Fin.append x z'') = P.allWires (Fin.append x 0) (Fin.natAdd (n + (r' + 1)) ⟨0, by omega⟩) := by
        intro z''
        have hwire := PA.substLastAndDrop_allWires t₀ r_aff (Fin.append x z'') (p₁ x)
          (hPA_indep x z'') (hPA_gt0 x z'') (hPA_hz x z'') ⟨0, h0'⟩
        have hlt : (0 : ℕ) < t₀.val := ht₀_pos
        have hsucc : t₀.succAbove ⟨0, h0'⟩ = ⟨0, by omega⟩ := by
          ext; simp [Fin.succAbove, Fin.lt_def, hlt]
        change (PA.substLastAndDrop t₀ r_aff).allWires (Fin.append x z'') (Fin.natAdd (n + r') ⟨0, h0'⟩) = _
        rw [hwire, hsucc, hPA_before x z'' (p₁ x) ⟨0, by omega⟩ ht₀_pos]
      rw [hg0_C1 z', hg0_C1 0]

/-- **2-AND Cubic Affine-Hyperplane Obstruction (`mc2_cubic_has_affine_hyperplane`):**
Every non-quadratic Boolean function `f : BFun n` with `MC(f) ≤ 2` MUST be **AFFINE** on some
non-trivial affine hyperplane `{x | w ⬝ᵥ x = c}` (`w ≠ 0`)! -/
theorem mc2_cubic_has_affine_hyperplane {n : ℕ} {f : BFun n} (hnq : ¬ IsQuad f)
    (C : MCCircuit n 1) (hC : C.computes (fun _ => f)) (hsz : C.mcSize ≤ 2) :
    ∃ (w : Vec n) (c : ZMod 2) (aff : BFun n),
      w ≠ 0 ∧ IsAffine aff ∧ ∀ x : Vec n, w ⬝ᵥ x = c → f x = aff x := by
  have hge2 : C.mcSize = 2 := by
    by_contra hne
    have hle1 : C.mcSize ≤ 1 := by omega
    apply hnq
    have hf_mem : f ∈ wireSpan C.program C.mcSize := by
      have : f = fun x => (C.outputs 0).eval (C.program.allWires x) := funext fun x => (hC x 0).symm
      rw [this]; exact affine_eval_mem_wireSpan C.program (C.outputs 0)
    rw [wireSpan_mem_iff_exists_comb] at hf_mem
    rcases hf_mem with ⟨a, coeff, ha, _, rfl⟩
    by_cases h0 : C.mcSize = 0
    · have : (∑ i : Fin C.mcSize, coeff i • C.program.gateFun i) = 0 := by
        ext x; simp [h0]
      rw [this, add_zero]; exact isQuad_of_isAffine ha
    · have h1 : C.mcSize = 1 := by omega
      let t0 : Fin C.mcSize := ⟨0, by omega⟩
      have hsum : (∑ i : Fin C.mcSize, coeff i • C.program.gateFun i) = coeff t0 • C.program.gateFun t0 := by
        rw [Finset.sum_eq_single t0]
        · intro i _ hi; exfalso; apply hi; ext; omega
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsum]
      have hg0q : IsQuad (C.program.gateFun t0) := by
        rw [C.program.gateFun_eq_mul t0]
        exact isQuad_mul_of_isAffine (wireSpan_zero_isAffine C.program _ (gateLhs_mem_wireSpan C.program t0))
          (wireSpan_zero_isAffine C.program _ (gateRhs_mem_wireSpan C.program t0))
      exact isQuad_add (isQuad_of_isAffine ha) (isQuad_smul _ hg0q)
  let t0 : Fin C.mcSize := ⟨0, by omega⟩
  let t1 : Fin C.mcSize := ⟨1, by omega⟩
  have hg0q : IsQuad (C.program.gateFun t0) := by
    rw [C.program.gateFun_eq_mul t0]
    exact isQuad_mul_of_isAffine (wireSpan_zero_isAffine C.program _ (gateLhs_mem_wireSpan C.program t0))
      (wireSpan_zero_isAffine C.program _ (gateRhs_mem_wireSpan C.program t0))
  have hwa1 : ∀ g ∈ wireSpan C.program 1, ∃ (a : BFun n) (d : ZMod 2), IsAffine a ∧
      g = a + d • C.program.gateFun t0 := by
    intro g hg; rw [wireSpan_mem_iff_exists_comb] at hg
    rcases hg with ⟨a, c, ha, hc, rfl⟩
    refine ⟨a, c t0, ha, ?_⟩
    congr 1; rw [Finset.sum_eq_single t0]
    · intro i _ hi; rw [hc i (by have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega), zero_smul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rcases hwa1 _ (gateLhs_mem_wireSpan C.program t1) with ⟨a₁, d₁, ha₁, hL1⟩
  rcases hwa1 _ (gateRhs_mem_wireSpan C.program t1) with ⟨b₁, d₂, hb₁, hR1⟩
  -- Output `f = a₂ + e₀ • g₀ + e₁ • g₁`!
  have hf_mem : f ∈ wireSpan C.program C.mcSize := by
    have : f = fun x => (C.outputs 0).eval (C.program.allWires x) := funext fun x => (hC x 0).symm
    rw [this]; exact affine_eval_mem_wireSpan C.program (C.outputs 0)
  rw [wireSpan_mem_iff_exists_comb] at hf_mem
  rcases hf_mem with ⟨a₂, e, ha₂, _, hf_eq⟩
  have hsum2 : (∑ i : Fin C.mcSize, e i • C.program.gateFun i) =
      e t0 • C.program.gateFun t0 + e t1 • C.program.gateFun t1 := by
    have huniv : (Finset.univ : Finset (Fin C.mcSize)) = {t0, t1} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h; left; exact Fin.ext h; right; exact Fin.ext h
    rw [huniv, Finset.sum_pair (by intro h; have := congr_arg Fin.val h; simp [t0, t1] at this)]
  rw [hsum2] at hf_eq
  -- Expand `g₁ = a₁ * b₁ + m₁ * g₀` where `m₁ = d₁ • b₁ + d₂ • a₁ + d₁ * d₂`!
  let m₁ : BFun n := d₁ • b₁ + d₂ • a₁ + fun _ => d₁ * d₂
  have hm₁_aff : IsAffine m₁ :=
    isAffine_add (isAffine_add (isAffine_smul d₁ hb₁) (isAffine_smul d₂ ha₁)) (isAffine_const _)
  have hg1_exp : ∀ x : Vec n,
      C.program.gateFun t1 x = a₁ x * b₁ x + m₁ x * C.program.gateFun t0 x := by
    intro x
    rw [C.program.gateFun_eq_mul t1, Pi.mul_apply, hL1, hR1]
    simp only [m₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : C.program.gateFun t0 x * C.program.gateFun t0 x = C.program.gateFun t0 x := zmod2_mul_self _
    calc (a₁ x + d₁ * C.program.gateFun t0 x) * (b₁ x + d₂ * C.program.gateFun t0 x)
        = a₁ x * b₁ x + (d₁ * b₁ x + d₂ * a₁ x) * C.program.gateFun t0 x +
          d₁ * d₂ * (C.program.gateFun t0 x * C.program.gateFun t0 x) := by ring
      _ = _ := by rw [hsq]; ring
  -- Since `¬ IsQuad f`, `e t1 = 1` AND `m₁` is nonconstant!
  have he1 : e t1 = 1 := by
    rcases zmod2_eq_zero_or_one (e t1) with h0 | h1
    · exfalso; apply hnq; rw [hf_eq, h0, zero_smul, add_zero]
      exact isQuad_add (isQuad_of_isAffine ha₂) (isQuad_smul _ hg0q)
    · exact h1
  rcases hm₁_aff with ⟨cm, wm, hwm⟩
  have hwm_ne : wm ≠ 0 := by
    intro hw0; apply hnq
    have hm_const : m₁ = fun _ => cm := funext fun x => by rw [hwm x, hw0, zero_dotProduct, add_zero]
    have hfq : f = a₂ + (e t0 + cm) • C.program.gateFun t0 + a₁ * b₁ := by
      ext x; rw [hf_eq, he1]; simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, one_mul]
      rw [hg1_exp x, hm_const]; ring
    rw [hfq]
    exact isQuad_add (isQuad_add (isQuad_of_isAffine ha₂) (isQuad_smul _ hg0q))
      (isQuad_mul_of_isAffine ha₁ hb₁)
  -- On `{x | wm ⬝ᵥ x = cm + e t0}` (i.e. `m₁ x = e t0`), `f x = a₂ x + a₁ x * b₁ x`, which is AFFINE!
  have hd_ne : ¬ (d₁ = 0 ∧ d₂ = 0) := by
    rintro ⟨rfl, rfl⟩; apply hwm_ne; ext i
    have h0 := hwm 0; have hi := hwm (Pi.single i 1)
    simp only [m₁, zero_smul, Pi.zero_apply, zero_mul, Pi.add_apply, add_zero, dotProduct_zero] at h0 hi
    have hcm : cm = 0 := h0.symm
    rw [hcm, zero_add] at hi
    simpa [dotProduct, Pi.single_apply] using hi.symm
  rcases zmod2_eq_zero_or_one d₁ with rfl | rfl <;> rcases zmod2_eq_zero_or_one d₂ with rfl | rfl
  · exact (hd_ne ⟨rfl, rfl⟩).elim
  · refine ⟨wm, cm + e t0, a₂ + e t0 • b₁, hwm_ne, isAffine_add ha₂ (isAffine_smul _ hb₁), fun x hx => ?_⟩
    have hm_val : a₁ x = e t0 := by
      have h1 := hwm x; rw [hx] at h1
      have h2 : cm + (cm + e t0) = e t0 := by rw [← add_assoc, zmod2_add_self, zero_add]
      rw [h2] at h1; simpa [m₁] using h1
    have hmx : m₁ x = e t0 := by simpa [m₁] using hm_val
    rw [hf_eq, he1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [hg1_exp x, hmx, hm_val]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc a₂ x + (e t0 * C.program.gateFun t0 x + (e t0 * b₁ x + e t0 * C.program.gateFun t0 x))
        = a₂ x + e t0 * b₁ x + 2 * (e t0 * C.program.gateFun t0 x) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  · refine ⟨wm, cm + e t0, a₂ + e t0 • a₁, hwm_ne, isAffine_add ha₂ (isAffine_smul _ ha₁), fun x hx => ?_⟩
    have hm_val : b₁ x = e t0 := by
      have h1 := hwm x; rw [hx] at h1
      have h2 : cm + (cm + e t0) = e t0 := by rw [← add_assoc, zmod2_add_self, zero_add]
      rw [h2] at h1; simpa [m₁] using h1
    have hmx : m₁ x = e t0 := by simpa [m₁] using hm_val
    rw [hf_eq, he1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [hg1_exp x, hmx, hm_val]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc a₂ x + (e t0 * C.program.gateFun t0 x + (a₁ x * e t0 + e t0 * C.program.gateFun t0 x))
        = a₂ x + e t0 * a₁ x + 2 * (e t0 * C.program.gateFun t0 x) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  · refine ⟨wm, cm + e t0, a₂ + e t0 • a₁, hwm_ne, isAffine_add ha₂ (isAffine_smul _ ha₁), fun x hx => ?_⟩
    have hmx : m₁ x = e t0 := by
      have h1 := hwm x; rw [hx] at h1
      rw [← add_assoc, zmod2_add_self, zero_add] at h1; exact h1
    have hb_val : b₁ x = a₁ x + 1 + e t0 := by
      have h1 : b₁ x + a₁ x + 1 = e t0 := by simpa [m₁] using hmx
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc b₁ x = b₁ x + 2 * (a₁ x + 1) := by rw [h2, zero_mul, add_zero]
        _ = (b₁ x + a₁ x + 1) + (a₁ x + 1) := by ring
        _ = a₁ x + 1 + e t0 := by rw [h1]; ring
    rw [hf_eq, he1]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [hg1_exp x, hmx, hb_val]
    have hsq : a₁ x * a₁ x = a₁ x := zmod2_mul_self _
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc a₂ x + (e t0 * C.program.gateFun t0 x + (a₁ x * (a₁ x + 1 + e t0) + e t0 * C.program.gateFun t0 x))
        = a₂ x + (a₁ x * a₁ x) + a₁ x + e t0 * a₁ x + 2 * (e t0 * C.program.gateFun t0 x) := by ring
      _ = a₂ x + e t0 * a₁ x + 2 * a₁ x + 2 * (e t0 * C.program.gateFun t0 x) := by rw [hsq]; ring
      _ = a₂ x + e t0 * a₁ x := by rw [h2, zero_mul, add_zero, zero_mul, add_zero]

/-! ### Exact Lower Bound `MC(G₀) ≥ 4` for `G₀ = g*b + d*(h*c + i*b)` -/

/-- Canonical 6-variable cubic `G₀(b, c, d, g, h, i) = g*b + d*(h*c + i*b)` (the unique orbit
remaining in the 16 `need_B` cases of `det₃|_{a=0}`). -/
def rk1G0 : BFun 6 := fun x => x 3 * x 0 + x 2 * (x 4 * x 1 + x 5 * x 0)

/-- Bitwise evaluator for `rk1G0` on `m : Nat` (`b=0, c=1, d=2, g=3, h=4, i=5`). -/
def rk1G0Bool (m : Nat) : Bool :=
  xor (bit8 m 3 && bit8 m 0) (bit8 m 2 && xor (bit8 m 4 && bit8 m 1) (bit8 m 5 && bit8 m 0))

/-- Convert `Fin 64` to `Vec 6`. -/
def fin64ToVec (m : Fin 64) : Vec 6 := fun i => boolToZ2 (bit8 m.val i.val)

/-- Convert `Vec 6` to `Fin 64`. -/
def vecToFin64 (v : Vec 6) : Fin 64 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val + 32 * (v 5).val, by
    have h0 := (v 0).val_lt; have h1 := (v 1).val_lt; have h2 := (v 2).val_lt
    have h3 := (v 3).val_lt; have h4 := (v 4).val_lt; have h5 := (v 5).val_lt; omega⟩

lemma boolToZ2_eq_of_val {b : Bool} {z : ZMod 2} (h : (if b then 1 else 0) = z.val) :
    boolToZ2 b = z := by
  cases b <;> rcases zmod2_eq_zero_or_one z with rfl | rfl <;> revert h <;> decide

lemma fin64ToVec_vecToFin64 (v : Vec 6) : fin64ToVec (vecToFin64 v) = v := by
  ext i
  have hdec : ∀ (b0 b1 b2 b3 b4 b5 : ZMod 2) (j : Fin 6),
      boolToZ2 (bit8 (b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val + 32 * b5.val) j.val) =
      ![b0, b1, b2, b3, b4, b5] j := by decide
  change boolToZ2 (bit8 ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val + 32 * (v 5).val) i.val) = v i
  rw [hdec (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i]
  fin_cases i <;> rfl

lemma vecToFin64_fin64ToVec (m : Fin 64) : vecToFin64 (fin64ToVec m) = m := by
  revert m; decide

lemma fin64ToVec_xor (a b : Fin 64) :
    fin64ToVec ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 6) a.isLt b.isLt⟩ = fin64ToVec a + fin64ToVec b := by
  ext i; simp only [fin64ToVec, bit8, Pi.add_apply, Nat.testBit_xor, boolToZ2_xor]

/-- Convert `Fin 32` to `Vec 5`. -/
def fin32ToVec (m : Fin 32) : Vec 5 := fun i => boolToZ2 (bit8 m.val i.val)

/-- Convert `Vec 5` to `Fin 32`. -/
def vecToFin32 (v : Vec 5) : Fin 32 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val, by
    have h0 := (v 0).val_lt; have h1 := (v 1).val_lt; have h2 := (v 2).val_lt
    have h3 := (v 3).val_lt; have h4 := (v 4).val_lt; omega⟩

lemma fin32ToVec_vecToFin32 (v : Vec 5) : fin32ToVec (vecToFin32 v) = v := by
  ext i
  have hdec : ∀ (b0 b1 b2 b3 b4 : ZMod 2) (j : Fin 5),
      boolToZ2 (bit8 (b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val + 16 * b4.val) j.val) =
      ![b0, b1, b2, b3, b4] j := by decide
  change boolToZ2 (bit8 ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val) i.val) = v i
  rw [hdec (v 0) (v 1) (v 2) (v 3) (v 4) i]
  fin_cases i <;> rfl

/-- Parity of `(u &&& x)` over the lowest `k` bits. -/
def bitParity (k : Nat) (u x : Nat) : Bool :=
  (List.range k).foldl (fun acc i => xor acc (bit8 u i && bit8 x i)) false

lemma bitParity6_eq_dot (u x : Fin 64) :
    boolToZ2 (bitParity 6 u.val x.val) = fin64ToVec u ⬝ᵥ fin64ToVec x := by
  have h : ∀ i : Fin 6, fin64ToVec u i * fin64ToVec x i = boolToZ2 (bit8 u.val i.val && bit8 x.val i.val) :=
    fun i => by simp [fin64ToVec, boolToZ2_and]
  simp only [dotProduct, Fin.sum_univ_six, h, bitParity, List.range, List.range.loop, List.foldl]
  simp [boolToZ2_xor, add_assoc]

lemma bitParity5_eq_dot (u x : Fin 32) :
    boolToZ2 (bitParity 5 u.val x.val) = fin32ToVec u ⬝ᵥ fin32ToVec x := by
  have h : ∀ i : Fin 5, fin32ToVec u i * fin32ToVec x i = boolToZ2 (bit8 u.val i.val && bit8 x.val i.val) :=
    fun i => by simp [fin32ToVec, boolToZ2_and]
  simp only [dotProduct, Fin.sum_univ_five, h, bitParity, List.range, List.range.loop, List.foldl]
  simp [boolToZ2_xor, add_assoc]

/-- Pivot coordinate `piv ∈ {4, 5}` for `u : Fin 64` with `16 ≤ u.val`: `4` if bit 4 set, else `5`. -/
def g0Pivot (u : Fin 64) : Fin 6 := if bit8 u.val 4 then 4 else 5

/-- Embed `y : Vec 5` into `{x : Vec 6 | fin64ToVec u ⬝ᵥ x = boolToZ2 c0}` using pivot `g0Pivot u`! -/
def g0EmbedShift (u : Fin 64) (c0 : Bool) : Vec 6 :=
  (boolToZ2 c0) • Pi.single (g0Pivot u) 1

def g0EmbedLin (u : Fin 64) : Vec 5 →ₗ[ZMod 2] Vec 6 where
  toFun y := (g0Pivot u).insertNth (α := fun _ => ZMod 2)
    (∑ j : Fin 5, fin64ToVec u ((g0Pivot u).succAbove j) * y j) y
  map_add' y₁ y₂ := by
    ext i; refine Fin.succAboveCases (g0Pivot u) ?_ ?_ i
    · simp only [Fin.insertNth_apply_same, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    · intro j; simp [Fin.insertNth_apply_succAbove]
  map_smul' c y := by
    ext i; refine Fin.succAboveCases (g0Pivot u) ?_ ?_ i
    · simp only [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    · intro j; simp [Fin.insertNth_apply_succAbove]

lemma g0Embed_dot (u : Fin 64) (hu : 16 ≤ u.val) (c0 : Bool) (y : Vec 5) :
    fin64ToVec u ⬝ᵥ (g0EmbedShift u c0 + g0EmbedLin u y) = boolToZ2 c0 := by
  have hpiv : fin64ToVec u (g0Pivot u) = 1 := by
    dsimp only [g0Pivot, fin64ToVec]
    by_cases h4 : bit8 u.val 4 = true
    · simp [h4, boolToZ2]
    · have h5 : bit8 u.val 5 = true := by
        revert u hu h4; decide
      simp [h4, h5, boolToZ2]
  dsimp only [g0EmbedShift]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : fin64ToVec u ⬝ᵥ Pi.single (g0Pivot u) (1 : ZMod 2) = 1 := by
    simpa [dotProduct, Pi.single_apply] using hpiv
  have h2 : fin64ToVec u ⬝ᵥ g0EmbedLin u y = 0 := by
    simp only [dotProduct, g0EmbedLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fin.sum_univ_succAbove _ (g0Pivot u)]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hpiv, one_mul]
    exact zmod2_add_self _
  rw [h1, mul_one, h2, add_zero]

/-- Bitwise 5-var truth table of `rk1G0 (g0EmbedShift u c0 + g0EmbedLin u (fin32ToVec y))`. -/
def g0SubEval (u : Fin 64) (c0 : Bool) (y : Fin 32) : Bool :=
  let p := (g0Pivot u).val
  let x_no_p := if p == 4 then (y.val &&& 15) ||| ((y.val &&& 16) <<< 1) else y.val
  let pivVal := xor c0 (bitParity 6 u.val x_no_p)
  let x := if pivVal then x_no_p ||| (1 <<< p) else x_no_p
  rk1G0Bool x

lemma g0SubEval_eq (u : Fin 64) (c0 : Bool) (y : Fin 32) :
    boolToZ2 (g0SubEval u c0 y) = rk1G0 (g0EmbedShift u c0 + g0EmbedLin u (fin32ToVec y)) := by
  have hbits4 : ∀ (y : Fin 32) (pv : Bool) (i : Fin 6),
      bit8 (let x := (y.val &&& 15) ||| ((y.val &&& 16) <<< 1); if pv then x ||| (1 <<< 4) else x) i.val =
      if i = 4 then pv else if i = 5 then bit8 y.val 4 else bit8 y.val i.val := by decide
  have hbits5 : ∀ (y : Fin 32) (pv : Bool) (i : Fin 6),
      bit8 (if pv then y.val ||| (1 <<< 5) else y.val) i.val =
      if i = 5 then pv else bit8 y.val i.val := by decide
  have hvec : ∀ (i : Fin 6),
      (g0EmbedShift u c0 + g0EmbedLin u (fin32ToVec y)) i =
      boolToZ2 (bit8 (let p := (g0Pivot u).val
        let x_no_p := if p == 4 then (y.val &&& 15) ||| ((y.val &&& 16) <<< 1) else y.val
        let pivVal := xor c0 (bitParity 6 u.val x_no_p)
        if pivVal then x_no_p ||| (1 <<< p) else x_no_p) i.val) := by
    intro i
    dsimp only [g0EmbedShift, g0EmbedLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h4 : bit8 u.val 4 = true
    · have hp : g0Pivot u = 4 := by simp [g0Pivot, h4]
      rw [hp]
      have hpar_eq : boolToZ2 (xor c0 (bitParity 6 u.val ((y.val &&& 15) ||| ((y.val &&& 16) <<< 1)))) =
          boolToZ2 c0 + ∑ j : Fin 5, fin64ToVec u ((4 : Fin 6).succAbove j) * fin32ToVec y j := by
        have hxno : ∀ k : Fin 6, bit8 ((y.val &&& 15) ||| ((y.val &&& 16) <<< 1)) k.val =
            if k = 4 then false else if k = 5 then bit8 y.val 4 else bit8 y.val k.val :=
          fun k => hbits4 y false k
        have h0 := hxno 0; have h1 := hxno 1; have h2 := hxno 2
        have h3 := hxno 3; have h4' := hxno 4; have h5 := hxno 5
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
          show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
          show (0 : Fin 6) ≠ 4 by decide, show (1 : Fin 6) ≠ 4 by decide, show (2 : Fin 6) ≠ 4 by decide,
          show (3 : Fin 6) ≠ 4 by decide, show (5 : Fin 6) ≠ 4 by decide,
          show (0 : Fin 6) ≠ 5 by decide, show (1 : Fin 6) ≠ 5 by decide, show (2 : Fin 6) ≠ 5 by decide,
          show (3 : Fin 6) ≠ 5 by decide, ↓reduceIte] at h0 h1 h2 h3 h4' h5
        simp only [bitParity, List.range, List.range.loop, List.foldl, h0, h1, h2, h3, h4', h5,
          Bool.and_false, Bool.xor_false, Bool.false_xor, Fin.sum_univ_five,
          fin64ToVec, fin32ToVec, boolToZ2_xor, boolToZ2_and]
        have hs0 : (4 : Fin 6).succAbove 0 = 0 := by decide
        have hs1 : (4 : Fin 6).succAbove 1 = 1 := by decide
        have hs2 : (4 : Fin 6).succAbove 2 = 2 := by decide
        have hs3 : (4 : Fin 6).succAbove 3 = 3 := by decide
        have hs4 : (4 : Fin 6).succAbove 4 = 5 := by decide
        rw [hs0, hs1, hs2, hs3, hs4]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (5 : Fin 6).val = 5 from rfl,
          show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
      have hp4 : (4 : Fin 6).val = 4 := rfl
      simp only [hp4, beq_self_eq_true, ↓reduceIte]
      rw [hbits4]
      fin_cases i
      · change boolToZ2 c0 * (Pi.single (4 : Fin 6) (1 : ZMod 2) : Vec 6) ((4 : Fin 6).succAbove 0) +
            Fin.insertNth (α := fun _ => ZMod 2) (4 : Fin 6) _ (fin32ToVec y) ((4 : Fin 6).succAbove 0) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
      · change boolToZ2 c0 * (Pi.single (4 : Fin 6) (1 : ZMod 2) : Vec 6) ((4 : Fin 6).succAbove 1) +
            Fin.insertNth (α := fun _ => ZMod 2) (4 : Fin 6) _ (fin32ToVec y) ((4 : Fin 6).succAbove 1) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
      · change boolToZ2 c0 * (Pi.single (4 : Fin 6) (1 : ZMod 2) : Vec 6) ((4 : Fin 6).succAbove 2) +
            Fin.insertNth (α := fun _ => ZMod 2) (4 : Fin 6) _ (fin32ToVec y) ((4 : Fin 6).succAbove 2) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
      · change boolToZ2 c0 * (Pi.single (4 : Fin 6) (1 : ZMod 2) : Vec 6) ((4 : Fin 6).succAbove 3) +
            Fin.insertNth (α := fun _ => ZMod 2) (4 : Fin 6) _ (fin32ToVec y) ((4 : Fin 6).succAbove 3) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
      · change boolToZ2 c0 * (Pi.single (4 : Fin 6) (1 : ZMod 2) : Vec 6) (4 : Fin 6) +
            Fin.insertNth (α := fun _ => ZMod 2) (4 : Fin 6) _ (fin32ToVec y) (4 : Fin 6) =
            boolToZ2 (if (4 : Fin 6) = 4 then _ else _)
        simp only [Pi.single_eq_same, mul_one, Fin.insertNth_apply_same, ↓reduceIte]
        exact hpar_eq.symm
      · change boolToZ2 c0 * (Pi.single (4 : Fin 6) (1 : ZMod 2) : Vec 6) ((4 : Fin 6).succAbove 4) +
            Fin.insertNth (α := fun _ => ZMod 2) (4 : Fin 6) _ (fin32ToVec y) ((4 : Fin 6).succAbove 4) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
    · have hp : g0Pivot u = 5 := by simp [g0Pivot, h4]
      rw [hp]
      have hpar_eq : boolToZ2 (xor c0 (bitParity 6 u.val y.val)) =
          boolToZ2 c0 + ∑ j : Fin 5, fin64ToVec u ((5 : Fin 6).succAbove j) * fin32ToVec y j := by
        have hy5 : bit8 y.val 5 = false := by revert y; decide
        simp only [bitParity, List.range, List.range.loop, List.foldl, hy5,
          Bool.and_false, Bool.xor_false, Bool.false_xor, Fin.sum_univ_five,
          fin64ToVec, fin32ToVec, boolToZ2_xor, boolToZ2_and]
        have hs0 : (5 : Fin 6).succAbove 0 = 0 := by decide
        have hs1 : (5 : Fin 6).succAbove 1 = 1 := by decide
        have hs2 : (5 : Fin 6).succAbove 2 = 2 := by decide
        have hs3 : (5 : Fin 6).succAbove 3 = 3 := by decide
        have hs4 : (5 : Fin 6).succAbove 4 = 4 := by decide
        rw [hs0, hs1, hs2, hs3, hs4]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
          show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
          show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
      have hp5 : (5 : Fin 6).val = 5 := rfl
      simp only [hp5, show (5 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [hbits5]
      fin_cases i
      · change boolToZ2 c0 * (Pi.single (5 : Fin 6) (1 : ZMod 2) : Vec 6) ((5 : Fin 6).succAbove 0) +
            Fin.insertNth (α := fun _ => ZMod 2) (5 : Fin 6) _ (fin32ToVec y) ((5 : Fin 6).succAbove 0) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
      · change boolToZ2 c0 * (Pi.single (5 : Fin 6) (1 : ZMod 2) : Vec 6) ((5 : Fin 6).succAbove 1) +
            Fin.insertNth (α := fun _ => ZMod 2) (5 : Fin 6) _ (fin32ToVec y) ((5 : Fin 6).succAbove 1) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
      · change boolToZ2 c0 * (Pi.single (5 : Fin 6) (1 : ZMod 2) : Vec 6) ((5 : Fin 6).succAbove 2) +
            Fin.insertNth (α := fun _ => ZMod 2) (5 : Fin 6) _ (fin32ToVec y) ((5 : Fin 6).succAbove 2) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
      · change boolToZ2 c0 * (Pi.single (5 : Fin 6) (1 : ZMod 2) : Vec 6) ((5 : Fin 6).succAbove 3) +
            Fin.insertNth (α := fun _ => ZMod 2) (5 : Fin 6) _ (fin32ToVec y) ((5 : Fin 6).succAbove 3) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
      · change boolToZ2 c0 * (Pi.single (5 : Fin 6) (1 : ZMod 2) : Vec 6) ((5 : Fin 6).succAbove 4) +
            Fin.insertNth (α := fun _ => ZMod 2) (5 : Fin 6) _ (fin32ToVec y) ((5 : Fin 6).succAbove 4) = _
        rw [Fin.insertNth_apply_succAbove]; simp [fin32ToVec]
      · change boolToZ2 c0 * (Pi.single (5 : Fin 6) (1 : ZMod 2) : Vec 6) (5 : Fin 6) +
            Fin.insertNth (α := fun _ => ZMod 2) (5 : Fin 6) _ (fin32ToVec y) (5 : Fin 6) =
            boolToZ2 (if (5 : Fin 6) = 5 then _ else _)
        simp only [Pi.single_eq_same, mul_one, Fin.insertNth_apply_same, ↓reduceIte]
        exact hpar_eq.symm
  simp only [g0SubEval, rk1G0Bool, rk1G0, boolToZ2_xor, boolToZ2_and]
  rw [hvec 0, hvec 1, hvec 2, hvec 3, hvec 4, hvec 5]; rfl

/-- Pack a `Fin 32 → Bool` truth table into a single 32-bit `Nat` for instant kernel lookups! -/
def pack32 (f : Fin 32 → Bool) : Nat :=
  (List.finRange 32).foldl (fun acc y => if f y then acc ||| (1 <<< y.val) else acc) 0

lemma pack32_testBit (f : Fin 32 → Bool) (m : Fin 32) : (pack32 f).testBit m.val = f m := by
  have hfold : ∀ (l : List (Fin 32)) (acc : Nat),
      (l.foldl (fun a y => if f y then a ||| (1 <<< y.val) else a) acc).testBit m.val =
      (acc.testBit m.val || (m ∈ l && f m)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hma : m = a
      · subst hma
        by_cases hfm : f m = true
        · simp [hfm, Nat.testBit_or, Nat.testBit_shiftLeft]
        · simp [hfm]
      · have hne : a.val ≠ m.val := fun h => hma (Fin.ext h.symm)
        have hbit : (1 <<< a.val).testBit m.val = false := by
          rw [Nat.testBit_shiftLeft]; by_cases hle : a.val ≤ m.val
          · have hlt : 1 < 2 ^ (m.val - a.val) := Nat.one_lt_two_pow (by omega)
            simp [hle, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          · simp [hle]
        by_cases hfa : f a = true
        · simp [hfa, hma, Nat.testBit_or, hbit]
        · simp [hfa, hma]
  have := hfold (List.finRange 32) 0
  simpa [pack32, List.mem_finRange] using this

/-- Fast precomputed-TT basis-driven witness finder for `{w ⬝ᵥ y = cm}` on `Vec 5`! -/
def g0SubKills (u : Fin 64) (c0 : Bool) : Bool :=
  let tt := pack32 (g0SubEval u c0)
  let eval (m : Nat) : Bool := tt.testBit m
  let nonQuad := (List.finRange 5).any fun i =>
    (List.finRange 5).any fun j =>
      (List.finRange 5).any fun k =>
        let di := 1 <<< i.val; let dj := 1 <<< j.val; let dk := 1 <<< k.val
        xor (xor (xor (eval 0) (eval di)) (xor (eval dj) (eval (di ^^^ dj))))
            (xor (xor (eval dk) (eval (di ^^^ dk))) (xor (eval (dj ^^^ dk)) (eval (di ^^^ dj ^^^ dk))))
  let noAffHyp := (List.finRange 32).all fun w =>
    if w.val == 0 then true
    else
      let p : Nat :=
        if bit8 w.val 0 then 0 else if bit8 w.val 1 then 1 else if bit8 w.val 2 then 2
        else if bit8 w.val 3 then 3 else 4
      let fv (a : Nat) : Nat := if a < p then a else a + 1
      let bv (a : Nat) : Nat :=
        let fa := fv a
        if bit8 w.val fa then (1 <<< fa) ^^^ (1 <<< p) else (1 <<< fa)
      let b0 := bv 0; let b1 := bv 1; let b2 := bv 2; let b3 := bv 3
      let basis : List (Nat × Nat) := [(b0, b1), (b0, b2), (b0, b3), (b1, b2), (b1, b3), (b2, b3)]
      ([false, true] : List Bool).all fun cm =>
        let base := if cm then (1 <<< p) else 0
        basis.any fun (d1, d2) =>
          (bitParity 5 w.val d1 == false) && (bitParity 5 w.val d2 == false) &&
          (List.finRange 16).any fun z =>
            let y0 := base ^^^
              (if bit8 z.val 0 then b0 else 0) ^^^ (if bit8 z.val 1 then b1 else 0) ^^^
              (if bit8 z.val 2 then b2 else 0) ^^^ (if bit8 z.val 3 then b3 else 0)
            (y0 < 32) && (d1 < 32) && (d2 < 32) && (bitParity 5 w.val y0 == cm) &&
            xor (xor (eval y0) (eval (y0 ^^^ d1)))
                (xor (eval (y0 ^^^ d2)) (eval (y0 ^^^ d1 ^^^ d2)))
  nonQuad && noAffHyp

lemma g0SubKills_block1 : (List.finRange 16).all (fun k =>
    let u : Fin 64 := ⟨16 + k.val, by omega⟩; g0SubKills u false || g0SubKills u true) = true := by decide

lemma g0SubKills_block2 : (List.finRange 16).all (fun k =>
    let u : Fin 64 := ⟨32 + k.val, by omega⟩; g0SubKills u false || g0SubKills u true) = true := by decide

lemma g0SubKills_block3 : (List.finRange 16).all (fun k =>
    let u : Fin 64 := ⟨48 + k.val, by omega⟩; g0SubKills u false || g0SubKills u true) = true := by decide

lemma g0SubKills_all_hi : ∀ u : Fin 64, 16 ≤ u.val →
    (g0SubKills u false || g0SubKills u true) = true := by
  intro u hu
  by_cases h32 : u.val < 32
  · have h := List.all_eq_true.mp g0SubKills_block1 ⟨u.val - 16, by omega⟩ (List.mem_finRange _)
    have heq : (⟨16 + (u.val - 16), by omega⟩ : Fin 64) = u := Fin.ext (by dsimp; omega)
    dsimp only at h; rw [heq] at h; exact h
  · by_cases h48 : u.val < 48
    · have h := List.all_eq_true.mp g0SubKills_block2 ⟨u.val - 32, by omega⟩ (List.mem_finRange _)
      have heq : (⟨32 + (u.val - 32), by omega⟩ : Fin 64) = u := Fin.ext (by dsimp; omega)
      dsimp only at h; rw [heq] at h; exact h
    · have h := List.all_eq_true.mp g0SubKills_block3 ⟨u.val - 48, by omega⟩ (List.mem_finRange _)
      have heq : (⟨48 + (u.val - 48), by omega⟩ : Fin 64) = u := Fin.ext (by dsimp; omega)
      dsimp only at h; rw [heq] at h; exact h

/-- Soundness of `g0SubKills`: if `g0SubKills u c0 = true`, then `rk1G0 ∘ g0Embed u c0` has `MC ≥ 3`! -/
lemma g0SubKills_sound (u : Fin 64) (c0 : Bool) (hk : g0SubKills u c0 = true)
    (C : MCCircuit 5 1)
    (hC : C.computes (fun _ y => rk1G0 (g0EmbedShift u c0 + g0EmbedLin u y))) :
    ¬ C.mcSize ≤ 2 := by
  intro hsz
  let f : BFun 5 := fun y => rk1G0 (g0EmbedShift u c0 + g0EmbedLin u y)
  have hf_eq : ∀ y : Fin 32, f (fin32ToVec y) = boolToZ2 ((pack32 (g0SubEval u c0)).testBit y.val) :=
    fun y => by rw [pack32_testBit]; exact (g0SubEval_eq u c0 y).symm
  have hfin_xor : ∀ (a b : Fin 32),
      fin32ToVec ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt⟩ = fin32ToVec a + fin32ToVec b := by
    intro a b; ext idx; simp only [fin32ToVec, bit8, Pi.add_apply, Nat.testBit_xor, boolToZ2_xor]
  dsimp only [g0SubKills] at hk
  rw [Bool.and_eq_true] at hk
  rcases hk with ⟨hnq_b, haff_b⟩
  -- 1. `¬ IsQuad f`!
  have hnq : ¬ IsQuad f := by
    intro hqf
    rw [List.any_eq_true] at hnq_b
    rcases hnq_b with ⟨i, _, hnq_b⟩
    rw [List.any_eq_true] at hnq_b
    rcases hnq_b with ⟨j, _, hnq_b⟩
    rw [List.any_eq_true] at hnq_b
    rcases hnq_b with ⟨k, _, hbit⟩
    have h0 := congr_fun (hqf (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)) 0
    simp only [f2Deriv, Pi.zero_apply, zero_add] at h0
    have hvec_e : ∀ a : Fin 5, Pi.single a (1 : ZMod 2) = fin32ToVec ⟨1 <<< a.val, by
        have := a.isLt; interval_cases a.val <;> decide⟩ := by
      intro a; ext b; fin_cases a <;> fin_cases b <;> decide
    have h0v : (0 : Vec 5) = fin32ToVec ⟨0, by decide⟩ := by ext idx; simp [fin32ToVec, bit8, boolToZ2]
    set di : Fin 32 := ⟨1 <<< i.val, by have := i.isLt; interval_cases i.val <;> decide⟩
    set dj : Fin 32 := ⟨1 <<< j.val, by have := j.isLt; interval_cases j.val <;> decide⟩
    set dk : Fin 32 := ⟨1 <<< k.val, by have := k.isLt; interval_cases k.val <;> decide⟩
    have hsum : f 0 + f (fin32ToVec di) + (f (fin32ToVec dj) + f (fin32ToVec di + fin32ToVec dj)) +
        (f (fin32ToVec dk) + f (fin32ToVec di + fin32ToVec dk) +
          (f (fin32ToVec dj + fin32ToVec dk) + f (fin32ToVec di + fin32ToVec dj + fin32ToVec dk))) = 0 := by
      rw [← hvec_e i, ← hvec_e j, ← hvec_e k]
      rw [← h0]; ring
    rw [h0v, ← hfin_xor di dj, ← hfin_xor di dk, ← hfin_xor dj dk, ← hfin_xor _ dk] at hsum
    rw [hf_eq, hf_eq, hf_eq, hf_eq, hf_eq, hf_eq, hf_eq, hf_eq] at hsum
    simp only [← boolToZ2_xor] at hsum
    change boolToZ2 _ = 0 at hsum
    rw [hbit] at hsum; exact one_ne_zero hsum
  -- 2. Apply `mc2_cubic_has_affine_hyperplane` to get `(w, cm, aff)`!
  rcases mc2_cubic_has_affine_hyperplane hnq C hC hsz with ⟨w, cm, aff, hwne, haff, hfeq⟩
  let wf : Fin 32 := vecToFin32 w
  have hwf_ne : wf.val ≠ 0 := by
    intro h0; apply hwne
    rw [← fin32ToVec_vecToFin32 w]
    have hwf0 : wf = 0 := Fin.ext h0
    change fin32ToVec wf = 0
    rw [hwf0]; ext idx; simp [fin32ToVec, bit8, boolToZ2]
  let cmb : Bool := if cm = 0 then false else true
  have hcmb : boolToZ2 cmb = cm := by
    rcases zmod2_eq_zero_or_one cm with rfl | rfl <;> rfl
  have hw_check := List.all_eq_true.mp haff_b wf (List.mem_finRange wf)
  simp only [beq_iff_eq, hwf_ne, ↓reduceIte] at hw_check
  have hcm_check := List.all_eq_true.mp hw_check cmb (by cases cmb <;> simp)
  rw [List.any_eq_true] at hcm_check
  rcases hcm_check with ⟨⟨d1n, d2n⟩, _, hcm_check⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hcm_check
  rcases hcm_check with ⟨⟨hpar1, hpar2⟩, hz_any⟩
  rw [List.any_eq_true] at hz_any
  rcases hz_any with ⟨z, _, hz_ok⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz_ok
  rcases hz_ok with ⟨⟨⟨⟨hy0lt, hd1lt⟩, hd2lt⟩, hpar0⟩, hodd⟩
  set y0 : Fin 32 := ⟨_, hy0lt⟩
  set d1 : Fin 32 := ⟨d1n, hd1lt⟩
  set d2 : Fin 32 := ⟨d2n, hd2lt⟩
  have hy0_p : w ⬝ᵥ fin32ToVec y0 = cm := by
    have h := bitParity5_eq_dot wf y0
    rw [hpar0, fin32ToVec_vecToFin32] at h; exact h.symm.trans hcmb
  have hd1_p : w ⬝ᵥ fin32ToVec d1 = 0 := by
    have h := bitParity5_eq_dot wf d1
    rw [hpar1, fin32ToVec_vecToFin32] at h; exact h.symm
  have hd2_p : w ⬝ᵥ fin32ToVec d2 = 0 := by
    have h := bitParity5_eq_dot wf d2
    rw [hpar2, fin32ToVec_vecToFin32] at h; exact h.symm
  let p0 := fin32ToVec y0
  let p1 := fin32ToVec y0 + fin32ToVec d1
  let p2 := fin32ToVec y0 + fin32ToVec d2
  let p3 := fin32ToVec y0 + fin32ToVec d1 + fin32ToVec d2
  have h4sum : f p0 + f p1 + (f p2 + f p3) = 0 := by
    rw [hfeq p0 hy0_p,
        hfeq p1 (by simp [p1, dotProduct_add, hy0_p, hd1_p]),
        hfeq p2 (by simp [p2, dotProduct_add, hy0_p, hd2_p]),
        hfeq p3 (by simp [p3, dotProduct_add, hy0_p, hd1_p, hd2_p])]
    rcases haff with ⟨ca, ua, hua⟩
    simp only [hua, p0, p1, p2, p3, dotProduct_add]
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc _ = 2 * (2 * ca + 2 * (ua ⬝ᵥ fin32ToVec y0) + ua ⬝ᵥ fin32ToVec d1 + ua ⬝ᵥ fin32ToVec d2) := by ring
      _ = 0 := by rw [h2, zero_mul]
  have h4eq : f p0 + f p1 + (f p2 + f p3) = boolToZ2 (xor (xor ((pack32 (g0SubEval u c0)).testBit y0.val)
      ((pack32 (g0SubEval u c0)).testBit (y0.val ^^^ d1.val)))
      (xor ((pack32 (g0SubEval u c0)).testBit (y0.val ^^^ d2.val))
      ((pack32 (g0SubEval u c0)).testBit (y0.val ^^^ d1.val ^^^ d2.val)))) := by
    simp only [p0, p1, p2, p3, ← hfin_xor, hf_eq, boolToZ2_xor]
  rw [h4eq, hodd] at h4sum
  exact one_ne_zero h4sum

/-- Reusable Gate-0 Affine-Substitution Eliminator: if `C` has `0 < C.mcSize` and either
`gateLhsAff 0` or `gateRhsAff 0` has constant dot product with `x0 + A y`, then Gate 0 of
`C.substAffine x0 A` is affine, so `circuit_elim_redundant_gate` drops `mcSize` by `1`! -/
lemma substAffine_elim_gate0 {n n' m : ℕ} {F : Fin m → BFun n}
    (C : MCCircuit n m) (hC : C.computes F) (hpos : 0 < C.mcSize)
    (x0 : Vec n) (A : Vec n' →ₗ[ZMod 2] Vec n)
    (hconst : (∃ c0 : ZMod 2, ∀ y : Vec n', (C.program.gateLhsAff ⟨0, hpos⟩).mask ⬝ᵥ (x0 + A y) = c0) ∨
              (∃ c0 : ZMod 2, ∀ y : Vec n', (C.program.gateRhsAff ⟨0, hpos⟩).mask ⬝ᵥ (x0 + A y) = c0)) :
    ∃ C' : MCCircuit n' m, C'.mcSize = C.mcSize - 1 ∧ C'.computes (fun j y => F j (x0 + A y)) := by
  rcases C with ⟨g, P, out⟩
  dsimp only at hC hpos hconst ⊢
  obtain ⟨k', rfl⟩ : ∃ k', g = k' + 1 := ⟨g - 1, by omega⟩
  let t0 : Fin (k' + 1) := ⟨0, Nat.zero_lt_succ k'⟩
  let C1 : MCCircuit n' m := (⟨k' + 1, P, out⟩ : MCCircuit n m).substAffine x0 A
  have hC1_comp : C1.computes (fun j y => F j (x0 + A y)) :=
    MCCircuit.substAffine_computes x0 A ⟨k' + 1, P, out⟩ hC
  have hgate0_eq : ∀ y : Vec n', C1.program.gateFun t0 y = P.gateFun t0 (x0 + A y) :=
    fun y => P.substAffine_allWires_gate x0 A y t0
  have hgate0_aff : IsAffine (C1.program.gateFun t0) := by
    have hL_aff : IsAffine (fun y => P.gateLhs t0 (x0 + A y)) :=
      isAffine_comp_affine x0 A (wireSpan_zero_isAffine P _ (gateLhs_mem_wireSpan P t0))
    have hR_aff : IsAffine (fun y => P.gateRhs t0 (x0 + A y)) :=
      isAffine_comp_affine x0 A (wireSpan_zero_isAffine P _ (gateRhs_mem_wireSpan P t0))
    rcases hconst with ⟨c0, hdot⟩ | ⟨c0, hdot⟩
    · have heq : C1.program.gateFun t0 =
          ((P.gateLhsAff t0).const + c0) • (fun y => P.gateRhs t0 (x0 + A y)) := by
        ext y; rw [hgate0_eq y, P.gateFun_eq_mul, Pi.mul_apply, P.gateLhs_eq_aff t0]
        change ((P.gateLhsAff t0).const + (∑ i : Fin n, (P.gateLhsAff t0).mask (Fin.castAdd 0 i) * (x0 + A y) i) +
          ∑ j : Fin 0, _) * _ = _
        rw [Fin.sum_univ_zero, add_zero]
        have hd : (∑ i : Fin n, (P.gateLhsAff t0).mask (Fin.castAdd 0 i) * (x0 + A y) i) = c0 := hdot y
        rw [hd]; rfl
      rw [heq]; exact isAffine_smul _ hR_aff
    · have heq : C1.program.gateFun t0 =
          ((P.gateRhsAff t0).const + c0) • (fun y => P.gateLhs t0 (x0 + A y)) := by
        ext y; rw [hgate0_eq y, P.gateFun_eq_mul, Pi.mul_apply, P.gateRhs_eq_aff t0]
        change _ * ((P.gateRhsAff t0).const + (∑ i : Fin n, (P.gateRhsAff t0).mask (Fin.castAdd 0 i) * (x0 + A y) i) +
          ∑ j : Fin 0, _) = _
        rw [Fin.sum_univ_zero, add_zero]
        have hd : (∑ i : Fin n, (P.gateRhsAff t0).mask (Fin.castAdd 0 i) * (x0 + A y) i) = c0 := hdot y
        rw [hd, mul_comm]; rfl
      rw [heq]; exact isAffine_smul _ hL_aff
  have hred : C1.program.gateFun t0 ∈ wireSpan C1.program 0 := Submodule.mem_sup_left hgate0_aff
  rcases circuit_elim_redundant_gate C1 rfl hC1_comp t0 hred with ⟨C', hC'sz, hC'comp⟩
  exact ⟨C', by omega, hC'comp⟩

/-- **Headline Helper:** `MC(rk1G0) ≥ 4` (unrestricted over `𝔽₂`). -/
theorem mc_rk1G0_ge_4 (C : MCCircuit 6 1) (hC : C.computes (fun _ => rk1G0)) : 4 ≤ C.mcSize := by
  by_contra hlt
  have hsz : C.mcSize ≤ 3 := by omega
  let F₀ : BFun 4 := fun x => x 3 * x 0
  let T : Fin 2 → BFun 4 := ![fun x => x 2 * x 1, fun x => x 2 * x 0]
  have hlin : ∀ (x : Vec 4) (z : Vec 2), rk1G0 (Fin.append x z) = F₀ x + ∑ t : Fin 2, z t * T t x := by
    intro x z
    simp only [rk1G0, F₀, T, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hx0 : Fin.append x z (0 : Fin 6) = x 0 := Fin.append_left x z 0
    have hx1 : Fin.append x z (1 : Fin 6) = x 1 := Fin.append_left x z 1
    have hx2 : Fin.append x z (2 : Fin 6) = x 2 := Fin.append_left x z 2
    have hx3 : Fin.append x z (3 : Fin 6) = x 3 := Fin.append_left x z 3
    have hz0 : Fin.append x z (4 : Fin 6) = z 0 := Fin.append_right x z 0
    have hz1 : Fin.append x z (5 : Fin 6) = z 1 := Fin.append_right x z 1
    rw [hx0, hx1, hx2, hx3, hz0, hz1]; ring
  have hT : IsHomogSpan T := by
    refine ⟨fun t => by fin_cases t <;> exact isQuad_mul_of_isAffine (isAffine_coord _) (isAffine_coord _),
      ?_, ?_⟩
    · intro v hv hpm
      have h0 := zmod2_eq_zero_or_one (v 0); have h1 := zmod2_eq_zero_or_one (v 1)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · apply hv; ext i; fin_cases i <;> assumption
      · have h20 := congr_fun (congr_fun hpm 2) 0
        simp [polarMat, polarForm, T, Fin.sum_univ_two, h0, h1] at h20
      · have h21 := congr_fun (congr_fun hpm 2) 1
        simp [polarMat, polarForm, T, Fin.sum_univ_two, h0, h1] at h21
      · have h20 := congr_fun (congr_fun hpm 2) 0
        simp [polarMat, polarForm, T, Fin.sum_univ_two, h0, h1] at h20
    · intro v hv _
      refine ⟨Pi.single 2 1, v 0 • Pi.single 1 1 + v 1 • Pi.single 0 1,
        by intro h; have := congr_fun h 2; simp at this, ?_, ?_, ?_⟩
      · intro h; apply hv; ext i; fin_cases i
        · have := congr_fun h 1; simp at this; exact this
        · have := congr_fun h 0; simp at this; exact this
      · intro h; have := congr_fun h 2; simp at this
      · ext x; simp [T, Fin.sum_univ_two, dotProduct, Fin.sum_univ_four, Pi.single_apply]; ring
  rcases no_pure_x_gate_of_homog_z_coeffs 2 (le_refl 2) F₀ T hlin hT C hC hsz with ⟨h0pos, xw, zw, hdep⟩
  let t0 : Fin C.mcSize := ⟨0, h0pos⟩
  have hmask : (C.program.gateLhsAff t0).mask 4 = 1 ∨ (C.program.gateLhsAff t0).mask 5 = 1 ∨
      (C.program.gateRhsAff t0).mask 4 = 1 ∨ (C.program.gateRhsAff t0).mask 5 = 1 := by
    by_contra hall; push Not at hall
    have hL4 : (C.program.gateLhsAff t0).mask 4 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.1
    have hL5 : (C.program.gateLhsAff t0).mask 5 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.2.1
    have hR4 : (C.program.gateRhsAff t0).mask 4 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.2.2.1
    have hR5 : (C.program.gateRhsAff t0).mask 5 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.2.2.2
    apply hdep
    rw [C.program.gateFun_eq_mul t0, Pi.mul_apply, Pi.mul_apply,
      C.program.gateLhs_eq_aff t0, C.program.gateLhs_eq_aff t0,
      C.program.gateRhs_eq_aff t0, C.program.gateRhs_eq_aff t0]
    have hsum0 : ∀ (L : MCAffine 6) (v : Vec 6),
        (L.const + (∑ i : Fin 6, L.mask (Fin.castAdd 0 i) * v i) +
          ∑ j : Fin 0, L.mask (Fin.natAdd 6 j) * C.program.allWires v (Fin.natAdd 6 ⟨j.val, by omega⟩)) =
        L.const + L.mask 0 * v 0 + L.mask 1 * v 1 + L.mask 2 * v 2 + L.mask 3 * v 3 +
          L.mask 4 * v 4 + L.mask 5 * v 5 := by
      intro L v; rw [Fin.sum_univ_zero, add_zero, Fin.sum_univ_six]; simp [add_assoc]
    change ((((C.program.gateLhsAff t0).const + _ + _) * ((C.program.gateRhsAff t0).const + _ + _))) =
           ((((C.program.gateLhsAff t0).const + _ + _) * ((C.program.gateRhsAff t0).const + _ + _)))
    rw [hsum0, hsum0, hsum0, hsum0, hL4, hL5, hR4, hR5]
    have h0 : Fin.append xw zw (0 : Fin 6) = Fin.append xw (0 : Vec 2) (0 : Fin 6) :=
      (Fin.append_left xw zw 0).trans (Fin.append_left xw (0 : Vec 2) 0).symm
    have h1 : Fin.append xw zw (1 : Fin 6) = Fin.append xw (0 : Vec 2) (1 : Fin 6) :=
      (Fin.append_left xw zw 1).trans (Fin.append_left xw (0 : Vec 2) 1).symm
    have h2 : Fin.append xw zw (2 : Fin 6) = Fin.append xw (0 : Vec 2) (2 : Fin 6) :=
      (Fin.append_left xw zw 2).trans (Fin.append_left xw (0 : Vec 2) 2).symm
    have h3 : Fin.append xw zw (3 : Fin 6) = Fin.append xw (0 : Vec 2) (3 : Fin 6) :=
      (Fin.append_left xw zw 3).trans (Fin.append_left xw (0 : Vec 2) 3).symm
    simp only [zero_mul, add_zero, h0, h1, h2, h3]
  have hkill_mask : ∀ (v : Vec 6), (v 4 = 1 ∨ v 5 = 1) →
      (∀ (c0 : Bool), ∃ C' : MCCircuit 5 1, C'.mcSize = C.mcSize - 1 ∧
        C'.computes (fun _ y => rk1G0 (g0EmbedShift (vecToFin64 v) c0 + g0EmbedLin (vecToFin64 v) y))) →
      False := by
    intro v hv hsub
    let u : Fin 64 := vecToFin64 v
    have hu16 : 16 ≤ u.val := by
      dsimp only [u, vecToFin64]
      rcases hv with h4 | h5
      · rw [h4]; change 16 ≤ _ + 16 * 1 + _; omega
      · rw [h5]; change 16 ≤ _ + 32 * 1; omega
    have hk := g0SubKills_all_hi u hu16
    rw [Bool.or_eq_true] at hk
    rcases hk with hk0 | hk1
    · rcases hsub false with ⟨C', hC'sz, hC'comp⟩
      exact g0SubKills_sound u false hk0 C' hC'comp (by omega)
    · rcases hsub true with ⟨C', hC'sz, hC'comp⟩
      exact g0SubKills_sound u true hk1 C' hC'comp (by omega)
  rcases hmask with h | h | h | h
  · exact hkill_mask (C.program.gateLhsAff t0).mask (Or.inl h) fun c0 =>
      substAffine_elim_gate0 C hC h0pos (g0EmbedShift _ c0) (g0EmbedLin _)
        (Or.inl ⟨boolToZ2 c0, fun y => by
          have := g0Embed_dot (vecToFin64 (C.program.gateLhsAff t0).mask) (by
            dsimp only [vecToFin64]; rw [h]; change 16 ≤ _ + 16 * 1 + _; omega) c0 y
          rwa [fin64ToVec_vecToFin64] at this⟩)
  · exact hkill_mask (C.program.gateLhsAff t0).mask (Or.inr h) fun c0 =>
      substAffine_elim_gate0 C hC h0pos (g0EmbedShift _ c0) (g0EmbedLin _)
        (Or.inl ⟨boolToZ2 c0, fun y => by
          have := g0Embed_dot (vecToFin64 (C.program.gateLhsAff t0).mask) (by
            dsimp only [vecToFin64]; rw [h]; change 16 ≤ _ + 32 * 1; omega) c0 y
          rwa [fin64ToVec_vecToFin64] at this⟩)
  · exact hkill_mask (C.program.gateRhsAff t0).mask (Or.inl h) fun c0 =>
      substAffine_elim_gate0 C hC h0pos (g0EmbedShift _ c0) (g0EmbedLin _)
        (Or.inr ⟨boolToZ2 c0, fun y => by
          have := g0Embed_dot (vecToFin64 (C.program.gateRhsAff t0).mask) (by
            dsimp only [vecToFin64]; rw [h]; change 16 ≤ _ + 16 * 1 + _; omega) c0 y
          rwa [fin64ToVec_vecToFin64] at this⟩)
  · exact hkill_mask (C.program.gateRhsAff t0).mask (Or.inr h) fun c0 =>
      substAffine_elim_gate0 C hC h0pos (g0EmbedShift _ c0) (g0EmbedLin _)
        (Or.inr ⟨boolToZ2 c0, fun y => by
          have := g0Embed_dot (vecToFin64 (C.program.gateRhsAff t0).mask) (by
            dsimp only [vecToFin64]; rw [h]; change 16 ≤ _ + 32 * 1; omega) c0 y
          rwa [fin64ToVec_vecToFin64] at this⟩)


/-! ### Fast 64-bit SWAR `mc3_6var_obstruction` Refuter & Exact Proof of `MC(det₃|_{a=0}) ≥ 6` -/

/-- Pack a `Fin 64 → Bool` truth table into a 64-bit `Nat`. -/
def pack64 (f : Fin 64 → Bool) : Nat :=
  (List.finRange 64).foldl (fun acc x => if f x then acc ||| (1 <<< x.val) else acc) 0

lemma pack64_testBit (f : Fin 64 → Bool) (m : Fin 64) : (pack64 f).testBit m.val = f m := by
  have hfold : ∀ (l : List (Fin 64)) (acc : Nat),
      (l.foldl (fun a y => if f y then a ||| (1 <<< y.val) else a) acc).testBit m.val =
      (acc.testBit m.val || (m ∈ l && f m)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hma : m = a
      · subst hma
        by_cases hfm : f m = true
        · simp [hfm, Nat.testBit_or, Nat.testBit_shiftLeft]
        · simp [hfm]
      · have hne : a.val ≠ m.val := fun h => hma (Fin.ext h.symm)
        have hbit : (1 <<< a.val).testBit m.val = false := by
          rw [Nat.testBit_shiftLeft]; by_cases hle : a.val ≤ m.val
          · have hlt : 1 < 2 ^ (m.val - a.val) := Nat.one_lt_two_pow (by omega)
            simp [hle, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
          · simp [hle]
        by_cases hfa : f a = true
        · simp [hfa, hma, Nat.testBit_or, hbit]
        · simp [hfa, hma]
  have := hfold (List.finRange 64) 0
  simpa [pack64, List.mem_finRange] using this

/-- SWAR bit-swap masks for 6-variable Boolean truth tables (`Fin 64`). -/
def swarLoMask : Fin 6 → Nat
  | 0 => 0x5555555555555555
  | 1 => 0x3333333333333333
  | 2 => 0x0F0F0F0F0F0F0F0F
  | 3 => 0x00FF00FF00FF00FF
  | 4 => 0x0000FFFF0000FFFF
  | 5 => 0x00000000FFFFFFFF

def swarHiMask (k : Fin 6) : Nat := (swarLoMask k) <<< (1 <<< k.val)

def swapBit6 (t : Nat) (k : Fin 6) : Nat :=
  let d := 1 <<< k.val
  ((t &&& swarLoMask k) <<< d) ||| ((t &&& swarHiMask k) >>> d)

lemma swapBit6_testBit (t : Nat) (k : Fin 6) (m : Fin 64) :
    (swapBit6 t k).testBit m.val = t.testBit (m.val ^^^ (1 <<< k.val)) := by
  have hlo : ∀ (k : Fin 6) (m : Fin 64), m.val.testBit k.val = false →
      m.val + (1 <<< k.val) = m.val ^^^ (1 <<< k.val) ∧
      (swarHiMask k).testBit (m.val + (1 <<< k.val)) = true ∧
      (1 <<< k.val ≤ m.val → (swarLoMask k).testBit (m.val - (1 <<< k.val)) = false) := by decide
  have hhi : ∀ (k : Fin 6) (m : Fin 64), m.val.testBit k.val = true →
      (1 <<< k.val) ≤ m.val ∧
      m.val - (1 <<< k.val) = m.val ^^^ (1 <<< k.val) ∧
      (swarLoMask k).testBit (m.val - (1 <<< k.val)) = true ∧
      (swarHiMask k).testBit (m.val + (1 <<< k.val)) = false := by decide
  simp only [swapBit6, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
  rw [Nat.add_comm (1 <<< k.val) m.val]
  cases htk : m.val.testBit k.val
  · rcases hlo k m htk with ⟨hadd, hhi1, hlo0⟩
    rw [← hadd, hhi1, Bool.and_true]
    by_cases hle : 1 <<< k.val ≤ m.val
    · simp [hle, hlo0 hle]
    · simp [hle]
  · rcases hhi k m htk with ⟨hle, hsub, hlo1, hhi0⟩
    rw [← hsub, hlo1, hhi0]
    simp [hle]

/-- O(1) SWAR coordinate shift `x ↦ f(x ⊕ h)` on a 64-bit truth table `t`. -/
def shift6Nat (t : Nat) (h : Nat) : Nat :=
  let t0 := if h.testBit 0 then swapBit6 t 0 else t
  let t1 := if h.testBit 1 then swapBit6 t0 1 else t0
  let t2 := if h.testBit 2 then swapBit6 t1 2 else t1
  let t3 := if h.testBit 3 then swapBit6 t2 3 else t2
  let t4 := if h.testBit 4 then swapBit6 t3 4 else t3
  if h.testBit 5 then swapBit6 t4 5 else t4

lemma shift6Nat_testBit (t : Nat) (h m : Fin 64) :
    (shift6Nat t h.val).testBit m.val = t.testBit (m.val ^^^ h.val) := by
  have hstep : ∀ (s : Nat) (k : Fin 6) (x : Fin 64),
      ((if h.val.testBit k.val then swapBit6 s k else s)).testBit x.val =
      s.testBit (x.val ^^^ (if h.val.testBit k.val then 1 <<< k.val else 0)) := by
    intro s k x; cases h.val.testBit k.val <;> simp [swapBit6_testBit]
  have hfin : ∀ (x : Fin 64) (k : Fin 6),
      (x.val ^^^ (if h.val.testBit k.val then 1 <<< k.val else 0)) < 64 := by
    intro x k; cases h.val.testBit k.val
    · simp
    · exact Nat.xor_lt_two_pow (n := 6) x.isLt (by have := k.isLt; interval_cases k.val <;> decide)
  let s0 := if h.val.testBit 0 then swapBit6 t 0 else t
  let s1 := if h.val.testBit 1 then swapBit6 s0 1 else s0
  let s2 := if h.val.testBit 2 then swapBit6 s1 2 else s1
  let s3 := if h.val.testBit 3 then swapBit6 s2 3 else s2
  let s4 := if h.val.testBit 4 then swapBit6 s3 4 else s3
  let m5 : Fin 64 := ⟨m.val ^^^ (if h.val.testBit (5 : Fin 6).val then 1 <<< (5 : Fin 6).val else 0), hfin m 5⟩
  let m4 : Fin 64 := ⟨m5.val ^^^ (if h.val.testBit (4 : Fin 6).val then 1 <<< (4 : Fin 6).val else 0), hfin m5 4⟩
  let m3 : Fin 64 := ⟨m4.val ^^^ (if h.val.testBit (3 : Fin 6).val then 1 <<< (3 : Fin 6).val else 0), hfin m4 3⟩
  let m2 : Fin 64 := ⟨m3.val ^^^ (if h.val.testBit (2 : Fin 6).val then 1 <<< (2 : Fin 6).val else 0), hfin m3 2⟩
  let m1 : Fin 64 := ⟨m2.val ^^^ (if h.val.testBit (1 : Fin 6).val then 1 <<< (1 : Fin 6).val else 0), hfin m2 1⟩
  have hxor_eq : ∀ (h m : Fin 64),
      ((((((m.val ^^^ (if h.val.testBit 5 then 1 <<< 5 else 0)) ^^^
        (if h.val.testBit 4 then 1 <<< 4 else 0)) ^^^
        (if h.val.testBit 3 then 1 <<< 3 else 0)) ^^^
        (if h.val.testBit 2 then 1 <<< 2 else 0)) ^^^
        (if h.val.testBit 1 then 1 <<< 1 else 0)) ^^^
        (if h.val.testBit 0 then 1 <<< 0 else 0)) = m.val ^^^ h.val := by decide
  calc (shift6Nat t h.val).testBit m.val
      = s4.testBit m5.val := hstep s4 5 m
    _ = s3.testBit m4.val := hstep s3 4 m5
    _ = s2.testBit m3.val := hstep s2 3 m4
    _ = s1.testBit m2.val := hstep s1 2 m3
    _ = s0.testBit m1.val := hstep s0 1 m2
    _ = t.testBit (m1.val ^^^ (if h.val.testBit (0 : Fin 6).val then 1 <<< (0 : Fin 6).val else 0)) := hstep t 0 m1
    _ = t.testBit (m.val ^^^ h.val) := congrArg t.testBit (hxor_eq h m)

/-- O(1) SWAR directional derivative `D_h t` on a 64-bit truth table. -/
def deriv6Nat (t : Nat) (h : Nat) : Nat := t ^^^ shift6Nat t h

lemma deriv6Nat_testBit (t : Nat) (h m : Fin 64) :
    (deriv6Nat t h.val).testBit m.val = xor (t.testBit m.val) (t.testBit (m.val ^^^ h.val)) := by
  simp only [deriv6Nat, Nat.testBit_xor, shift6Nat_testBit]

/-- 15 upper-triangular pairs `(i, j)` with `i < j < 6`. -/
def pairs6 : List (Fin 6 × Fin 6) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- 15 4-subsets `(a, b, c, d)` of `Fin 6` for `pf4` rank-≥-4 certification. -/
def quads6 : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,4),(0,2,3,5),
   (0,2,4,5),(0,3,4,5),(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5)]

/-- 20 3-subsets `(i, j, k)` of `Fin 6` for non-quadraticity certification. -/
def triples6 : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
   (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]

/-- Polar matrix entry `(i, j)` directly from 64-bit truth table `q`. -/
def polEntry6 (q : Nat) (i j : Fin 6) : Bool :=
  let ei := 1 <<< i.val; let ej := 1 <<< j.val
  xor (xor (q.testBit (ei ^^^ ej)) (q.testBit ei)) (xor (q.testBit ej) (q.testBit 0))

/-- Pack the 15 upper-triangular entries of `polarMat q` into a 15-bit `Nat`. -/
def polBits6 (q : Nat) : Nat :=
  (List.range 15).foldl (fun acc idx =>
    match pairs6[idx]? with
    | some (i, j) => if polEntry6 q i j then acc ||| (1 <<< idx) else acc
    | none => acc) 0

/-- Check if `q` has `pf4 = 1` on some 4-subset (certifying `quadRank q ≥ 4`). -/
def hasPf4_6 (q : Nat) : Bool :=
  quads6.any fun (a, b, c, d) =>
    xor (xor (polEntry6 q a b && polEntry6 q c d) (polEntry6 q a c && polEntry6 q b d))
        (polEntry6 q a d && polEntry6 q b c)

/-- 64-bit all-ones mask. -/
def mask64 : Nat := 0xFFFFFFFFFFFFFFFF

/-- Fast 6-var `mc3_6var_obstruction` refuter on a packed 64-bit truth table `tt`. -/
def mc3StrictKills (tt : Nat) : Bool :=
  let noLin := (List.finRange 64).all fun h =>
    if h.val == 0 then true else polBits6 (deriv6Nat tt h.val) != 0
  let noObs := (List.finRange 64).all fun h1 =>
    if h1.val == 0 then true
    else
      let d1 := deriv6Nat tt h1.val
      let d10 := d1.testBit 0
      (List.finRange 64).all fun h2 =>
        let h3 := h1.val ^^^ h2.val
        if h2.val <= h1.val || h3 <= h2.val then true
        else if d1.testBit h2.val == d10 then true
        else if deriv6Nat d1 h2.val != mask64 then true
        else
          let d2 := deriv6Nat tt h2.val
          let d3 := deriv6Nat tt h3
          let r1 := !hasPf4_6 d1
          let r2 := !hasPf4_6 d2
          let r3 := !hasPf4_6 d3
          if (!r1 && !r2) || (!r1 && !r3) || (!r2 && !r3) then true
          else
            let p1 := polBits6 d1; let p2 := polBits6 d2
            ([(false,false),(false,true),(true,false),(true,true)] : List (Bool × Bool)).all fun (c1, c2) =>
              let f1 := if c1 then d1 ^^^ mask64 else d1
              let f2 := if c2 then d2 ^^^ mask64 else d2
              let q0 := tt ^^^ (f1 &&& f2)
              let pq := polBits6 q0
              if pq != 0 && pq != p1 && pq != p2 && pq != (p1 ^^^ p2) then true
              else
                triples6.any fun (i, j, k) =>
                  deriv6Nat (deriv6Nat (deriv6Nat q0 (1 <<< i.val)) (1 <<< j.val)) (1 <<< k.val) != 0
  noLin && noObs

lemma polEntry6_eq {f : BFun 6} {t : Nat} (ht : ∀ m : Fin 64, f (fin64ToVec m) = boolToZ2 (t.testBit m.val))
    (i j : Fin 6) : polarMat f i j = boolToZ2 (polEntry6 t i j) := by
  have he : ∀ a : Fin 6, Pi.single a (1 : ZMod 2) =
      fin64ToVec ⟨1 <<< a.val, by have := a.isLt; interval_cases a.val <;> decide⟩ := by
    intro a; ext b; fin_cases a <;> fin_cases b <;> decide
  have h0v : (0 : Vec 6) = fin64ToVec ⟨0, by decide⟩ := by ext b; simp [fin64ToVec, bit8, boolToZ2]
  set di : Fin 64 := ⟨1 <<< i.val, by have := i.isLt; interval_cases i.val <;> decide⟩
  set dj : Fin 64 := ⟨1 <<< j.val, by have := j.isLt; interval_cases j.val <;> decide⟩
  change f (Pi.single i 1 + Pi.single j 1) + f (Pi.single i 1) + f (Pi.single j 1) + f 0 = _
  rw [he i, he j, h0v, ← fin64ToVec_xor di dj, ht, ht, ht, ht]
  dsimp only [di, dj]
  simp only [polEntry6, boolToZ2_xor, add_assoc]

lemma polBits6_inj_of_eq {f g : BFun 6} {tf tg : Nat}
    (hf : ∀ m : Fin 64, f (fin64ToVec m) = boolToZ2 (tf.testBit m.val))
    (hg : ∀ m : Fin 64, g (fin64ToVec m) = boolToZ2 (tg.testBit m.val))
    (heq : polarMat f = polarMat g) : polBits6 tf = polBits6 tg := by
  have hent : ∀ i j : Fin 6, polEntry6 tf i j = polEntry6 tg i j := by
    intro i j
    have h := congr_fun (congr_fun heq i) j
    rw [polEntry6_eq hf, polEntry6_eq hg] at h
    cases ha : polEntry6 tf i j <;> cases hb : polEntry6 tg i j <;> simp_all [boolToZ2]
  simp only [polBits6]
  have hstep : ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun a idx => match pairs6[idx]? with | some (i, j) => if polEntry6 tf i j then a ||| (1 <<< idx) else a | none => a) acc =
      l.foldl (fun a idx => match pairs6[idx]? with | some (i, j) => if polEntry6 tg i j then a ||| (1 <<< idx) else a | none => a) acc := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons a t ih =>
      intro acc; simp only [List.foldl_cons]
      rcases pairs6[a]? with _ | ⟨i, j⟩
      · exact ih acc
      · dsimp only; rw [hent i j]; exact ih _
  exact hstep (List.range 15) 0

lemma polBits6_zero : polBits6 0 = 0 := by decide

lemma polBits6_xor_of_add {f g h : BFun 6} {tf tg th : Nat}
    (hf : ∀ m : Fin 64, f (fin64ToVec m) = boolToZ2 (tf.testBit m.val))
    (hg : ∀ m : Fin 64, g (fin64ToVec m) = boolToZ2 (tg.testBit m.val))
    (hh : ∀ m : Fin 64, h (fin64ToVec m) = boolToZ2 (th.testBit m.val))
    (hsum : polarMat h = polarMat f + polarMat g) : polBits6 th = polBits6 tf ^^^ polBits6 tg := by
  have hent : ∀ i j : Fin 6, polEntry6 th i j = xor (polEntry6 tf i j) (polEntry6 tg i j) := by
    intro i j
    have he := congr_fun (congr_fun hsum i) j
    simp only [Matrix.add_apply] at he
    rw [polEntry6_eq hh, polEntry6_eq hf, polEntry6_eq hg, ← boolToZ2_xor] at he
    cases ha : polEntry6 th i j <;> cases hb : xor (polEntry6 tf i j) (polEntry6 tg i j) <;> simp_all [boolToZ2]
  have hbit : ∀ (p : Fin 6 → Fin 6 → Bool) (k : Nat),
      ((List.range 15).foldl (fun acc idx =>
        match pairs6[idx]? with
        | some (i, j) => if p i j then acc ||| (1 <<< idx) else acc
        | none => acc) 0).testBit k =
      if k < 15 then match pairs6[k]? with | some (i, j) => p i j | none => false else false := by
    intro p k
    have hfold : ∀ (l : List Nat) (acc : Nat),
        (l.foldl (fun a idx =>
          match pairs6[idx]? with | some (i, j) => if p i j then a ||| (1 <<< idx) else a | none => a) acc).testBit k =
        (acc.testBit k || (k ∈ l && match pairs6[k]? with | some (i, j) => p i j | none => false)) := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons a t ih =>
        intro acc; simp only [List.foldl_cons, ih, List.mem_cons]
        by_cases hka : k = a
        · subst hka
          cases hpa : pairs6[k]? with
          | none => simp
          | some pr =>
            cases hp : p pr.1 pr.2
            · simp [hp]
            · simp [hp, Nat.testBit_or, Nat.testBit_shiftLeft]
        · have hbit0 : (1 <<< a).testBit k = false := by
            rw [Nat.testBit_shiftLeft]; by_cases hle : a ≤ k
            · have hlt : 1 < 2 ^ (k - a) := Nat.one_lt_two_pow (by omega)
              simp [hle, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
            · simp [hle]
          cases pairs6[a]? with
          | none => simp [hka]
          | some pr => cases hp : p pr.1 pr.2 <;> simp [hka, hp, Nat.testBit_or, hbit0]
    have h0 := hfold (List.range 15) 0
    simp only [Nat.zero_testBit, Bool.false_or] at h0
    exact h0.trans (by by_cases hk : k < 15 <;> simp [hk, List.mem_range])
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor]
  simp only [polBits6, hbit]
  split_ifs with hk
  · cases pairs6[k]? with
    | none => simp
    | some pr => exact hent pr.1 pr.2
  · simp

lemma hasPf4_6_sound {f : BFun 6} {t : Nat}
    (ht : ∀ m : Fin 64, f (fin64ToVec m) = boolToZ2 (t.testBit m.val))
    (hp : hasPf4_6 t = true) : 4 ≤ quadRank f := by
  dsimp only [hasPf4_6] at hp
  rw [List.any_eq_true] at hp
  rcases hp with ⟨⟨a, b, c, d⟩, _, hpf⟩
  refine pf4_eq_one_imp_rank_ge_4 (polarMat f) (polarMat_diag f) (fun i j => polarForm_symm f _ _) a b c d ?_
  unfold pf4
  simp only [polEntry6_eq ht, ← boolToZ2_and, ← boolToZ2_xor]
  rw [hpf]; rfl

lemma pack64_lt (f : Fin 64 → Bool) : pack64 f < 2 ^ 64 := by
  have hfold : ∀ (l : List (Fin 64)) (acc : Nat), acc < 2 ^ 64 →
      l.foldl (fun a y => if f y then a ||| (1 <<< y.val) else a) acc < 2 ^ 64 := by
    intro l; induction l with
    | nil => intro acc h; exact h
    | cons a t ih =>
      intro acc h; simp only [List.foldl_cons]
      apply ih
      by_cases hfa : f a = true
      · simp only [hfa, ↓reduceIte]
        have h1lt : 1 <<< a.val < 2 ^ 64 := by
          rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) a.isLt
        exact Nat.or_lt_two_pow h h1lt
      · simp only [hfa, Bool.false_eq_true, ↓reduceIte]; exact h
  exact hfold (List.finRange 64) 0 (by decide)

lemma swapBit6_lt (t : Nat) (k : Fin 6) : swapBit6 t k < 2 ^ 64 := by
  have hhi : ∀ j : Fin 6, swarHiMask j < 2 ^ 64 := by decide
  have hbound : ∀ j : Fin 6, swarLoMask j < 2 ^ (64 - (1 <<< j.val)) := by decide
  have hlo_sh : ∀ j : Fin 6, (t &&& swarLoMask j) <<< (1 <<< j.val) < 2 ^ 64 := by
    intro j
    apply Nat.lt_pow_two_of_testBit
    intro n hn
    rw [Nat.testBit_shiftLeft]
    by_cases hle : 1 <<< j.val ≤ n
    · simp only [hle, decide_true, Bool.true_and, Nat.testBit_and]
      have hmask0 : (swarLoMask j).testBit (n - (1 <<< j.val)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound j) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hmask0]
    · simp [hle]
  have hhi_sh : (t &&& swarHiMask k) >>> (1 <<< k.val) < 2 ^ 64 := by
    have hlt : t &&& swarHiMask k < 2 ^ 64 := Nat.and_lt_two_pow t (hhi k)
    exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hlt
  exact Nat.or_lt_two_pow (hlo_sh k) hhi_sh

lemma shift6Nat_lt {t : Nat} (ht : t < 2 ^ 64) (h : Nat) : shift6Nat t h < 2 ^ 64 := by
  have hstep : ∀ (s : Nat) (k : Fin 6) (b : Bool), s < 2 ^ 64 → (if b then swapBit6 s k else s) < 2 ^ 64 := by
    intro s k b hs; cases b
    · simpa using hs
    · simpa using swapBit6_lt s k
  dsimp only [shift6Nat]
  exact hstep _ 5 _ (hstep _ 4 _ (hstep _ 3 _ (hstep _ 2 _ (hstep _ 1 _ (hstep _ 0 _ ht)))))

lemma deriv6Nat_lt {t : Nat} (ht : t < 2 ^ 64) (h : Nat) : deriv6Nat t h < 2 ^ 64 :=
  Nat.xor_lt_two_pow ht (shift6Nat_lt ht h)

lemma mask64_testBit (k : Nat) : mask64.testBit k = decide (k < 64) := by
  by_cases hk : k < 64
  · have hdec : ∀ m : Fin 64, mask64.testBit m.val = true := by decide
    simpa [hk] using hdec ⟨k, hk⟩
  · have hlt : mask64 < 2 ^ 64 := by decide
    have hle : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [hk] using Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hle)

/-- Factored canonical-pair refutation helper for `mc3StrictKills_sound`. -/
private lemma mc3StrictKills_refute_canon {f : BFun 6} {tt : Nat} (htt_lt : tt < 2 ^ 64)
    (htt : ∀ m : Fin 64, f (fin64ToVec m) = boolToZ2 (tt.testBit m.val))
    (hnoObs_b : ((List.finRange 64).all fun h1 =>
      if h1.val == 0 then true
      else
        let d1 := deriv6Nat tt h1.val
        let d10 := d1.testBit 0
        (List.finRange 64).all fun h2 =>
          let h3 := h1.val ^^^ h2.val
          if h2.val <= h1.val || h3 <= h2.val then true
          else if d1.testBit h2.val == d10 then true
          else if deriv6Nat d1 h2.val != mask64 then true
          else
            let d2 := deriv6Nat tt h2.val
            let d3 := deriv6Nat tt h3
            let r1 := !hasPf4_6 d1
            let r2 := !hasPf4_6 d2
            let r3 := !hasPf4_6 d3
            if (!r1 && !r2) || (!r1 && !r3) || (!r2 && !r3) then true
            else
              let p1 := polBits6 d1; let p2 := polBits6 d2
              ([(false,false),(false,true),(true,false),(true,true)] : List (Bool × Bool)).all fun (c1, c2) =>
                let f1 := if c1 then d1 ^^^ mask64 else d1
                let f2 := if c2 then d2 ^^^ mask64 else d2
                let q0 := tt ^^^ (f1 &&& f2)
                let pq := polBits6 q0
                if pq != 0 && pq != p1 && pq != p2 && pq != (p1 ^^^ p2) then true
                else
                  triples6.any fun (i, j, k) =>
                    deriv6Nat (deriv6Nat (deriv6Nat q0 (1 <<< i.val)) (1 <<< j.val)) (1 <<< k.val) != 0) = true)
    (a₁ a₂ : Fin 64) (ha1ne : a₁.val ≠ 0) (hlt12 : a₁.val < a₂.val) (hlt23 : a₂.val < (a₁.val ^^^ a₂.val))
    (hD12' : ∀ x, f2Deriv (fin64ToVec a₂) (f2Deriv (fin64ToVec a₁) f) x = 1)
    (htwo2' : (quadRank (f2Deriv (fin64ToVec a₁) f) ≤ 2 ∧ quadRank (f2Deriv (fin64ToVec a₂) f) ≤ 2) ∨
       (quadRank (f2Deriv (fin64ToVec a₁) f) ≤ 2 ∧ quadRank (f2Deriv (fin64ToVec a₁ + fin64ToVec a₂) f) ≤ 2) ∨
       (quadRank (f2Deriv (fin64ToVec a₂) f) ≤ 2 ∧ quadRank (f2Deriv (fin64ToVec a₁ + fin64ToVec a₂) f) ≤ 2))
    (hQ' : ∃ b₁ b₂ : ZMod 2,
        let Q : BFun 6 := fun x => f x + (f2Deriv (fin64ToVec a₁) f x + b₁) * (f2Deriv (fin64ToVec a₂) f x + b₂)
        IsQuad Q ∧
        (polarMat Q = 0 ∨ polarMat Q = polarMat (f2Deriv (fin64ToVec a₁) f) ∨
         polarMat Q = polarMat (f2Deriv (fin64ToVec a₂) f) ∨
         polarMat Q = polarMat (f2Deriv (fin64ToVec a₁) f) + polarMat (f2Deriv (fin64ToVec a₂) f))) :
    False := by
  have hderiv_tt : ∀ (h m : Fin 64),
      f2Deriv (fin64ToVec h) f (fin64ToVec m) = boolToZ2 ((deriv6Nat tt h.val).testBit m.val) := by
    intro h m
    change f (fin64ToVec m + fin64ToVec h) + f (fin64ToVec m) = _
    rw [← fin64ToVec_xor m h, htt, htt, deriv6Nat_testBit, boolToZ2_xor, add_comm]
  have ha3lt : a₁.val ^^^ a₂.val < 64 := Nat.xor_lt_two_pow (n := 6) a₁.isLt a₂.isLt
  let a₃ : Fin 64 := ⟨a₁.val ^^^ a₂.val, ha3lt⟩
  have ha3_v : fin64ToVec a₃ = fin64ToVec a₁ + fin64ToVec a₂ := fin64ToVec_xor a₁ a₂
  have hchk1 := List.all_eq_true.mp hnoObs_b a₁ (List.mem_finRange a₁)
  simp only [beq_iff_eq, ha1ne, ↓reduceIte] at hchk1
  have hchk2 := List.all_eq_true.mp hchk1 a₂ (List.mem_finRange a₂)
  have hcond : (a₂.val <= a₁.val || (a₁.val ^^^ a₂.val) <= a₂.val) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk2
  have hd12_mask : deriv6Nat (deriv6Nat tt a₁.val) a₂.val = mask64 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [mask64_testBit]
    by_cases hk64 : k < 64
    · simp only [hk64, decide_true]
      let km : Fin 64 := ⟨k, hk64⟩
      have h1 : f2Deriv (fin64ToVec a₂) (f2Deriv (fin64ToVec a₁) f) (fin64ToVec km) = 1 := hD12' _
      have h2 : f2Deriv (fin64ToVec a₂) (f2Deriv (fin64ToVec a₁) f) (fin64ToVec km) =
          boolToZ2 ((deriv6Nat (deriv6Nat tt a₁.val) a₂.val).testBit km.val) := by
        change f2Deriv (fin64ToVec a₁) f (fin64ToVec km + fin64ToVec a₂) +
               f2Deriv (fin64ToVec a₁) f (fin64ToVec km) = _
        rw [← fin64ToVec_xor km a₂, hderiv_tt a₁, hderiv_tt a₁ km,
          deriv6Nat_testBit (deriv6Nat tt a₁.val) a₂ km, boolToZ2_xor, add_comm]
      rw [h2] at h1
      cases hb : (deriv6Nat (deriv6Nat tt a₁.val) a₂.val).testBit k
      · rw [hb] at h1; simp [boolToZ2] at h1
      · rfl
    · simp only [hk64, decide_false]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (deriv6Nat_lt (deriv6Nat_lt htt_lt _) _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have hbit0_ne : (deriv6Nat tt a₁.val).testBit a₂.val ≠ (deriv6Nat tt a₁.val).testBit 0 := by
    have h0 := congrArg (fun x => x.testBit 0) hd12_mask
    rw [deriv6Nat_testBit (deriv6Nat tt a₁.val) a₂ ⟨0, by decide⟩, mask64_testBit] at h0
    simp only [Nat.zero_xor, show (0 : Nat) < 64 by decide, decide_true] at h0
    cases hA : (deriv6Nat tt a₁.val).testBit 0 <;> cases hB : (deriv6Nat tt a₁.val).testBit a₂.val
    · rw [hA, hB] at h0; exact Bool.noConfusion h0
    · simp
    · simp
    · rw [hA, hB] at h0; exact Bool.noConfusion h0
  simp only [hbit0_ne, hd12_mask, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hchk2
  have hrk_b : ∀ (a : Fin 64), quadRank (f2Deriv (fin64ToVec a) f) ≤ 2 → hasPf4_6 (deriv6Nat tt a.val) = false := by
    intro a hr; cases hp : hasPf4_6 (deriv6Nat tt a.val)
    · rfl
    · exfalso; have := hasPf4_6_sound (hderiv_tt a) hp; omega
  have hcnt2_false : ((!(!hasPf4_6 (deriv6Nat tt a₁.val)) && !(!hasPf4_6 (deriv6Nat tt a₂.val))) ||
      (!(!hasPf4_6 (deriv6Nat tt a₁.val)) && !(!hasPf4_6 (deriv6Nat tt (a₁.val ^^^ a₂.val)))) ||
      (!(!hasPf4_6 (deriv6Nat tt a₂.val)) && !(!hasPf4_6 (deriv6Nat tt (a₁.val ^^^ a₂.val))))) = false := by
    rcases htwo2' with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · rw [hrk_b a₁ h1, hrk_b a₂ h2]; simp
    · rw [hrk_b a₁ h1, hrk_b a₃ (by rwa [ha3_v])]; simp
    · rw [hrk_b a₂ h2, hrk_b a₃ (by rwa [ha3_v])]; simp
  simp only [hcnt2_false, Bool.false_eq_true, ↓reduceIte] at hchk2
  rcases hQ' with ⟨b₁, b₂, hQq, hQpol⟩
  let cb1 : Bool := if b₁ = 0 then false else true
  let cb2 : Bool := if b₂ = 0 then false else true
  have hcb1 : boolToZ2 cb1 = b₁ := by rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;> rfl
  have hcb2 : boolToZ2 cb2 = b₂ := by rcases zmod2_eq_zero_or_one b₂ with rfl | rfl <;> rfl
  have hpair_mem : (cb1, cb2) ∈ ([(false,false),(false,true),(true,false),(true,true)] : List (Bool × Bool)) := by
    cases cb1 <;> cases cb2 <;> simp
  have hchk3 := List.all_eq_true.mp hchk2 (cb1, cb2) hpair_mem
  dsimp only at hchk3
  let d1 := deriv6Nat tt a₁.val
  let d2 := deriv6Nat tt a₂.val
  let f1 := if cb1 then d1 ^^^ mask64 else d1
  let f2 := if cb2 then d2 ^^^ mask64 else d2
  let q0 := tt ^^^ (f1 &&& f2)
  have hcb1_or : cb1 = false ∨ cb1 = true := by cases cb1 <;> simp
  have hcb2_or : cb2 = false ∨ cb2 = true := by cases cb2 <;> simp
  have hq0_lt : q0 < 2 ^ 64 := by
    have hm64 : mask64 < 2 ^ 64 := by decide
    have hf2 : f2 < 2 ^ 64 := by
      dsimp only [f2]; rcases hcb2_or with h | h <;> rw [h]
      · exact deriv6Nat_lt htt_lt _
      · exact Nat.xor_lt_two_pow (deriv6Nat_lt htt_lt _) hm64
    exact Nat.xor_lt_two_pow htt_lt (Nat.and_lt_two_pow _ hf2)
  let Qfn : BFun 6 := fun x => f x + (f2Deriv (fin64ToVec a₁) f x + b₁) * (f2Deriv (fin64ToVec a₂) f x + b₂)
  have hq0_tt : ∀ m : Fin 64, Qfn (fin64ToVec m) = boolToZ2 (q0.testBit m.val) := by
    intro m
    dsimp only [Qfn]
    rw [htt m, hderiv_tt a₁ m, hderiv_tt a₂ m, ← hcb1, ← hcb2]
    have hf1b : f1.testBit m.val = xor (d1.testBit m.val) cb1 := by
      dsimp only [f1]; rcases hcb1_or with h | h <;> rw [h] <;>
        simp [Nat.testBit_xor, mask64_testBit, m.isLt]
    have hf2b : f2.testBit m.val = xor (d2.testBit m.val) cb2 := by
      dsimp only [f2]; rcases hcb2_or with h | h <;> rw [h] <;>
        simp [Nat.testBit_xor, mask64_testBit, m.isLt]
    simp only [q0, Nat.testBit_xor, Nat.testBit_and, hf1b, hf2b, boolToZ2_xor, boolToZ2_and]
    rfl
  have h0tt' : ∀ m : Fin 64, (0 : BFun 6) (fin64ToVec m) = boolToZ2 ((0 : Nat).testBit m.val) :=
    fun m => by simp [boolToZ2]
  have hpq_in : (polBits6 q0 != 0 && polBits6 q0 != polBits6 d1 && polBits6 q0 != polBits6 d2 &&
      polBits6 q0 != (polBits6 d1 ^^^ polBits6 d2)) = false := by
    rcases hQpol with h0 | h1 | h2 | h12
    · have heq : polBits6 q0 = polBits6 0 :=
        polBits6_inj_of_eq (f := Qfn) (g := (0 : BFun 6)) hq0_tt h0tt' (h0.trans polarMat_zero.symm)
      rw [heq, polBits6_zero]; simp
    · have heq : polBits6 q0 = polBits6 d1 :=
        polBits6_inj_of_eq (f := Qfn) (g := f2Deriv (fin64ToVec a₁) f) hq0_tt (hderiv_tt a₁) h1
      rw [heq]; simp
    · have heq : polBits6 q0 = polBits6 d2 :=
        polBits6_inj_of_eq (f := Qfn) (g := f2Deriv (fin64ToVec a₂) f) hq0_tt (hderiv_tt a₂) h2
      rw [heq]; simp
    · have heq : polBits6 q0 = polBits6 d1 ^^^ polBits6 d2 :=
        polBits6_xor_of_add (f := f2Deriv (fin64ToVec a₁) f) (g := f2Deriv (fin64ToVec a₂) f) (h := Qfn)
          (hderiv_tt a₁) (hderiv_tt a₂) hq0_tt h12
      rw [heq]; simp
  change (if (polBits6 q0 != 0 && polBits6 q0 != polBits6 d1 && polBits6 q0 != polBits6 d2 &&
      polBits6 q0 != (polBits6 d1 ^^^ polBits6 d2)) then true
    else triples6.any fun (i, j, k) =>
      deriv6Nat (deriv6Nat (deriv6Nat q0 (1 <<< i.val)) (1 <<< j.val)) (1 <<< k.val) != 0) = true at hchk3
  rw [hpq_in] at hchk3
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hchk3
  rcases hchk3 with ⟨⟨i, j, k⟩, _, h3ne⟩
  simp only [bne_iff_ne, ne_eq] at h3ne
  apply h3ne
  set di : Fin 64 := ⟨1 <<< i.val, by have := i.isLt; interval_cases i.val <;> decide⟩
  set dj : Fin 64 := ⟨1 <<< j.val, by have := j.isLt; interval_cases j.val <;> decide⟩
  set dk : Fin 64 := ⟨1 <<< k.val, by have := k.isLt; interval_cases k.val <;> decide⟩
  apply Nat.eq_of_testBit_eq; intro n
  rw [Nat.zero_testBit]
  by_cases hn64 : n < 64
  · let nm : Fin 64 := ⟨n, hn64⟩
    have h3eq : f2Deriv (fin64ToVec dk) (f2Deriv (fin64ToVec dj) (f2Deriv (fin64ToVec di) Qfn)) (fin64ToVec nm) =
        boolToZ2 ((deriv6Nat (deriv6Nat (deriv6Nat q0 di.val) dj.val) dk.val).testBit nm.val) := by
      have hstep : ∀ (g : BFun 6) (t : Nat) (h : Fin 64),
          (∀ m : Fin 64, g (fin64ToVec m) = boolToZ2 (t.testBit m.val)) →
          ∀ m : Fin 64, f2Deriv (fin64ToVec h) g (fin64ToVec m) = boolToZ2 ((deriv6Nat t h.val).testBit m.val) := by
        intro g t h hg m
        change g (fin64ToVec m + fin64ToVec h) + g (fin64ToVec m) = _
        rw [← fin64ToVec_xor m h, hg, hg, deriv6Nat_testBit, boolToZ2_xor, add_comm]
      exact hstep _ _ dk (hstep _ _ dj (hstep _ _ di hq0_tt)) nm
    have hQ0 : f2Deriv (fin64ToVec dk) (f2Deriv (fin64ToVec dj) (f2Deriv (fin64ToVec di) Qfn)) (fin64ToVec nm) = 0 :=
      congr_fun (hQq (fin64ToVec dk) (fin64ToVec dj) (fin64ToVec di)) (fin64ToVec nm)
    rw [h3eq] at hQ0
    cases hb : (deriv6Nat (deriv6Nat (deriv6Nat q0 di.val) dj.val) dk.val).testBit n
    · rfl
    · exfalso; dsimp only [nm] at hQ0; rw [hb] at hQ0; simp [boolToZ2] at hQ0
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le
      (deriv6Nat_lt (deriv6Nat_lt (deriv6Nat_lt hq0_lt _) _) _)
      (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Soundness of `mc3StrictKills`: if `f : BFun 6` is cubic, agrees with `tt < 2^64`, and
`mc3StrictKills tt = true`, then `4 ≤ C.mcSize` for EVERY unrestricted circuit `C` computing `f`! -/
theorem mc3StrictKills_sound {f : BFun 6} {tt : Nat} (hcub : IsCubic f) (htt_lt : tt < 2 ^ 64)
    (htt : ∀ m : Fin 64, f (fin64ToVec m) = boolToZ2 (tt.testBit m.val))
    (hk : mc3StrictKills tt = true)
    (C : MCCircuit 6 1) (hC : C.computes (fun _ => f)) : 4 ≤ C.mcSize := by
  by_contra hlt
  have hsz : C.mcSize ≤ 3 := by omega
  dsimp only [mc3StrictKills] at hk
  rw [Bool.and_eq_true] at hk
  rcases hk with ⟨hnoLin_b, hnoObs_b⟩
  have hderiv_tt : ∀ (h m : Fin 64),
      f2Deriv (fin64ToVec h) f (fin64ToVec m) = boolToZ2 ((deriv6Nat tt h.val).testBit m.val) := by
    intro h m
    change f (fin64ToVec m + fin64ToVec h) + f (fin64ToVec m) = _
    rw [← fin64ToVec_xor m h, htt, htt, deriv6Nat_testBit, boolToZ2_xor, add_comm]
  have hno : HasNoLinStruct f := by
    intro h hne haff
    let hf : Fin 64 := vecToFin64 h
    have hhf_ne : hf.val ≠ 0 := by
      intro h0; apply hne; rw [← fin64ToVec_vecToFin64 h]
      have : hf = 0 := Fin.ext h0
      change fin64ToVec hf = 0; rw [this]; ext i; simp [fin64ToVec, bit8, boolToZ2]
    have hchk := List.all_eq_true.mp hnoLin_b hf (List.mem_finRange hf)
    simp only [beq_iff_eq, hhf_ne, ↓reduceIte, bne_iff_ne, ne_eq] at hchk
    apply hchk
    have hpm0 : polarMat (f2Deriv (fin64ToVec hf) f) = polarMat (0 : BFun 6) := by
      rw [fin64ToVec_vecToFin64, ((isAffine_iff_isQuad_polarMat_zero _).mp haff).2, polarMat_zero]
    have h0tt : ∀ m : Fin 64, (0 : BFun 6) (fin64ToVec m) = boolToZ2 ((0 : Nat).testBit m.val) :=
      fun m => by simp [boolToZ2]
    have heq := polBits6_inj_of_eq (hderiv_tt hf) h0tt hpm0
    rwa [polBits6_zero] at heq
  rcases mc3_6var_obstruction hcub hno C hC hsz with
    ⟨h₁, h₂, hh1ne, hh2ne, hh12ne, hD12, htwo2, _, _, _, c₁, c₂, hQ₀_q, hQ₀_pol⟩
  have hrefute := mc3StrictKills_refute_canon htt_lt htt hnoObs_b
  have hQ_ident : ∀ (u v : Vec 6) (b₁ b₂ : ZMod 2),
      (∀ x, f2Deriv v (f2Deriv u f) x = 1) →
      ∀ x, (f2Deriv u f x + b₁) * (f2Deriv (u + v) f x + (b₁ + b₂)) =
           (f2Deriv u f x + b₁) * (f2Deriv v f x + b₂) := by
    intro u v b₁ b₂ hduv x
    rw [f2Deriv_add_dir, f2Deriv_comm u v, hduv x]
    have hsq : (f2Deriv u f x + b₁) * (f2Deriv u f x + b₁) = f2Deriv u f x + b₁ := zmod2_mul_self _
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc (f2Deriv u f x + b₁) * (f2Deriv u f x + f2Deriv v f x + 1 + (b₁ + b₂))
        = (f2Deriv u f x + b₁) * (f2Deriv u f x + b₁) + (f2Deriv u f x + b₁) +
          (f2Deriv u f x + b₁) * (f2Deriv v f x + b₂) := by ring
      _ = (f2Deriv u f x + b₁) * (f2Deriv v f x + b₂) + 2 * (f2Deriv u f x + b₁) := by rw [hsq]; ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  have hP_add_dir : ∀ (u v : Vec 6), (∀ x, f2Deriv v (f2Deriv u f) x = 1) →
      polarMat (f2Deriv (u + v) f) = polarMat (f2Deriv u f) + polarMat (f2Deriv v f) := by
    intro u v hduv
    have heq : f2Deriv (u + v) f = f2Deriv u f + f2Deriv v f + fun _ => 1 := by
      ext x; rw [f2Deriv_add_dir, f2Deriv_comm u v, hduv x]; simp
    rw [heq, polarMat_add, polarMat_add, ((isAffine_iff_isQuad_polarMat_zero _).mp (isAffine_const 1)).2, add_zero]
  let m1 : Fin 64 := vecToFin64 h₁
  let m2 : Fin 64 := vecToFin64 h₂
  let m3 : Fin 64 := ⟨m1.val ^^^ m2.val, Nat.xor_lt_two_pow (n := 6) m1.isLt m2.isLt⟩
  have hm1_v : fin64ToVec m1 = h₁ := fin64ToVec_vecToFin64 h₁
  have hm2_v : fin64ToVec m2 = h₂ := fin64ToVec_vecToFin64 h₂
  have hm3_v : fin64ToVec m3 = h₁ + h₂ := by rw [← hm1_v, ← hm2_v]; exact fin64ToVec_xor m1 m2
  have hm1_ne0 : m1.val ≠ 0 := by intro h0; apply hh1ne; rw [← hm1_v, show m1 = 0 from Fin.ext h0]; ext i; simp [fin64ToVec, bit8, boolToZ2]
  have hm2_ne0 : m2.val ≠ 0 := by intro h0; apply hh2ne; rw [← hm2_v, show m2 = 0 from Fin.ext h0]; ext i; simp [fin64ToVec, bit8, boolToZ2]
  have hm3_ne0 : m3.val ≠ 0 := by
    intro h0; apply hh12ne
    have hsum0 : h₁ + h₂ = 0 := by rw [← hm3_v, show m3 = 0 from Fin.ext h0]; ext i; simp [fin64ToVec, bit8, boolToZ2]
    calc h₁ = h₁ + (h₂ + h₂) := by rw [vec_add_self, add_zero]
      _ = (h₁ + h₂) + h₂ := (add_assoc h₁ h₂ h₂).symm
      _ = h₂ := by rw [hsum0, zero_add]
  have hm12_ne : m1.val ≠ m2.val := fun h => hh12ne (by rw [← hm1_v, ← hm2_v, Fin.ext h])
  have hm13_ne : m1.val ≠ m3.val := fun h => hm2_ne0 (by
    calc m2.val = 0 ^^^ m2.val := (Nat.zero_xor m2.val).symm
      _ = (m1.val ^^^ m1.val) ^^^ m2.val := by rw [Nat.xor_self]
      _ = m1.val ^^^ (m1.val ^^^ m2.val) := Nat.xor_assoc _ _ _
      _ = m1.val ^^^ m1.val := by rw [← show m3.val = m1.val ^^^ m2.val from rfl, ← h]
      _ = 0 := Nat.xor_self _)
  have hm23_ne : m2.val ≠ m3.val := fun h => hm1_ne0 (by
    calc m1.val = m1.val ^^^ 0 := (Nat.xor_zero m1.val).symm
      _ = m1.val ^^^ (m2.val ^^^ m2.val) := by rw [Nat.xor_self]
      _ = (m1.val ^^^ m2.val) ^^^ m2.val := (Nat.xor_assoc _ _ _).symm
      _ = m2.val ^^^ m2.val := by rw [← show m3.val = m1.val ^^^ m2.val from rfl, ← h]
      _ = 0 := Nat.xor_self _)
  have hf2self : ∀ (u : Vec 6) (g : BFun 6), f2Deriv u (f2Deriv u g) = 0 := fun u g =>
    funext fun x => by
      change (g (x + u + u) + g (x + u)) + (g (x + u) + g x) = 0
      rw [add_assoc x u u, vec_add_self, add_zero]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      calc (g x + g (x + u)) + (g (x + u) + g x) = 2 * (g x + g (x + u)) := by ring
        _ = 0 := by rw [h2, zero_mul]
  have h12_symm : ∀ x, f2Deriv h₁ (f2Deriv h₂ f) x = 1 := fun x => by rw [f2Deriv_comm]; exact hD12 x
  have h13_d : ∀ x, f2Deriv (h₁ + h₂) (f2Deriv h₁ f) x = 1 := fun x => by
    rw [f2Deriv_add_dir, hf2self, show f2Deriv h₂ (f2Deriv h₁ f) = fun _ => 1 from funext hD12, f2Deriv_const]
    simp
  have h23_d : ∀ x, f2Deriv (h₁ + h₂) (f2Deriv h₂ f) x = 1 := fun x => by
    rw [add_comm h₁ h₂, f2Deriv_add_dir, hf2self, show f2Deriv h₁ (f2Deriv h₂ f) = fun _ => 1 from funext h12_symm, f2Deriv_const]
    simp
  have h31_d : ∀ x, f2Deriv h₁ (f2Deriv (h₁ + h₂) f) x = 1 := fun x => by rw [f2Deriv_comm]; exact h13_d x
  have h32_d : ∀ x, f2Deriv h₂ (f2Deriv (h₁ + h₂) f) x = 1 := fun x => by rw [f2Deriv_comm]; exact h23_d x
  have hP3 : polarMat (f2Deriv (h₁ + h₂) f) = polarMat (f2Deriv h₁ f) + polarMat (f2Deriv h₂ f) :=
    hP_add_dir h₁ h₂ hD12
  have hP1self : polarMat (f2Deriv h₁ f) + polarMat (f2Deriv h₁ f) = 0 := by ext i j; exact zmod2_add_self _
  have hP2self : polarMat (f2Deriv h₂ f) + polarMat (f2Deriv h₂ f) = 0 := by ext i j; exact zmod2_add_self _
  have hord : (m1.val < m2.val ∧ m2.val < m3.val) ∨ (m1.val < m3.val ∧ m3.val < m2.val) ∨
      (m2.val < m1.val ∧ m1.val < m3.val) ∨ (m2.val < m3.val ∧ m3.val < m1.val) ∨
      (m3.val < m1.val ∧ m1.val < m2.val) ∨ (m3.val < m2.val ∧ m2.val < m1.val) := by omega
  rcases hord with ⟨h12, h23⟩ | ⟨h13, h32⟩ | ⟨h21, h13⟩ | ⟨h23, h31⟩ | ⟨h31, h12⟩ | ⟨h32, h21⟩
  · refine hrefute m1 m2 hm1_ne0 h12 h23 (by rw [hm1_v, hm2_v]; exact hD12)
      (by rw [hm1_v, hm2_v]; exact htwo2) ⟨c₁, c₂, by rw [hm1_v, hm2_v]; exact hQ₀_q,
      by rw [hm1_v, hm2_v]; exact hQ₀_pol⟩
  · have hxor13 : m1.val ^^^ m3.val = m2.val := by simp [m3, ← Nat.xor_assoc]
    have hsum13 : h₁ + (h₁ + h₂) = h₂ := by rw [← add_assoc, vec_add_self, zero_add]
    refine hrefute m1 m3 hm1_ne0 h13 (by rw [hxor13]; exact h32)
      (by rw [hm1_v, hm3_v]; exact h13_d)
      (by rw [hm1_v, hm3_v, hsum13]; rcases htwo2 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩; exact Or.inr (Or.inl ⟨a,b⟩); exact Or.inl ⟨a,b⟩; exact Or.inr (Or.inr ⟨b,a⟩))
      ⟨c₁, c₁ + c₂, ?_, ?_⟩
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m1) f x + c₁) * (f2Deriv (fin64ToVec m3) f x + (c₁ + c₂))) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm1_v, hm3_v, hQ_ident h₁ h₂ c₁ c₂ hD12 x]
      rw [heq]; exact hQ₀_q
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m1) f x + c₁) * (f2Deriv (fin64ToVec m3) f x + (c₁ + c₂))) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm1_v, hm3_v, hQ_ident h₁ h₂ c₁ c₂ hD12 x]
      rw [heq, hm1_v, hm3_v, hP3, ← add_assoc, hP1self, zero_add]
      rcases hQ₀_pol with h | h | h | h <;> simp [h]
  · have hxor21 : m2.val ^^^ m1.val = m3.val := by rw [Nat.xor_comm]
    refine hrefute m2 m1 hm2_ne0 h21 (by rw [hxor21]; exact h13)
      (by rw [hm1_v, hm2_v]; exact h12_symm)
      (by rw [hm1_v, hm2_v, add_comm h₂ h₁]; rcases htwo2 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩; exact Or.inl ⟨b,a⟩; exact Or.inr (Or.inr ⟨a,b⟩); exact Or.inr (Or.inl ⟨a,b⟩))
      ⟨c₂, c₁, ?_, ?_⟩
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m2) f x + c₂) * (f2Deriv (fin64ToVec m1) f x + c₁)) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm1_v, hm2_v, mul_comm]
      rw [heq]; exact hQ₀_q
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m2) f x + c₂) * (f2Deriv (fin64ToVec m1) f x + c₁)) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm1_v, hm2_v, mul_comm]
      rw [heq, hm1_v, hm2_v, add_comm (polarMat (f2Deriv h₂ f))]
      rcases hQ₀_pol with h | h | h | h <;> simp [h]
  · have hxor23 : m2.val ^^^ m3.val = m1.val := by
      dsimp only [m3]; rw [Nat.xor_comm m1.val m2.val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hsum23 : h₂ + (h₁ + h₂) = h₁ := by rw [add_comm h₁ h₂, ← add_assoc, vec_add_self, zero_add]
    refine hrefute m2 m3 hm2_ne0 h23 (by rw [hxor23]; exact h31)
      (by rw [hm2_v, hm3_v]; exact h23_d)
      (by rw [hm2_v, hm3_v, hsum23]; rcases htwo2 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩; exact Or.inr (Or.inl ⟨b,a⟩); exact Or.inr (Or.inr ⟨b,a⟩); exact Or.inl ⟨a,b⟩)
      ⟨c₂, c₂ + c₁, ?_, ?_⟩
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m2) f x + c₂) * (f2Deriv (fin64ToVec m3) f x + (c₂ + c₁))) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm2_v, hm3_v, add_comm h₁ h₂, hQ_ident h₂ h₁ c₂ c₁ h12_symm x, mul_comm]
      rw [heq]; exact hQ₀_q
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m2) f x + c₂) * (f2Deriv (fin64ToVec m3) f x + (c₂ + c₁))) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm2_v, hm3_v, add_comm h₁ h₂, hQ_ident h₂ h₁ c₂ c₁ h12_symm x, mul_comm]
      rw [heq, hm2_v, hm3_v, hP3, add_comm (polarMat (f2Deriv h₁ f)), ← add_assoc, hP2self, zero_add]
      rcases hQ₀_pol with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (h.trans (add_comm _ _))))
  · have hxor31 : m3.val ^^^ m1.val = m2.val := by
      dsimp only [m3]; rw [Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    have hsum31 : (h₁ + h₂) + h₁ = h₂ := by rw [add_comm h₁ h₂, add_assoc, vec_add_self, add_zero]
    refine hrefute m3 m1 hm3_ne0 h31 (by rw [hxor31]; exact h12)
      (by rw [hm1_v, hm3_v]; exact h31_d)
      (by rw [hm1_v, hm3_v, hsum31]; rcases htwo2 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩; exact Or.inr (Or.inr ⟨a,b⟩); exact Or.inl ⟨b,a⟩; exact Or.inr (Or.inl ⟨b,a⟩))
      ⟨c₁ + c₂, c₁, ?_, ?_⟩
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m3) f x + (c₁ + c₂)) * (f2Deriv (fin64ToVec m1) f x + c₁)) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm1_v, hm3_v, mul_comm, hQ_ident h₁ h₂ c₁ c₂ hD12 x]
      rw [heq]; exact hQ₀_q
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m3) f x + (c₁ + c₂)) * (f2Deriv (fin64ToVec m1) f x + c₁)) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm1_v, hm3_v, mul_comm, hQ_ident h₁ h₂ c₁ c₂ hD12 x]
      rw [heq, hm1_v, hm3_v, hP3, add_comm (polarMat (f2Deriv h₁ f)), add_assoc, hP1self, add_zero]
      rcases hQ₀_pol with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl (h.trans (add_comm _ _)))
  · have hxor32 : m3.val ^^^ m2.val = m1.val := by simp [m3, Nat.xor_assoc]
    have hsum32 : (h₁ + h₂) + h₂ = h₁ := by rw [add_assoc, vec_add_self, add_zero]
    refine hrefute m3 m2 hm3_ne0 h32 (by rw [hxor32]; exact h21)
      (by rw [hm2_v, hm3_v]; exact h32_d)
      (by rw [hm2_v, hm3_v, hsum32]; rcases htwo2 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩; exact Or.inr (Or.inr ⟨b,a⟩); exact Or.inr (Or.inl ⟨b,a⟩); exact Or.inl ⟨b,a⟩)
      ⟨c₂ + c₁, c₂, ?_, ?_⟩
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m3) f x + (c₂ + c₁)) * (f2Deriv (fin64ToVec m2) f x + c₂)) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm2_v, hm3_v, add_comm h₁ h₂, mul_comm, hQ_ident h₂ h₁ c₂ c₁ h12_symm x, mul_comm]
      rw [heq]; exact hQ₀_q
    · have heq : (fun x => f x + (f2Deriv (fin64ToVec m3) f x + (c₂ + c₁)) * (f2Deriv (fin64ToVec m2) f x + c₂)) =
          (fun x => f x + (f2Deriv h₁ f x + c₁) * (f2Deriv h₂ f x + c₂)) := by
        ext x; rw [hm2_v, hm3_v, add_comm h₁ h₂, mul_comm, hQ_ident h₂ h₁ c₂ c₁ h12_symm x, mul_comm]
      rw [heq, hm2_v, hm3_v, hP3, add_assoc, hP2self, add_zero]
      rcases hQ₀_pol with h | h | h | h <;> simp [h]

/-! ### 7-Variable Reduced Forms `rk1F1`, `rk1F2` and `MC ≥ 5` -/

/-- The 4 homogeneous rank-2 basis polynomials `![c*g, b*g, c*d, b*d]` on `Vec 4 = ![b, c, d, g]`. -/
def rk1Basis4 : Fin 4 → BFun 4 :=
  ![fun x => x 1 * x 3, fun x => x 0 * x 3, fun x => x 1 * x 2, fun x => x 0 * x 2]

lemma isHomogSpan_rk1Basis4 : IsHomogSpan rk1Basis4 := by
  refine ⟨fun t => by fin_cases t <;> exact isQuad_mul_of_isAffine (isAffine_coord _) (isAffine_coord _), ?_, ?_⟩
  · intro v hv hpm
    have h13 := congr_fun (congr_fun hpm 1) 3
    have h03 := congr_fun (congr_fun hpm 0) 3
    have h12 := congr_fun (congr_fun hpm 1) 2
    have h02 := congr_fun (congr_fun hpm 0) 2
    simp only [polarMat, polarForm, rk1Basis4, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.zero_apply,
      Matrix.zero_apply] at h13 h03 h12 h02
    have hv0 : v 0 = 0 := by simpa [Pi.single_apply] using h13
    have hv1 : v 1 = 0 := by simpa [Pi.single_apply] using h03
    have hv2 : v 2 = 0 := by simpa [Pi.single_apply] using h12
    have hv3 : v 3 = 0 := by simpa [Pi.single_apply] using h02
    apply hv; ext i; fin_cases i <;> assumption
  · intro v hv hrk
    have hpf4 : ∀ (p q r s : ZMod 2), p * s + q * r = 1 →
        4 ≤ quadRank (fun x : Vec 4 => p * (x 1 * x 3) + q * (x 0 * x 3) + r * (x 1 * x 2) + s * (x 0 * x 2)) := by
      intro p q r s hdet
      let g : BFun 4 := fun x => p * (x 1 * x 3) + q * (x 0 * x 3) + r * (x 1 * x 2) + s * (x 0 * x 2)
      refine pf4_eq_one_imp_rank_ge_4 (polarMat g) (polarMat_diag g) (fun i j => polarForm_symm g _ _) 0 1 2 3 ?_
      unfold pf4
      have h01 : polarMat g 0 1 = 0 := by simp [polarMat, polarForm, g]
      have h02 : polarMat g 0 2 = s := by simp [polarMat, polarForm, g]
      have h13 : polarMat g 1 3 = p := by simp [polarMat, polarForm, g]
      have h03 : polarMat g 0 3 = q := by simp [polarMat, polarForm, g]
      have h12 : polarMat g 1 2 = r := by simp [polarMat, polarForm, g]
      rw [h01, h02, h13, h03, h12]; simpa [mul_comm] using hdet
    have hsum : (fun x : Vec 4 => ∑ t : Fin 4, v t * rk1Basis4 t x) =
        fun x => v 0 * (x 1 * x 3) + v 1 * (x 0 * x 3) + v 2 * (x 1 * x 2) + v 3 * (x 0 * x 2) := by
      ext x; simp [rk1Basis4, Fin.sum_univ_four]
    rw [hsum] at hrk ⊢
    rcases zmod2_eq_zero_or_one (v 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (v 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (v 2) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (v 3) with h3 | h3
    all_goals rw [h0, h1, h2, h3] at hrk ⊢
    · exfalso; apply hv; ext i; fin_cases i <;> assumption
    · exact ⟨![1,0,0,0], ![0,0,1,0], by decide, by decide, by decide, funext fun x => by simp [dotProduct, Fin.sum_univ_four]⟩
    · exact ⟨![0,1,0,0], ![0,0,1,0], by decide, by decide, by decide, funext fun x => by simp [dotProduct, Fin.sum_univ_four]⟩
    · exact ⟨![1,1,0,0], ![0,0,1,0], by decide, by decide, by decide, funext fun x => by simp [dotProduct, Fin.sum_univ_four]; ring⟩
    · exact ⟨![1,0,0,0], ![0,0,0,1], by decide, by decide, by decide, funext fun x => by simp [dotProduct, Fin.sum_univ_four]⟩
    · exact ⟨![1,0,0,0], ![0,0,1,1], by decide, by decide, by decide, funext fun x => by simp [dotProduct, Fin.sum_univ_four]; ring⟩
    · exfalso; have := hpf4 0 1 1 0 (by decide); omega
    · exfalso; have := hpf4 0 1 1 1 (by decide); omega
    · exact ⟨![0,1,0,0], ![0,0,0,1], by decide, by decide, by decide, funext fun x => by simp [dotProduct, Fin.sum_univ_four]⟩
    · exfalso; have := hpf4 1 0 0 1 (by decide); omega
    · exact ⟨![0,1,0,0], ![0,0,1,1], by decide, by decide, by decide, funext fun x => by simp [dotProduct, Fin.sum_univ_four]; ring⟩
    · exfalso; have := hpf4 1 0 1 1 (by decide); omega
    · exact ⟨![1,1,0,0], ![0,0,0,1], by decide, by decide, by decide, funext fun x => by simp [dotProduct, Fin.sum_univ_four]; ring⟩
    · exfalso; have := hpf4 1 1 0 1 (by decide); omega
    · exfalso; have := hpf4 1 1 1 0 (by decide); omega
    · exact ⟨![1,1,0,0], ![0,0,1,1], by decide, by decide, by decide, funext fun x => by simp [dotProduct, Fin.sum_univ_four]; ring⟩

/-- Type 1 & Type 2 7-variable reductions on `![b, c, d, g, f, h, i]`:
- `rk1F false = f*b*g + h*c*d + i*b*d` (`F₁(0)`),
- `rk1F true  = f*b*g + h*c*d + i*(b*d + c*g)` (`F₂(0)`). -/
def rk1F (typ : Bool) : BFun 7 := fun x =>
  x 4 * x 0 * x 3 + x 5 * x 1 * x 2 + x 6 * x 0 * x 2 + (if typ then x 6 * x 1 * x 3 else 0)

lemma isCubic_rk1F (typ : Bool) : IsCubic (rk1F typ) := by
  have hm3 : ∀ (i j k : Fin 7), IsCubic (fun x : Vec 7 => x i * x j * x k) := fun i j k => by
    simpa [mul_assoc] using isCubic_coord_mul3 (n := 7) i j k
  cases typ
  · have heq : rk1F false = (fun x => x 4 * x 0 * x 3) + (fun x => x 5 * x 1 * x 2) + (fun x => x 6 * x 0 * x 2) := by
      ext x; simp [rk1F]
    rw [heq]; exact isCubic_add (isCubic_add (hm3 4 0 3) (hm3 5 1 2)) (hm3 6 0 2)
  · have heq : rk1F true = (fun x => x 4 * x 0 * x 3) + (fun x => x 5 * x 1 * x 2) +
        (fun x => x 6 * x 0 * x 2) + (fun x => x 6 * x 1 * x 3) := by
      ext x; simp [rk1F]
    rw [heq]; exact isCubic_add (isCubic_add (isCubic_add (hm3 4 0 3) (hm3 5 1 2)) (hm3 6 0 2)) (hm3 6 1 3)

/-- Pivot coordinate `0, 1, 2` (for `f, h, i` = indices `4, 5, 6` of `Vec 7`) for nonzero `u2 : Fin 8`. -/
def rk1SubPiv (u2 : Fin 8) : Fin 3 :=
  if bit8 u2.val 0 then 0 else if bit8 u2.val 1 then 1 else 2

/-- Affine hyperplane embedding `Vec 6 → Vec 7` for `u2 · (f, h, i) + lam · (b, c, d, g) = c2`. -/
def rk1SubShift (u2 : Fin 8) (c2 : Bool) : Vec 7 :=
  (boolToZ2 c2) • Pi.single (Fin.natAdd 4 (rk1SubPiv u2)) 1

def rk1SubLin (u2 : Fin 8) (lam : Fin 16) : Vec 6 →ₗ[ZMod 2] Vec 7 where
  toFun y :=
    let x4 : Vec 4 := fun i => y (Fin.castAdd 2 i)
    let zr : Vec 2 := fun j => y (Fin.natAdd 4 j)
    let p : Fin 3 := rk1SubPiv u2
    let pv : ZMod 2 :=
      (∑ i : Fin 4, boolToZ2 (bit8 lam.val i.val) * x4 i) +
      (∑ j : Fin 2, boolToZ2 (bit8 u2.val (p.succAbove j).val) * zr j)
    Fin.append x4 (p.insertNth (α := fun _ => ZMod 2) pv zr)
  map_add' y₁ y₂ := by
    ext k; refine Fin.addCases (m := 4) (n := 3) ?_ ?_ k
    · intro a; simp [Fin.append_left]
    · intro b; simp only [Fin.append_right, Pi.add_apply]
      refine Fin.succAboveCases (rk1SubPiv u2) ?_ ?_ b
      · simp only [Fin.insertNth_apply_same, mul_add, Finset.sum_add_distrib]; ring
      · intro j; simp [Fin.insertNth_apply_succAbove]
  map_smul' c y := by
    ext k; refine Fin.addCases (m := 4) (n := 3) ?_ ?_ k
    · intro a; simp [Fin.append_left]
    · intro b; simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      refine Fin.succAboveCases (rk1SubPiv u2) ?_ ?_ b
      · simp only [Fin.insertNth_apply_same, mul_add, Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun _ _ => by ring)
      · intro j; simp [Fin.insertNth_apply_succAbove]

lemma rk1Sub_dot (u2 : Fin 8) (hu2 : u2.val ≠ 0) (lam : Fin 16) (c2 : Bool) (y : Vec 6) :
    (Fin.append (fun i : Fin 4 => boolToZ2 (bit8 lam.val i.val))
      (fun s : Fin 3 => boolToZ2 (bit8 u2.val s.val))) ⬝ᵥ
      (rk1SubShift u2 c2 + rk1SubLin u2 lam y) = boolToZ2 c2 := by
  have hpiv : boolToZ2 (bit8 u2.val (rk1SubPiv u2).val) = 1 := by
    revert u2 hu2; decide
  dsimp only [rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h1 : (Fin.append (fun i : Fin 4 => boolToZ2 (bit8 lam.val i.val))
      (fun s : Fin 3 => boolToZ2 (bit8 u2.val s.val))) ⬝ᵥ
      Pi.single (Fin.natAdd 4 (rk1SubPiv u2)) (1 : ZMod 2) = 1 := by
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fin.append_right, hpiv]
  have h2 : (Fin.append (fun i : Fin 4 => boolToZ2 (bit8 lam.val i.val))
      (fun s : Fin 3 => boolToZ2 (bit8 u2.val s.val))) ⬝ᵥ
      Fin.append (fun i : Fin 4 => y (Fin.castAdd 2 i))
        ((rk1SubPiv u2).insertNth (α := fun _ => ZMod 2)
          ((∑ i : Fin 4, boolToZ2 (bit8 lam.val i.val) * y (Fin.castAdd 2 i)) +
           (∑ j : Fin 2, boolToZ2 (bit8 u2.val ((rk1SubPiv u2).succAbove j).val) * y (Fin.natAdd 4 j)))
          (fun j : Fin 2 => y (Fin.natAdd 4 j))) = 0 := by
    simp only [dotProduct]
    rw [Fin.sum_univ_add (a := 4) (b := 3)]
    simp only [Fin.append_left, Fin.append_right]
    rw [Fin.sum_univ_succAbove _ (rk1SubPiv u2)]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hpiv, one_mul]
    set Sx := ∑ i : Fin 4, boolToZ2 (bit8 lam.val i.val) * y (Fin.castAdd 2 i)
    set Sz := ∑ j : Fin 2, boolToZ2 (bit8 u2.val ((rk1SubPiv u2).succAbove j).val) * y (Fin.natAdd 4 j)
    have h2' : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc Sx + (Sx + Sz + Sz) = 2 * (Sx + Sz) := by ring
      _ = 0 := by rw [h2', zero_mul]
  rw [h1, mul_one, h2, add_zero]

/-- Bitwise evaluator for `rk1F typ (rk1SubShift u2 c2 + rk1SubLin u2 lam (fin64ToVec y))`. -/
def rk1SubEval (typ : Bool) (u2 : Fin 8) (lam : Fin 16) (c2 : Bool) (y : Fin 64) : Bool :=
  let b := bit8 y.val 0; let c := bit8 y.val 1; let d := bit8 y.val 2; let g := bit8 y.val 3
  let r0 := bit8 y.val 4; let r1 := bit8 y.val 5
  let p := (rk1SubPiv u2).val
  let lsum := xor (xor (bit8 lam.val 0 && b) (bit8 lam.val 1 && c))
                  (xor (bit8 lam.val 2 && d) (bit8 lam.val 3 && g))
  let (f, h, i) :=
    if p == 0 then
      (xor (xor c2 lsum) (xor (bit8 u2.val 1 && r0) (bit8 u2.val 2 && r1)), r0, r1)
    else if p == 1 then
      (r0, xor (xor c2 lsum) (xor (bit8 u2.val 0 && r0) (bit8 u2.val 2 && r1)), r1)
    else
      (r0, r1, xor (xor c2 lsum) (xor (bit8 u2.val 0 && r0) (bit8 u2.val 1 && r1)))
  xor (xor (f && b && g) (h && c && d)) (xor (i && b && d) (if typ then i && c && g else false))

lemma rk1SubEval_eq (typ : Bool) (u2 : Fin 8) (lam : Fin 16) (c2 : Bool) (y : Fin 64) :
    rk1F typ (rk1SubShift u2 c2 + rk1SubLin u2 lam (fin64ToVec y)) =
    boolToZ2 (rk1SubEval typ u2 lam c2 y) := by
  let v : Vec 7 := rk1SubShift u2 c2 + rk1SubLin u2 lam (fin64ToVec y)
  have hv_x : ∀ i : Fin 4, v (Fin.castAdd 3 i) = boolToZ2 (bit8 y.val i.val) := by
    intro i
    dsimp only [v, rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : Fin.castAdd 3 i ≠ Fin.natAdd 4 (rk1SubPiv u2) := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    rw [Pi.single_eq_of_ne hne, mul_zero, zero_add, Fin.append_left]; rfl
  let lsum := xor (xor (bit8 lam.val 0 && bit8 y.val 0) (bit8 lam.val 1 && bit8 y.val 1))
                  (xor (bit8 lam.val 2 && bit8 y.val 2) (bit8 lam.val 3 && bit8 y.val 3))
  have hl_eq : (∑ i : Fin 4, boolToZ2 (bit8 lam.val i.val) * fin64ToVec y (Fin.castAdd 2 i)) = boolToZ2 lsum := by
    simp only [lsum, Fin.sum_univ_four, fin64ToVec, boolToZ2_xor, boolToZ2_and]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Fin.val_castAdd]
    ring
  have hv_piv : v (Fin.natAdd 4 (rk1SubPiv u2)) = boolToZ2 c2 + boolToZ2 lsum +
      (boolToZ2 (bit8 u2.val ((rk1SubPiv u2).succAbove 0).val) * boolToZ2 (bit8 y.val 4) +
       boolToZ2 (bit8 u2.val ((rk1SubPiv u2).succAbove 1).val) * boolToZ2 (bit8 y.val 5)) := by
    dsimp only [v, rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_same, mul_one, Fin.append_right, Fin.insertNth_apply_same, hl_eq, Fin.sum_univ_two]
    simp only [fin64ToVec, Fin.val_natAdd, Fin.val_zero, Fin.val_one]; ring
  have hv_sa0 : v (Fin.natAdd 4 ((rk1SubPiv u2).succAbove 0)) = boolToZ2 (bit8 y.val 4) := by
    dsimp only [v, rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : Fin.natAdd 4 ((rk1SubPiv u2).succAbove 0) ≠ Fin.natAdd 4 (rk1SubPiv u2) :=
      fun h => Fin.succAbove_ne (rk1SubPiv u2) 0 (Fin.natAdd_inj 4 |>.mp h)
    rw [Pi.single_eq_of_ne hne, mul_zero, zero_add, Fin.append_right, Fin.insertNth_apply_succAbove]; rfl
  have hv_sa1 : v (Fin.natAdd 4 ((rk1SubPiv u2).succAbove 1)) = boolToZ2 (bit8 y.val 5) := by
    dsimp only [v, rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : Fin.natAdd 4 ((rk1SubPiv u2).succAbove 1) ≠ Fin.natAdd 4 (rk1SubPiv u2) :=
      fun h => Fin.succAbove_ne (rk1SubPiv u2) 1 (Fin.natAdd_inj 4 |>.mp h)
    rw [Pi.single_eq_of_ne hne, mul_zero, zero_add, Fin.append_right, Fin.insertNth_apply_succAbove]; rfl
  have h0 : v 0 = boolToZ2 (bit8 y.val 0) := hv_x 0
  have h1 : v 1 = boolToZ2 (bit8 y.val 1) := hv_x 1
  have h2 : v 2 = boolToZ2 (bit8 y.val 2) := hv_x 2
  have h3 : v 3 = boolToZ2 (bit8 y.val 3) := hv_x 3
  have hbf : boolToZ2 false = 0 := rfl
  have hna0 : (Fin.natAdd 4 (0 : Fin 3) : Fin 7) = 4 := rfl
  have hna1 : (Fin.natAdd 4 (1 : Fin 3) : Fin 7) = 5 := rfl
  have hna2 : (Fin.natAdd 4 (2 : Fin 3) : Fin 7) = 6 := rfl
  change rk1F typ v = _
  have hvp : rk1SubPiv u2 = 0 ∨ rk1SubPiv u2 = 1 ∨ rk1SubPiv u2 = 2 := by
    have := (rk1SubPiv u2).isLt; omega
  rcases hvp with hp | hp | hp
  · rw [hp] at hv_piv hv_sa0 hv_sa1
    have h4 : v 4 = boolToZ2 c2 + boolToZ2 lsum +
        (boolToZ2 (bit8 u2.val 1) * boolToZ2 (bit8 y.val 4) +
         boolToZ2 (bit8 u2.val 2) * boolToZ2 (bit8 y.val 5)) := by
      rw [show (0 : Fin 3).succAbove 0 = 1 by decide, show (0 : Fin 3).succAbove 1 = 2 by decide, hna0] at hv_piv
      exact hv_piv
    have h5 : v 5 = boolToZ2 (bit8 y.val 4) := by
      rw [show (0 : Fin 3).succAbove 0 = 1 by decide, hna1] at hv_sa0; exact hv_sa0
    have h6 : v 6 = boolToZ2 (bit8 y.val 5) := by
      rw [show (0 : Fin 3).succAbove 1 = 2 by decide, hna2] at hv_sa1; exact hv_sa1
    dsimp only [rk1F, rk1SubEval]; rw [hp]
    simp only [Fin.val_zero, beq_self_eq_true, ↓reduceIte, h0, h1, h2, h3, h4, h5, h6]
    cases typ
    · simp only [lsum, Bool.false_eq_true, ↓reduceIte, boolToZ2_xor, boolToZ2_and, hbf, add_zero]
    · simp only [lsum, ↓reduceIte, boolToZ2_xor, boolToZ2_and]; ring
  · rw [hp] at hv_piv hv_sa0 hv_sa1
    have h4 : v 4 = boolToZ2 (bit8 y.val 4) := by
      rw [show (1 : Fin 3).succAbove 0 = 0 by decide, hna0] at hv_sa0; exact hv_sa0
    have h5 : v 5 = boolToZ2 c2 + boolToZ2 lsum +
        (boolToZ2 (bit8 u2.val 0) * boolToZ2 (bit8 y.val 4) +
         boolToZ2 (bit8 u2.val 2) * boolToZ2 (bit8 y.val 5)) := by
      rw [show (1 : Fin 3).succAbove 0 = 0 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide, hna1] at hv_piv
      exact hv_piv
    have h6 : v 6 = boolToZ2 (bit8 y.val 5) := by
      rw [show (1 : Fin 3).succAbove 1 = 2 by decide, hna2] at hv_sa1; exact hv_sa1
    dsimp only [rk1F, rk1SubEval]; rw [hp]
    simp only [Fin.val_one, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      h0, h1, h2, h3, h4, h5, h6]
    cases typ
    · simp only [lsum, Bool.false_eq_true, ↓reduceIte, boolToZ2_xor, boolToZ2_and, hbf, add_zero]
    · simp only [lsum, ↓reduceIte, boolToZ2_xor, boolToZ2_and]; ring
  · rw [hp] at hv_piv hv_sa0 hv_sa1
    have h4 : v 4 = boolToZ2 (bit8 y.val 4) := by
      rw [show (2 : Fin 3).succAbove 0 = 0 by decide, hna0] at hv_sa0; exact hv_sa0
    have h5 : v 5 = boolToZ2 (bit8 y.val 5) := by
      rw [show (2 : Fin 3).succAbove 1 = 1 by decide, hna1] at hv_sa1; exact hv_sa1
    have h6 : v 6 = boolToZ2 c2 + boolToZ2 lsum +
        (boolToZ2 (bit8 u2.val 0) * boolToZ2 (bit8 y.val 4) +
         boolToZ2 (bit8 u2.val 1) * boolToZ2 (bit8 y.val 5)) := by
      rw [show (2 : Fin 3).succAbove 0 = 0 by decide, show (2 : Fin 3).succAbove 1 = 1 by decide, hna2] at hv_piv
      exact hv_piv
    dsimp only [rk1F, rk1SubEval]; rw [hp]
    simp only [Fin.val_two, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, h0, h1, h2, h3, h4, h5, h6]
    cases typ
    · simp only [lsum, Bool.false_eq_true, ↓reduceIte, boolToZ2_xor, boolToZ2_and, hbf, add_zero]
    · simp only [lsum, ↓reduceIte, boolToZ2_xor, boolToZ2_and]; ring

/-- Fast `decide` blocks certifying all 208 `HasNoLinStruct` 6-var restrictions (`c2 = false`)! -/
private lemma rk1_kill_f1_u1 : (List.finRange 16).all (fun lam =>
    if !bit8 lam.val 1 then true else mc3StrictKills (pack64 (rk1SubEval false 1 lam false))) = true := by decide
private lemma rk1_kill_f1_u2 : (List.finRange 16).all (fun lam =>
    if !bit8 lam.val 3 then true else mc3StrictKills (pack64 (rk1SubEval false 2 lam false))) = true := by decide
private lemma rk1_kill_f1_u3 : (List.finRange 16).all (fun lam =>
    mc3StrictKills (pack64 (rk1SubEval false 3 lam false))) = true := by decide
private lemma rk1_kill_f1_u4 : (List.finRange 16).all (fun lam =>
    mc3StrictKills (pack64 (rk1SubEval false 4 lam false))) = true := by decide
private lemma rk1_kill_f1_u5 : (List.finRange 16).all (fun lam =>
    mc3StrictKills (pack64 (rk1SubEval false 5 lam false))) = true := by decide
private lemma rk1_kill_f1_u6 : (List.finRange 16).all (fun lam =>
    mc3StrictKills (pack64 (rk1SubEval false 6 lam false))) = true := by decide
private lemma rk1_kill_f1_u7 : (List.finRange 16).all (fun lam =>
    mc3StrictKills (pack64 (rk1SubEval false 7 lam false))) = true := by decide
private lemma rk1_kill_f2_u1 : (List.finRange 16).all (fun lam =>
    mc3StrictKills (pack64 (rk1SubEval true 1 lam false))) = true := by decide
private lemma rk1_kill_f2_u2 : (List.finRange 16).all (fun lam =>
    mc3StrictKills (pack64 (rk1SubEval true 2 lam false))) = true := by decide
private lemma rk1_kill_f2_u3 : (List.finRange 16).all (fun lam =>
    mc3StrictKills (pack64 (rk1SubEval true 3 lam false))) = true := by decide
private lemma rk1_kill_f2_u4a : (List.finRange 8).all (fun k =>
    mc3StrictKills (pack64 (rk1SubEval true 4 ⟨k.val, by omega⟩ false))) = true := by decide
private lemma rk1_kill_f2_u4b : (List.finRange 8).all (fun k =>
    mc3StrictKills (pack64 (rk1SubEval true 4 ⟨8 + k.val, by omega⟩ false))) = true := by decide
private lemma rk1_kill_f2_u5a : (List.finRange 8).all (fun k =>
    mc3StrictKills (pack64 (rk1SubEval true 5 ⟨k.val, by omega⟩ false))) = true := by decide
private lemma rk1_kill_f2_u5b : (List.finRange 8).all (fun k =>
    mc3StrictKills (pack64 (rk1SubEval true 5 ⟨8 + k.val, by omega⟩ false))) = true := by decide
private lemma rk1_kill_f2_u6a : (List.finRange 8).all (fun k =>
    mc3StrictKills (pack64 (rk1SubEval true 6 ⟨k.val, by omega⟩ false))) = true := by decide
private lemma rk1_kill_f2_u6b : (List.finRange 8).all (fun k =>
    mc3StrictKills (pack64 (rk1SubEval true 6 ⟨8 + k.val, by omega⟩ false))) = true := by decide
private lemma rk1_kill_f2_u7 : (List.finRange 16).all (fun lam =>
    mc3StrictKills (pack64 (rk1SubEval true 7 lam false))) = true := by decide

private lemma rk1_kill_f2_u4 (lam : Fin 16) :
    mc3StrictKills (pack64 (rk1SubEval true 4 lam false)) = true := by
  by_cases h8 : lam.val < 8
  · have h := List.all_eq_true.mp rk1_kill_f2_u4a ⟨lam.val, h8⟩ (List.mem_finRange _)
    have heq : (⟨lam.val, by omega⟩ : Fin 16) = lam := Fin.ext rfl
    dsimp only at h; rw [heq] at h; exact h
  · have h := List.all_eq_true.mp rk1_kill_f2_u4b ⟨lam.val - 8, by omega⟩ (List.mem_finRange _)
    have heq : (⟨8 + (lam.val - 8), by omega⟩ : Fin 16) = lam := Fin.ext (by dsimp; omega)
    dsimp only at h; rw [heq] at h; exact h

private lemma rk1_kill_f2_u5 (lam : Fin 16) :
    mc3StrictKills (pack64 (rk1SubEval true 5 lam false)) = true := by
  by_cases h8 : lam.val < 8
  · have h := List.all_eq_true.mp rk1_kill_f2_u5a ⟨lam.val, h8⟩ (List.mem_finRange _)
    have heq : (⟨lam.val, by omega⟩ : Fin 16) = lam := Fin.ext rfl
    dsimp only at h; rw [heq] at h; exact h
  · have h := List.all_eq_true.mp rk1_kill_f2_u5b ⟨lam.val - 8, by omega⟩ (List.mem_finRange _)
    have heq : (⟨8 + (lam.val - 8), by omega⟩ : Fin 16) = lam := Fin.ext (by dsimp; omega)
    dsimp only at h; rw [heq] at h; exact h

private lemma rk1_kill_f2_u6 (lam : Fin 16) :
    mc3StrictKills (pack64 (rk1SubEval true 6 lam false)) = true := by
  by_cases h8 : lam.val < 8
  · have h := List.all_eq_true.mp rk1_kill_f2_u6a ⟨lam.val, h8⟩ (List.mem_finRange _)
    have heq : (⟨lam.val, by omega⟩ : Fin 16) = lam := Fin.ext rfl
    dsimp only at h; rw [heq] at h; exact h
  · have h := List.all_eq_true.mp rk1_kill_f2_u6b ⟨lam.val - 8, by omega⟩ (List.mem_finRange _)
    have heq : (⟨8 + (lam.val - 8), by omega⟩ : Fin 16) = lam := Fin.ext (by dsimp; omega)
    dsimp only at h; rw [heq] at h; exact h

/-- Factored `need_B` Branch 1 (`u2 = 1, lam_c = false`): reduces to `mc_rk1G0_ge_4`! -/
private lemma rk1_needB_u1 (lam : Fin 16) (hlc : bit8 lam.val 1 = false)
    (C' : MCCircuit 6 1) (hsz' : C'.mcSize ≤ 3)
    (hC' : C'.computes (fun _ y => rk1F false (rk1SubShift 1 (!(xor (bit8 lam.val 0) (bit8 lam.val 3))) + rk1SubLin 1 lam y))) :
    False := by
  let c2b : Bool := !(xor (bit8 lam.val 0) (bit8 lam.val 3))
  let ld : ZMod 2 := boolToZ2 (bit8 lam.val 2)
  let A : Vec 6 →ₗ[ZMod 2] Vec 6 :=
    { toFun := fun x => ![x 0, x 1, x 2, x 3, x 4, x 5 + ld * x 3]
      map_add' := fun x y => by ext j; fin_cases j <;> simp [mul_add]; ring
      map_smul' := fun c x => by ext j; fin_cases j <;> simp [smul_eq_mul]; ring }
  have hG0_eq : ∀ x : Vec 6, rk1F false (rk1SubShift 1 c2b + rk1SubLin 1 lam (A x)) = rk1G0 x := by
    intro x
    have hsum_bg : boolToZ2 c2b + boolToZ2 (bit8 lam.val 0) + boolToZ2 (bit8 lam.val 3) = 1 := by
      dsimp only [c2b]; cases bit8 lam.val 0 <;> cases bit8 lam.val 3 <;> decide
    have hp0 : rk1SubPiv 1 = 0 := by decide
    let w : Vec 7 := rk1SubShift 1 c2b + rk1SubLin 1 lam (A x)
    have hw_x : ∀ i : Fin 4, w (Fin.castAdd 3 i) = A x (Fin.castAdd 2 i) := by
      intro i
      dsimp only [w, rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hne : Fin.castAdd 3 i ≠ Fin.natAdd 4 (rk1SubPiv 1) := by
        intro h; have := congr_arg Fin.val h; simp at this; omega
      rw [Pi.single_eq_of_ne hne, mul_zero, zero_add, Fin.append_left]
    have hw0 : w 0 = x 0 := hw_x 0
    have hw1 : w 1 = x 1 := hw_x 1
    have hw2 : w 2 = x 2 := hw_x 2
    have hw3 : w 3 = x 3 := hw_x 3
    have hw4 : w 4 = boolToZ2 c2b + boolToZ2 (bit8 lam.val 0) * x 0 + ld * x 2 + boolToZ2 (bit8 lam.val 3) * x 3 := by
      change (rk1SubShift 1 c2b + rk1SubLin 1 lam (A x)) (Fin.natAdd 4 (0 : Fin 3)) = _
      dsimp only [rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hp0, Pi.single_eq_same, mul_one, Fin.append_right, Fin.insertNth_apply_same]
      have hbf : boolToZ2 false = 0 := rfl
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, hlc,
        show bit8 1 ((0 : Fin 3).succAbove 0).val = false by decide,
        show bit8 1 ((0 : Fin 3).succAbove 1).val = false by decide,
        hbf, zero_mul, add_zero]
      change boolToZ2 c2b + (boolToZ2 (bit8 lam.val 0) * x 0 + boolToZ2 (bit8 lam.val 2) * x 2 +
        boolToZ2 (bit8 lam.val 3) * x 3) = _
      dsimp only [ld]; ring
    have hw5 : w 5 = x 4 := by
      change (rk1SubShift 1 c2b + rk1SubLin 1 lam (A x)) (Fin.natAdd 4 ((0 : Fin 3).succAbove 0)) = _
      dsimp only [rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hp0, Pi.single_eq_of_ne (by decide), mul_zero, zero_add, Fin.append_right, Fin.insertNth_apply_succAbove]; rfl
    have hw6 : w 6 = x 5 + ld * x 3 := by
      change (rk1SubShift 1 c2b + rk1SubLin 1 lam (A x)) (Fin.natAdd 4 ((0 : Fin 3).succAbove 1)) = _
      dsimp only [rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hp0, Pi.single_eq_of_ne (by decide), mul_zero, zero_add, Fin.append_right, Fin.insertNth_apply_succAbove]; rfl
    change rk1F false w = rk1G0 x
    simp only [rk1F, rk1G0, Bool.false_eq_true, ↓reduceIte, add_zero, hw0, hw1, hw2, hw3, hw4, hw5, hw6]
    have hx0sq : x 0 * x 0 = x 0 := zmod2_mul_self _
    have hx3sq : x 3 * x 3 = x 3 := zmod2_mul_self _
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc (boolToZ2 c2b + boolToZ2 (bit8 lam.val 0) * x 0 + ld * x 2 + boolToZ2 (bit8 lam.val 3) * x 3) * x 0 * x 3 +
          x 4 * x 1 * x 2 + (x 5 + ld * x 3) * x 0 * x 2
        = boolToZ2 c2b * (x 0 * x 3) + boolToZ2 (bit8 lam.val 0) * (x 0 * x 0) * x 3 +
          boolToZ2 (bit8 lam.val 3) * x 0 * (x 3 * x 3) +
          x 2 * (x 4 * x 1 + x 5 * x 0) + 2 * (ld * x 0 * x 2 * x 3) := by ring
      _ = (boolToZ2 c2b + boolToZ2 (bit8 lam.val 0) + boolToZ2 (bit8 lam.val 3)) * (x 3 * x 0) +
          x 2 * (x 4 * x 1 + x 5 * x 0) := by rw [hx0sq, hx3sq, h2, zero_mul, add_zero]; ring
      _ = x 3 * x 0 + x 2 * (x 4 * x 1 + x 5 * x 0) := by rw [hsum_bg, one_mul]
  have hC'' : (C'.compLinear A).computes (fun _ => rk1G0) := fun x j => by
    rw [C'.compLinear_computes A hC' x j]; exact hG0_eq x
  have hge4 := mc_rk1G0_ge_4 (C'.compLinear A) hC''
  simp only [MCCircuit.compLinear, MCCircuit.substAffine] at hge4; omega

/-- Factored `need_B` Branch 2 (`u2 = 2, lam_g = false`): reduces to `mc_rk1G0_ge_4`! -/
private lemma rk1_needB_u2 (lam : Fin 16) (hlg : bit8 lam.val 3 = false)
    (C' : MCCircuit 6 1) (hsz' : C'.mcSize ≤ 3)
    (hC' : C'.computes (fun _ y => rk1F false (rk1SubShift 2 (!(xor (bit8 lam.val 1) (bit8 lam.val 2))) + rk1SubLin 2 lam y))) :
    False := by
  let c2b : Bool := !(xor (bit8 lam.val 1) (bit8 lam.val 2))
  let lb : ZMod 2 := boolToZ2 (bit8 lam.val 0)
  let A : Vec 6 →ₗ[ZMod 2] Vec 6 :=
    { toFun := fun x => ![x 2, x 3, x 0, x 1, x 4, x 5 + lb * x 3]
      map_add' := fun x y => by ext j; fin_cases j <;> simp [mul_add]; ring
      map_smul' := fun c x => by ext j; fin_cases j <;> simp [smul_eq_mul]; ring }
  have hG0_eq : ∀ x : Vec 6, rk1F false (rk1SubShift 2 c2b + rk1SubLin 2 lam (A x)) = rk1G0 x := by
    intro x
    have hsum_cd : boolToZ2 c2b + boolToZ2 (bit8 lam.val 1) + boolToZ2 (bit8 lam.val 2) = 1 := by
      dsimp only [c2b]; cases bit8 lam.val 1 <;> cases bit8 lam.val 2 <;> decide
    have hp1 : rk1SubPiv 2 = 1 := by decide
    let w : Vec 7 := rk1SubShift 2 c2b + rk1SubLin 2 lam (A x)
    have hw_x : ∀ i : Fin 4, w (Fin.castAdd 3 i) = A x (Fin.castAdd 2 i) := by
      intro i
      dsimp only [w, rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hne : Fin.castAdd 3 i ≠ Fin.natAdd 4 (rk1SubPiv 2) := by
        intro h; have := congr_arg Fin.val h; simp at this; omega
      rw [Pi.single_eq_of_ne hne, mul_zero, zero_add, Fin.append_left]
    have hw0 : w 0 = x 2 := hw_x 0
    have hw1 : w 1 = x 3 := hw_x 1
    have hw2 : w 2 = x 0 := hw_x 2
    have hw3 : w 3 = x 1 := hw_x 3
    have hw4 : w 4 = x 4 := by
      change (rk1SubShift 2 c2b + rk1SubLin 2 lam (A x)) (Fin.natAdd 4 ((1 : Fin 3).succAbove 0)) = _
      dsimp only [rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hp1, Pi.single_eq_of_ne (by decide), mul_zero, zero_add, Fin.append_right, Fin.insertNth_apply_succAbove]; rfl
    have hw5 : w 5 = boolToZ2 c2b + lb * x 2 + boolToZ2 (bit8 lam.val 1) * x 3 + boolToZ2 (bit8 lam.val 2) * x 0 := by
      change (rk1SubShift 2 c2b + rk1SubLin 2 lam (A x)) (Fin.natAdd 4 (1 : Fin 3)) = _
      dsimp only [rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hp1, Pi.single_eq_same, mul_one, Fin.append_right, Fin.insertNth_apply_same]
      have hbf : boolToZ2 false = 0 := rfl
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl, hlg,
        show bit8 2 ((1 : Fin 3).succAbove 0).val = false by decide,
        show bit8 2 ((1 : Fin 3).succAbove 1).val = false by decide,
        hbf, zero_mul, add_zero]
      change boolToZ2 c2b + (boolToZ2 (bit8 lam.val 0) * x 2 + boolToZ2 (bit8 lam.val 1) * x 3 +
        boolToZ2 (bit8 lam.val 2) * x 0) = _
      dsimp only [lb]; ring
    have hw6 : w 6 = x 5 + lb * x 3 := by
      change (rk1SubShift 2 c2b + rk1SubLin 2 lam (A x)) (Fin.natAdd 4 ((1 : Fin 3).succAbove 1)) = _
      dsimp only [rk1SubShift, rk1SubLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hp1, Pi.single_eq_of_ne (by decide), mul_zero, zero_add, Fin.append_right, Fin.insertNth_apply_succAbove]; rfl
    change rk1F false w = rk1G0 x
    simp only [rk1F, rk1G0, Bool.false_eq_true, ↓reduceIte, add_zero, hw0, hw1, hw2, hw3, hw4, hw5, hw6]
    have hx0sq : x 0 * x 0 = x 0 := zmod2_mul_self _
    have hx3sq : x 3 * x 3 = x 3 := zmod2_mul_self _
    have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
    calc x 4 * x 2 * x 1 +
          (boolToZ2 c2b + lb * x 2 + boolToZ2 (bit8 lam.val 1) * x 3 + boolToZ2 (bit8 lam.val 2) * x 0) * x 3 * x 0 +
          (x 5 + lb * x 3) * x 2 * x 0
        = boolToZ2 c2b * (x 3 * x 0) + boolToZ2 (bit8 lam.val 1) * (x 3 * x 3) * x 0 +
          boolToZ2 (bit8 lam.val 2) * x 3 * (x 0 * x 0) +
          x 2 * (x 4 * x 1 + x 5 * x 0) + 2 * (lb * x 0 * x 2 * x 3) := by ring
      _ = (boolToZ2 c2b + boolToZ2 (bit8 lam.val 1) + boolToZ2 (bit8 lam.val 2)) * (x 3 * x 0) +
          x 2 * (x 4 * x 1 + x 5 * x 0) := by rw [hx0sq, hx3sq, h2, zero_mul, add_zero]; ring
      _ = x 3 * x 0 + x 2 * (x 4 * x 1 + x 5 * x 0) := by rw [hsum_cd, one_mul]
  have hC'' : (C'.compLinear A).computes (fun _ => rk1G0) := fun x j => by
    rw [C'.compLinear_computes A hC' x j]; exact hG0_eq x
  have hge4 := mc_rk1G0_ge_4 (C'.compLinear A) hC''
  simp only [MCCircuit.compLinear, MCCircuit.substAffine] at hge4; omega

/-- Both 7-variable reductions `rk1F false` (`F₁(0)`) and `rk1F true` (`F₂(0)`) satisfy `MC ≥ 5`! -/
theorem mc_rk1F_ge_5 (typ : Bool) (C : MCCircuit 7 1) (hC : C.computes (fun _ => rk1F typ)) :
    5 ≤ C.mcSize := by
  by_contra hlt
  have hsz : C.mcSize ≤ 4 := by omega
  -- 1. By `no_pure_x_gate_of_homog_z_coeffs` (`r = 3`, `k ≤ 4`), Gate 0 MUST touch `(f, h, i)`!
  let T : Fin 3 → BFun 4 :=
    ![fun x => x 0 * x 3, fun x => x 1 * x 2, fun x => x 0 * x 2 + (if typ then x 1 * x 3 else 0)]
  have hlin : ∀ (x : Vec 4) (z : Vec 3), rk1F typ (Fin.append x z) = 0 + ∑ t : Fin 3, z t * T t x := by
    intro x z
    have hx0 : Fin.append x z (0 : Fin 7) = x 0 := Fin.append_left x z 0
    have hx1 : Fin.append x z (1 : Fin 7) = x 1 := Fin.append_left x z 1
    have hx2 : Fin.append x z (2 : Fin 7) = x 2 := Fin.append_left x z 2
    have hx3 : Fin.append x z (3 : Fin 7) = x 3 := Fin.append_left x z 3
    have hz0 : Fin.append x z (4 : Fin 7) = z 0 := Fin.append_right x z 0
    have hz1 : Fin.append x z (5 : Fin 7) = z 1 := Fin.append_right x z 1
    have hz2 : Fin.append x z (6 : Fin 7) = z 2 := Fin.append_right x z 2
    cases typ <;> simp [rk1F, T, Fin.sum_univ_three, hx0, hx1, hx2, hx3, hz0, hz1, hz2] <;> ring
  have hT : IsHomogSpan T := by
    have hlift : ∀ v : Vec 3, v ≠ 0 → ∃ w : Vec 4, w ≠ 0 ∧
        (fun x => ∑ t : Fin 3, v t * T t x) = (fun x => ∑ s : Fin 4, w s * rk1Basis4 s x) := by
      intro v hv
      refine ⟨![if typ then v 2 else 0, v 0, v 1, v 2], ?_, ?_⟩
      · intro hw; apply hv; ext i; fin_cases i
        · have := congr_fun hw 1; simpa using this
        · have := congr_fun hw 2; simpa using this
        · have := congr_fun hw 3; simpa using this
      · ext x; cases typ
        · simp [T, rk1Basis4, Fin.sum_univ_three, Fin.sum_univ_four]
        · simp [T, rk1Basis4, Fin.sum_univ_three, Fin.sum_univ_four]; ring
    refine ⟨fun t => by
        fin_cases t
        · exact isQuad_mul_of_isAffine (isAffine_coord _) (isAffine_coord _)
        · exact isQuad_mul_of_isAffine (isAffine_coord _) (isAffine_coord _)
        · cases typ
          · change IsQuad (fun x : Vec 4 => x 0 * x 2 + 0)
            have h0 : (fun x : Vec 4 => x 0 * x 2 + 0) = (fun x : Vec 4 => x 0 * x 2) := funext fun x => add_zero _
            rw [h0]; exact isQuad_mul_of_isAffine (isAffine_coord (n := 4) 0) (isAffine_coord (n := 4) 2)
          · change IsQuad (fun x : Vec 4 => x 0 * x 2 + x 1 * x 3)
            exact isQuad_add (isQuad_mul_of_isAffine (isAffine_coord (n := 4) 0) (isAffine_coord (n := 4) 2))
              (isQuad_mul_of_isAffine (isAffine_coord (n := 4) 1) (isAffine_coord (n := 4) 3)),
      ?_, ?_⟩
    · intro v hv; rcases hlift v hv with ⟨w, hw, heq⟩; rw [heq]; exact isHomogSpan_rk1Basis4.2.1 w hw
    · intro v hv hrk; rcases hlift v hv with ⟨w, hw, heq⟩; rw [heq] at hrk ⊢; exact isHomogSpan_rk1Basis4.2.2 w hw hrk
  rcases no_pure_x_gate_of_homog_z_coeffs 3 (by decide) 0 T hlin hT C hC hsz with ⟨h0pos, xw, zw, hdep⟩
  let t0 : Fin C.mcSize := ⟨0, h0pos⟩
  -- Extract a Gate-0 factor `m : Vec 7` with nonzero `(f, h, i)` part!
  have hkill_mask : ∀ (m : Vec 7), (m 4 = 1 ∨ m 5 = 1 ∨ m 6 = 1) →
      (∀ (c2 : Bool) (u2 : Fin 8) (lam : Fin 16),
        m = Fin.append (fun i : Fin 4 => boolToZ2 (bit8 lam.val i.val))
              (fun s : Fin 3 => boolToZ2 (bit8 u2.val s.val)) →
        ∃ C' : MCCircuit 6 1, C'.mcSize = C.mcSize - 1 ∧
          C'.computes (fun _ y => rk1F typ (rk1SubShift u2 c2 + rk1SubLin u2 lam y))) →
      False := by
    intro m hm hsub
    let lam : Fin 16 := ⟨(m 0).val + 2 * (m 1).val + 4 * (m 2).val + 8 * (m 3).val, by
      have h0 := (m 0).val_lt; have h1 := (m 1).val_lt; have h2 := (m 2).val_lt; have h3 := (m 3).val_lt; omega⟩
    let u2 : Fin 8 := ⟨(m 4).val + 2 * (m 5).val + 4 * (m 6).val, by
      have h4 := (m 4).val_lt; have h5 := (m 5).val_lt; have h6 := (m 6).val_lt; omega⟩
    have hm_eq : m = Fin.append (fun i : Fin 4 => boolToZ2 (bit8 lam.val i.val))
        (fun s : Fin 3 => boolToZ2 (bit8 u2.val s.val)) := by
      have hd4 : ∀ (b0 b1 b2 b3 : ZMod 2) (i : Fin 4),
          boolToZ2 (bit8 (b0.val + 2 * b1.val + 4 * b2.val + 8 * b3.val) i.val) = ![b0, b1, b2, b3] i := by decide
      have hd3 : ∀ (b0 b1 b2 : ZMod 2) (s : Fin 3),
          boolToZ2 (bit8 (b0.val + 2 * b1.val + 4 * b2.val) s.val) = ![b0, b1, b2] s := by decide
      ext k; refine Fin.addCases (m := 4) (n := 3) ?_ ?_ k
      · intro i; rw [Fin.append_left]; dsimp only [lam]; rw [hd4]; fin_cases i <;> rfl
      · intro s; rw [Fin.append_right]; dsimp only [u2]; rw [hd3]; fin_cases s <;> rfl
    have hu2_ne : u2.val ≠ 0 := by
      dsimp only [u2]; rcases hm with h | h | h <;> rw [h]
      · have : (1 : ZMod 2).val = 1 := rfl; omega
      · have : (1 : ZMod 2).val = 1 := rfl; omega
      · have : (1 : ZMod 2).val = 1 := rfl; omega
    -- Helper: kill by `mc3StrictKills` at `c2 = false`!
    have hkill_mc3 : mc3StrictKills (pack64 (rk1SubEval typ u2 lam false)) = true → False := by
      intro hok
      rcases hsub false u2 lam hm_eq with ⟨C', hC'sz, hC'comp⟩
      have hcub' : IsCubic (fun y => rk1F typ (rk1SubShift u2 false + rk1SubLin u2 lam y)) :=
        isCubic_comp_affine (isCubic_rk1F typ) (rk1SubShift u2 false) (rk1SubLin u2 lam)
      have htt' : ∀ y : Fin 64, rk1F typ (rk1SubShift u2 false + rk1SubLin u2 lam (fin64ToVec y)) =
          boolToZ2 ((pack64 (rk1SubEval typ u2 lam false)).testBit y.val) := fun y => by
        rw [pack64_testBit]; exact rk1SubEval_eq typ u2 lam false y
      have hge4 := mc3StrictKills_sound hcub' (pack64_lt _) htt' hok C' hC'comp
      omega
    -- Dispatch on `(typ, u2)`!
    cases typ
    · -- typ = false (`F₁(0)`)
      have hu2_cases : u2 = 1 ∨ u2 = 2 ∨ u2 = 3 ∨ u2 = 4 ∨ u2 = 5 ∨ u2 = 6 ∨ u2 = 7 := by
        have := u2.isLt; interval_cases hv : u2.val
        · exact (hu2_ne rfl).elim
        all_goals (simp only [Fin.ext_iff, hv]; tauto)
      rcases hu2_cases with hu2 | hu2 | hu2 | hu2 | hu2 | hu2 | hu2
      · -- u2 = 1: if `lam_c = true` kill by `rk1_kill_f1_u1`, else reduce to `rk1_needB_u1`!
        cases hlc : bit8 lam.val 1
        · rcases hsub (!(xor (bit8 lam.val 0) (bit8 lam.val 3))) 1 lam (by rwa [← hu2]) with ⟨C', hC'sz, hC'comp⟩
          exact rk1_needB_u1 lam hlc C' (by omega) hC'comp
        · have h := List.all_eq_true.mp rk1_kill_f1_u1 lam (List.mem_finRange lam)
          simp only [hlc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          exact hkill_mc3 (by rw [hu2]; exact h)
      · -- u2 = 2: if `lam_g = true` kill by `rk1_kill_f1_u2`, else reduce to `rk1_needB_u2`!
        cases hlg : bit8 lam.val 3
        · rcases hsub (!(xor (bit8 lam.val 1) (bit8 lam.val 2))) 2 lam (by rwa [← hu2]) with ⟨C', hC'sz, hC'comp⟩
          exact rk1_needB_u2 lam hlg C' (by omega) hC'comp
        · have h := List.all_eq_true.mp rk1_kill_f1_u2 lam (List.mem_finRange lam)
          simp only [hlg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          exact hkill_mc3 (by rw [hu2]; exact h)
      · exact hkill_mc3 (by rw [hu2]; exact List.all_eq_true.mp rk1_kill_f1_u3 lam (List.mem_finRange lam))
      · exact hkill_mc3 (by rw [hu2]; exact List.all_eq_true.mp rk1_kill_f1_u4 lam (List.mem_finRange lam))
      · exact hkill_mc3 (by rw [hu2]; exact List.all_eq_true.mp rk1_kill_f1_u5 lam (List.mem_finRange lam))
      · exact hkill_mc3 (by rw [hu2]; exact List.all_eq_true.mp rk1_kill_f1_u6 lam (List.mem_finRange lam))
      · exact hkill_mc3 (by rw [hu2]; exact List.all_eq_true.mp rk1_kill_f1_u7 lam (List.mem_finRange lam))
    · -- typ = true (`F₂(0)`): ALL 7 × 16 = 112 killed by `mc3StrictKills`!
      have hu2_cases : u2 = 1 ∨ u2 = 2 ∨ u2 = 3 ∨ u2 = 4 ∨ u2 = 5 ∨ u2 = 6 ∨ u2 = 7 := by
        have := u2.isLt; interval_cases hv : u2.val
        · exact (hu2_ne rfl).elim
        all_goals (simp only [Fin.ext_iff, hv]; tauto)
      rcases hu2_cases with hu2 | hu2 | hu2 | hu2 | hu2 | hu2 | hu2
      · exact hkill_mc3 (by rw [hu2]; exact List.all_eq_true.mp rk1_kill_f2_u1 lam (List.mem_finRange lam))
      · exact hkill_mc3 (by rw [hu2]; exact List.all_eq_true.mp rk1_kill_f2_u2 lam (List.mem_finRange lam))
      · exact hkill_mc3 (by rw [hu2]; exact List.all_eq_true.mp rk1_kill_f2_u3 lam (List.mem_finRange lam))
      · exact hkill_mc3 (by rw [hu2]; exact rk1_kill_f2_u4 lam)
      · exact hkill_mc3 (by rw [hu2]; exact rk1_kill_f2_u5 lam)
      · exact hkill_mc3 (by rw [hu2]; exact rk1_kill_f2_u6 lam)
      · exact hkill_mc3 (by rw [hu2]; exact List.all_eq_true.mp rk1_kill_f2_u7 lam (List.mem_finRange lam))
  -- Show Gate 0's lhs or rhs has a 1 in `{4, 5, 6}`!
  have hmask : (C.program.gateLhsAff t0).mask 4 = 1 ∨ (C.program.gateLhsAff t0).mask 5 = 1 ∨
      (C.program.gateLhsAff t0).mask 6 = 1 ∨ (C.program.gateRhsAff t0).mask 4 = 1 ∨
      (C.program.gateRhsAff t0).mask 5 = 1 ∨ (C.program.gateRhsAff t0).mask 6 = 1 := by
    by_contra hall; push Not at hall
    have hL4 : (C.program.gateLhsAff t0).mask 4 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.1
    have hL5 : (C.program.gateLhsAff t0).mask 5 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.2.1
    have hL6 : (C.program.gateLhsAff t0).mask 6 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.2.2.1
    have hR4 : (C.program.gateRhsAff t0).mask 4 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.2.2.2.1
    have hR5 : (C.program.gateRhsAff t0).mask 5 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.2.2.2.2.1
    have hR6 : (C.program.gateRhsAff t0).mask 6 = 0 := (zmod2_eq_zero_or_one _).resolve_right hall.2.2.2.2.2
    apply hdep
    rw [C.program.gateFun_eq_mul t0, Pi.mul_apply, Pi.mul_apply,
      C.program.gateLhs_eq_aff t0, C.program.gateLhs_eq_aff t0,
      C.program.gateRhs_eq_aff t0, C.program.gateRhs_eq_aff t0]
    have hsum0 : ∀ (L : MCAffine 7) (v : Vec 7),
        (L.const + (∑ i : Fin 7, L.mask (Fin.castAdd 0 i) * v i) +
          ∑ j : Fin 0, L.mask (Fin.natAdd 7 j) * C.program.allWires v (Fin.natAdd 7 ⟨j.val, by omega⟩)) =
        L.const + L.mask 0 * v 0 + L.mask 1 * v 1 + L.mask 2 * v 2 + L.mask 3 * v 3 +
          L.mask 4 * v 4 + L.mask 5 * v 5 + L.mask 6 * v 6 := by
      intro L v; rw [Fin.sum_univ_zero, add_zero, Fin.sum_univ_seven]; simp [add_assoc]
    change (((C.program.gateLhsAff t0).const + _ + _) * ((C.program.gateRhsAff t0).const + _ + _)) =
           (((C.program.gateLhsAff t0).const + _ + _) * ((C.program.gateRhsAff t0).const + _ + _))
    rw [hsum0, hsum0, hsum0, hsum0, hL4, hL5, hL6, hR4, hR5, hR6]
    have h0 : Fin.append xw zw (0 : Fin 7) = Fin.append xw (0 : Vec 3) (0 : Fin 7) :=
      (Fin.append_left xw zw 0).trans (Fin.append_left xw (0 : Vec 3) 0).symm
    have h1 : Fin.append xw zw (1 : Fin 7) = Fin.append xw (0 : Vec 3) (1 : Fin 7) :=
      (Fin.append_left xw zw 1).trans (Fin.append_left xw (0 : Vec 3) 1).symm
    have h2 : Fin.append xw zw (2 : Fin 7) = Fin.append xw (0 : Vec 3) (2 : Fin 7) :=
      (Fin.append_left xw zw 2).trans (Fin.append_left xw (0 : Vec 3) 2).symm
    have h3 : Fin.append xw zw (3 : Fin 7) = Fin.append xw (0 : Vec 3) (3 : Fin 7) :=
      (Fin.append_left xw zw 3).trans (Fin.append_left xw (0 : Vec 3) 3).symm
    simp only [zero_mul, add_zero, h0, h1, h2, h3]
  have hu2_ne_of : ∀ (m : Vec 7) (u2 : Fin 8) (lam : Fin 16), (m 4 = 1 ∨ m 5 = 1 ∨ m 6 = 1) →
      m = Fin.append (fun i : Fin 4 => boolToZ2 (bit8 lam.val i.val))
            (fun s : Fin 3 => boolToZ2 (bit8 u2.val s.val)) → u2.val ≠ 0 := by
    intro m u2 lam hm heq hu0
    have h0 : u2 = 0 := Fin.ext hu0
    subst h0
    rcases hm with h | h | h
    · have := congr_fun heq 4; simp [bit8, boolToZ2] at this; rw [h] at this; exact one_ne_zero this
    · have := congr_fun heq 5; simp [bit8, boolToZ2] at this; rw [h] at this; exact one_ne_zero this
    · have := congr_fun heq 6; simp [bit8, boolToZ2] at this; rw [h] at this; exact one_ne_zero this
  rcases hmask with h | h | h | h | h | h
  · exact hkill_mask (C.program.gateLhsAff t0).mask (Or.inl h) fun c2 u2 lam heq =>
      substAffine_elim_gate0 C hC h0pos (rk1SubShift u2 c2) (rk1SubLin u2 lam)
        (Or.inl ⟨boolToZ2 c2, fun y => by rw [heq]; exact rk1Sub_dot u2 (hu2_ne_of _ u2 lam (Or.inl h) heq) lam c2 y⟩)
  · exact hkill_mask (C.program.gateLhsAff t0).mask (Or.inr (Or.inl h)) fun c2 u2 lam heq =>
      substAffine_elim_gate0 C hC h0pos (rk1SubShift u2 c2) (rk1SubLin u2 lam)
        (Or.inl ⟨boolToZ2 c2, fun y => by rw [heq]; exact rk1Sub_dot u2 (hu2_ne_of _ u2 lam (Or.inr (Or.inl h)) heq) lam c2 y⟩)
  · exact hkill_mask (C.program.gateLhsAff t0).mask (Or.inr (Or.inr h)) fun c2 u2 lam heq =>
      substAffine_elim_gate0 C hC h0pos (rk1SubShift u2 c2) (rk1SubLin u2 lam)
        (Or.inl ⟨boolToZ2 c2, fun y => by rw [heq]; exact rk1Sub_dot u2 (hu2_ne_of _ u2 lam (Or.inr (Or.inr h)) heq) lam c2 y⟩)
  · exact hkill_mask (C.program.gateRhsAff t0).mask (Or.inl h) fun c2 u2 lam heq =>
      substAffine_elim_gate0 C hC h0pos (rk1SubShift u2 c2) (rk1SubLin u2 lam)
        (Or.inr ⟨boolToZ2 c2, fun y => by rw [heq]; exact rk1Sub_dot u2 (hu2_ne_of _ u2 lam (Or.inl h) heq) lam c2 y⟩)
  · exact hkill_mask (C.program.gateRhsAff t0).mask (Or.inr (Or.inl h)) fun c2 u2 lam heq =>
      substAffine_elim_gate0 C hC h0pos (rk1SubShift u2 c2) (rk1SubLin u2 lam)
        (Or.inr ⟨boolToZ2 c2, fun y => by rw [heq]; exact rk1Sub_dot u2 (hu2_ne_of _ u2 lam (Or.inr (Or.inl h)) heq) lam c2 y⟩)
  · exact hkill_mask (C.program.gateRhsAff t0).mask (Or.inr (Or.inr h)) fun c2 u2 lam heq =>
      substAffine_elim_gate0 C hC h0pos (rk1SubShift u2 c2) (rk1SubLin u2 lam)
        (Or.inr ⟨boolToZ2 c2, fun y => by rw [heq]; exact rk1Sub_dot u2 (hu2_ne_of _ u2 lam (Or.inr (Or.inr h)) heq) lam c2 y⟩)

/-! ### Full `GL₂ × GL₂` Normalization & Headline Theorem `mc_det3_rk1_a0_ge_6` -/

/-- `det3_rk1_a0` in `(x, z)` order `![b, c, d, g, e, f, h, i]`. -/
def rk1XZ : BFun 8 := fun x =>
  x 4 * x 1 * x 3 + x 5 * x 0 * x 3 + x 6 * x 1 * x 2 + x 7 * x 0 * x 2

/-- The 4 elementary `GL₂(𝔽₂) × GL₂(𝔽₂)` generators preserving `rk1XZ` on `![b, c, d, g, e, f, h, i]`. -/
def rk1SymGen : Fin 4 → (Vec 8 →ₗ[ZMod 2] Vec 8)
  | 0 => -- swapRow: b↔c, e↔f, h↔i
    { toFun := fun x => ![x 1, x 0, x 2, x 3, x 5, x 4, x 7, x 6]
      map_add' := fun x y => by ext j; fin_cases j <;> simp
      map_smul' := fun c x => by ext j; fin_cases j <;> simp }
  | 1 => -- swapCol: d↔g, e↔h, f↔i
    { toFun := fun x => ![x 0, x 1, x 3, x 2, x 6, x 7, x 4, x 5]
      map_add' := fun x y => by ext j; fin_cases j <;> simp
      map_smul' := fun c x => by ext j; fin_cases j <;> simp }
  | 2 => -- addRow: c↦c+b, f↦f+e, i↦i+h
    { toFun := fun x => ![x 0, x 1 + x 0, x 2, x 3, x 4, x 5 + x 4, x 6, x 7 + x 6]
      map_add' := fun x y => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c x => by ext j; fin_cases j <;> simp <;> ring }
  | 3 => -- addCol: g↦g+d, h↦h+e, i↦i+f
    { toFun := fun x => ![x 0, x 1, x 2, x 3 + x 2, x 4, x 5, x 6 + x 4, x 7 + x 5]
      map_add' := fun x y => by ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun c x => by ext j; fin_cases j <;> simp <;> ring }

lemma rk1SymGen_preserves (g : Fin 4) (x : Vec 8) : rk1XZ (rk1SymGen g x) = rk1XZ x := by
  have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
  fin_cases g <;> simp only [rk1XZ, rk1SymGen, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  · ring
  · ring
  · calc x 4 * (x 1 + x 0) * x 3 + (x 5 + x 4) * x 0 * x 3 + x 6 * (x 1 + x 0) * x 2 + (x 7 + x 6) * x 0 * x 2
        = x 4 * x 1 * x 3 + x 5 * x 0 * x 3 + x 6 * x 1 * x 2 + x 7 * x 0 * x 2 +
          2 * (x 4 * x 0 * x 3 + x 6 * x 0 * x 2) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]
  · calc x 4 * x 1 * (x 3 + x 2) + x 5 * x 0 * (x 3 + x 2) + (x 6 + x 4) * x 1 * x 2 + (x 7 + x 5) * x 0 * x 2
        = x 4 * x 1 * x 3 + x 5 * x 0 * x 3 + x 6 * x 1 * x 2 + x 7 * x 0 * x 2 +
          2 * (x 4 * x 1 * x 2 + x 5 * x 0 * x 2) := by ring
      _ = _ := by rw [h2, zero_mul, add_zero]

def rk1SymWord : List (Fin 4) → (Vec 8 →ₗ[ZMod 2] Vec 8)
  | [] => LinearMap.id
  | g :: gs => (rk1SymGen g).comp (rk1SymWord gs)

lemma rk1SymWord_preserves (w : List (Fin 4)) (x : Vec 8) : rk1XZ (rk1SymWord w x) = rk1XZ x := by
  induction w generalizing x with
  | nil => rfl
  | cons g gs ih => simp only [rk1SymWord, LinearMap.comp_apply, rk1SymGen_preserves, ih]

/-- For EVERY nonzero `u : Vec 4`, some word `w : List (Fin 4)` maps the `z`-mask of `m` under
`rk1SymWord w` to `![1, 0, 0, 0]` (rank 1) or `![1, 0, 0, 1]` (rank 2)! -/
lemma rk1_normalize_z_mask (m : Vec 8) (hm : m 4 = 1 ∨ m 5 = 1 ∨ m 6 = 1 ∨ m 7 = 1) :
    ∃ (w : List (Fin 4)) (typ : Bool) (lam : Vec 4),
      ∀ x : Vec 8, m ⬝ᵥ rk1SymWord w x =
        lam 0 * x 0 + lam 1 * x 1 + lam 2 * x 2 + lam 3 * x 3 + x 4 + (if typ then x 7 else 0) := by
  -- Note every generator preserves the `{0,1,2,3}` vs `{4,5,6,7}` block split!
  have hgen_z : ∀ (g : Fin 4) (u : Vec 4),
      ∃ u' : Vec 4, ∀ x : Vec 8,
        (u 0 * rk1SymGen g x 4 + u 1 * rk1SymGen g x 5 + u 2 * rk1SymGen g x 6 + u 3 * rk1SymGen g x 7) =
        (u' 0 * x 4 + u' 1 * x 5 + u' 2 * x 6 + u' 3 * x 7) := by
    intro g u; fin_cases g
    · exact ⟨![u 1, u 0, u 3, u 2], fun x => by simp [rk1SymGen]; ring⟩
    · exact ⟨![u 2, u 3, u 0, u 1], fun x => by simp [rk1SymGen]; ring⟩
    · exact ⟨![u 0 + u 1, u 1, u 2 + u 3, u 3], fun x => by simp [rk1SymGen]; ring⟩
    · exact ⟨![u 0 + u 2, u 1 + u 3, u 2, u 3], fun x => by simp [rk1SymGen]; ring⟩
  -- Explicit 4-gen action on `u : Vec 4` (dual action on `z`-mask!):
  let actGen : Fin 4 → Vec 4 → Vec 4
    | 0, u => ![u 1, u 0, u 3, u 2]
    | 1, u => ![u 2, u 3, u 0, u 1]
    | 2, u => ![u 0 + u 1, u 1, u 2 + u 3, u 3]
    | 3, u => ![u 0 + u 2, u 1 + u 3, u 2, u 3]
  let actWord : List (Fin 4) → Vec 4 → Vec 4 := fun w u => w.foldl (fun acc g => actGen g acc) u
  have hword_dot : ∀ (w : List (Fin 4)) (v : Vec 8),
      ∃ lam : Vec 4, ∀ x : Vec 8,
        v ⬝ᵥ rk1SymWord w x =
          lam 0 * x 0 + lam 1 * x 1 + lam 2 * x 2 + lam 3 * x 3 +
          (actWord w (fun s : Fin 4 => v (Fin.natAdd 4 s))) 0 * x 4 +
          (actWord w (fun s : Fin 4 => v (Fin.natAdd 4 s))) 1 * x 5 +
          (actWord w (fun s : Fin 4 => v (Fin.natAdd 4 s))) 2 * x 6 +
          (actWord w (fun s : Fin 4 => v (Fin.natAdd 4 s))) 3 * x 7 := by
    intro w
    induction w with
    | nil =>
      intro v; refine ⟨fun i => v (Fin.castAdd 4 i), fun x => ?_⟩
      simp [rk1SymWord, actWord, dotProduct, Fin.sum_univ_eight]
    | cons g gs ih =>
      intro v
      -- First apply `g` to `v` to get `v'` with `v ⬝ᵥ rk1SymGen g y = v' ⬝ᵥ y`!
      obtain ⟨v', hv'x, hv'z⟩ : ∃ v' : Vec 8, (∀ y : Vec 8, v ⬝ᵥ rk1SymGen g y = v' ⬝ᵥ y) ∧
          (fun s : Fin 4 => v' (Fin.natAdd 4 s)) = actGen g (fun s : Fin 4 => v (Fin.natAdd 4 s)) := by
        fin_cases g
        · refine ⟨![v 1, v 0, v 2, v 3, v 5, v 4, v 7, v 6],
            fun y => by simp [rk1SymGen, dotProduct, Fin.sum_univ_eight]; ring,
            funext fun s => by fin_cases s <;> rfl⟩
        · refine ⟨![v 0, v 1, v 3, v 2, v 6, v 7, v 4, v 5],
            fun y => by simp [rk1SymGen, dotProduct, Fin.sum_univ_eight]; ring,
            funext fun s => by fin_cases s <;> rfl⟩
        · refine ⟨![v 0 + v 1, v 1, v 2, v 3, v 4 + v 5, v 5, v 6 + v 7, v 7],
            fun y => by simp [rk1SymGen, dotProduct, Fin.sum_univ_eight]; ring,
            funext fun s => by fin_cases s <;> rfl⟩
        · refine ⟨![v 0, v 1, v 2 + v 3, v 3, v 4 + v 6, v 5 + v 7, v 6, v 7],
            fun y => by simp [rk1SymGen, dotProduct, Fin.sum_univ_eight]; ring,
            funext fun s => by fin_cases s <;> rfl⟩
      rcases ih v' with ⟨lam, hlam⟩
      refine ⟨lam, fun x => ?_⟩
      simp only [rk1SymWord, LinearMap.comp_apply, hv'x, hlam x, actWord, List.foldl_cons, hv'z]
  -- Explicit normalizing word for every nonzero `(u0, u1, u2, u3) ∈ (ZMod 2)⁴ \ {0}`!
  have hnorm : ∀ (u0 u1 u2 u3 : ZMod 2), ¬ (u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0) →
      ∃ (w : List (Fin 4)) (typ : Bool),
        actWord w ![u0, u1, u2, u3] = ![1, 0, 0, if typ then 1 else 0] := by
    intro u0 u1 u2 u3 hne
    rcases zmod2_eq_zero_or_one u0 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one u1 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one u2 with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one u3 with rfl | rfl
    · exact (hne ⟨rfl, rfl, rfl, rfl⟩).elim
    · exact ⟨[0, 1], false, by decide⟩
    · exact ⟨[1], false, by decide⟩
    · exact ⟨[1, 2, 0], false, by decide⟩
    · exact ⟨[0], false, by decide⟩
    · exact ⟨[0, 3, 1], false, by decide⟩
    · exact ⟨[0], true, by decide⟩
    · exact ⟨[0, 2], true, by decide⟩
    · exact ⟨[], false, by decide⟩
    · exact ⟨[], true, by decide⟩
    · exact ⟨[3, 1], false, by decide⟩
    · exact ⟨[2], true, by decide⟩
    · exact ⟨[2, 0], false, by decide⟩
    · exact ⟨[3], true, by decide⟩
    · exact ⟨[0, 3], true, by decide⟩
    · exact ⟨[2, 0, 3, 1], false, by decide⟩
  have hu_ne : ¬ (m 4 = 0 ∧ m 5 = 0 ∧ m 6 = 0 ∧ m 7 = 0) := by
    rintro ⟨h4, h5, h6, h7⟩; rcases hm with h | h | h | h <;> simp_all
  rcases hnorm (m 4) (m 5) (m 6) (m 7) hu_ne with ⟨w, typ, hw⟩
  rcases hword_dot w m with ⟨lam, hlam⟩
  have hvec : (fun s : Fin 4 => m (Fin.natAdd 4 s)) = ![m 4, m 5, m 6, m 7] := by
    ext s; fin_cases s <;> rfl
  refine ⟨w, typ, lam, fun x => ?_⟩
  rw [hlam x, hvec, hw]
  cases typ <;> simp

namespace Internal

/-- **EXACT HEADLINE THEOREM (Orbit 1):** `MC(det₃|_{a=0}) ≥ 6` (unrestricted over `𝔽₂`).
Combined with `mc_det3_rk1_a0_le_6`, this establishes the exact value **`MC(det₃|_{a=0}) = 6`**. -/
theorem mc_det3_rk1_a0_ge_6 (C : MCCircuit 8 1) (hC : C.computes (fun _ => det3_rk1_a0)) :
    6 ≤ C.mcSize := by
  by_contra hlt
  have hsz : C.mcSize ≤ 5 := by omega
  -- 1. Permute `det3_rk1_a0` (`![b,c,d,e,f,g,h,i]`) to `rk1XZ` (`![b,c,d,g,e,f,h,i]`)!
  let permXZ : Vec 8 →ₗ[ZMod 2] Vec 8 :=
    { toFun := fun x => ![x 0, x 1, x 2, x 4, x 5, x 3, x 6, x 7]
      map_add' := fun x y => by ext j; fin_cases j <;> simp
      map_smul' := fun c x => by ext j; fin_cases j <;> simp }
  let C1 : MCCircuit 8 1 := C.compLinear permXZ
  have hC1_sz : C1.mcSize = C.mcSize := rfl
  have hC1 : C1.computes (fun _ => rk1XZ) := by
    have hcomp := C.compLinear_computes permXZ hC
    have heq : (fun x : Vec 8 => det3_rk1_a0 (permXZ x)) = rk1XZ := by
      ext x; simp [det3_rk1_a0, rk1XZ, permXZ]; ring
    intro x j; rw [hcomp x j]; exact congr_fun heq x
  -- 2. By `no_pure_x_gate_of_homog_z_coeffs` (`r = 4`, `k ≤ 5`), Gate 0 of `C1` MUST touch `(e, f, h, i)`!
  have hlin : ∀ (x : Vec 4) (z : Vec 4), rk1XZ (Fin.append x z) = 0 + ∑ t : Fin 4, z t * rk1Basis4 t x := by
    intro x z
    have hx0 : Fin.append x z (0 : Fin 8) = x 0 := Fin.append_left x z 0
    have hx1 : Fin.append x z (1 : Fin 8) = x 1 := Fin.append_left x z 1
    have hx2 : Fin.append x z (2 : Fin 8) = x 2 := Fin.append_left x z 2
    have hx3 : Fin.append x z (3 : Fin 8) = x 3 := Fin.append_left x z 3
    have hz0 : Fin.append x z (4 : Fin 8) = z 0 := Fin.append_right x z 0
    have hz1 : Fin.append x z (5 : Fin 8) = z 1 := Fin.append_right x z 1
    have hz2 : Fin.append x z (6 : Fin 8) = z 2 := Fin.append_right x z 2
    have hz3 : Fin.append x z (7 : Fin 8) = z 3 := Fin.append_right x z 3
    simp [rk1XZ, rk1Basis4, Fin.sum_univ_four, hx0, hx1, hx2, hx3, hz0, hz1, hz2, hz3]; ring
  rcases no_pure_x_gate_of_homog_z_coeffs 4 (by decide) 0 rk1Basis4 hlin isHomogSpan_rk1Basis4
      C1 hC1 (by omega) with ⟨h0pos, xw, zw, hdep⟩
  let t0 : Fin C1.mcSize := ⟨0, h0pos⟩
  -- Extract a Gate-0 factor `m` with nonzero `(e, f, h, i)` part!
  have hkill_factor : ∀ (isLhs : Bool),
      ((if isLhs then (C1.program.gateLhsAff t0).mask else (C1.program.gateRhsAff t0).mask) 4 = 1 ∨
       (if isLhs then (C1.program.gateLhsAff t0).mask else (C1.program.gateRhsAff t0).mask) 5 = 1 ∨
       (if isLhs then (C1.program.gateLhsAff t0).mask else (C1.program.gateRhsAff t0).mask) 6 = 1 ∨
       (if isLhs then (C1.program.gateLhsAff t0).mask else (C1.program.gateRhsAff t0).mask) 7 = 1) → False := by
    intro isLhs hm
    let m : Vec 8 := if isLhs then (C1.program.gateLhsAff t0).mask else (C1.program.gateRhsAff t0).mask
    rcases rk1_normalize_z_mask m hm with ⟨w, typ, lam, hdot⟩
    -- Build the affine embedding `Vec 7 → Vec 8` sending `y = ![b, c, d, g, f', h', i]` to:
    -- `x = ![b, c, d, g, e, f'+lam_b*c, h'+lam_d*g, i]` where `e = (lam_c + lam_g) + lam·(b,c,d,g) + (if typ then i else 0)`!
    let c1 : ZMod 2 := lam 1 + lam 3
    let x0 : Vec 8 := rk1SymWord w ![0, 0, 0, 0, c1, 0, 0, 0]
    let embLin : Vec 7 →ₗ[ZMod 2] Vec 8 :=
      { toFun := fun y =>
          ![y 0, y 1, y 2, y 3,
            lam 0 * y 0 + lam 1 * y 1 + lam 2 * y 2 + lam 3 * y 3 + (if typ then y 6 else 0),
            y 4 + lam 0 * y 1,
            y 5 + lam 2 * y 3,
            y 6]
        map_add' := fun a b => by ext j; fin_cases j <;> cases typ <;> simp <;> ring
        map_smul' := fun c a => by ext j; fin_cases j <;> cases typ <;> simp [smul_eq_mul] <;> ring }
    let A : Vec 7 →ₗ[ZMod 2] Vec 8 := (rk1SymWord w).comp embLin
    -- Check `m ⬝ᵥ (x0 + A y) = c1` (CONSTANT!) for ALL `y : Vec 7`!
    have hconst_dot : ∀ y : Vec 7, m ⬝ᵥ (x0 + A y) = c1 := by
      intro y
      have hlin_sum : x0 + A y = rk1SymWord w (![0, 0, 0, 0, c1, 0, 0, 0] + embLin y) := by
        simp only [x0, A, LinearMap.comp_apply, map_add]
      rw [hlin_sum, hdot]
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      cases typ <;> simp [embLin]
      · calc lam 0 * y 0 + lam 1 * y 1 + lam 2 * y 2 + lam 3 * y 3 +
              (c1 + (lam 0 * y 0 + lam 1 * y 1 + lam 2 * y 2 + lam 3 * y 3))
            = c1 + 2 * (lam 0 * y 0 + lam 1 * y 1 + lam 2 * y 2 + lam 3 * y 3) := by ring
          _ = c1 := by rw [h2, zero_mul, add_zero]
      · calc lam 0 * y 0 + lam 1 * y 1 + lam 2 * y 2 + lam 3 * y 3 +
              (c1 + (lam 0 * y 0 + lam 1 * y 1 + lam 2 * y 2 + lam 3 * y 3 + y 6)) + y 6
            = c1 + 2 * (lam 0 * y 0 + lam 1 * y 1 + lam 2 * y 2 + lam 3 * y 3 + y 6) := by ring
          _ = c1 := by rw [h2, zero_mul, add_zero]
    -- Eliminate Gate 0!
    have hconst : (∃ c0 : ZMod 2, ∀ y : Vec 7, (C1.program.gateLhsAff t0).mask ⬝ᵥ (x0 + A y) = c0) ∨
        (∃ c0 : ZMod 2, ∀ y : Vec 7, (C1.program.gateRhsAff t0).mask ⬝ᵥ (x0 + A y) = c0) := by
      cases isLhs
      · exact Or.inr ⟨c1, hconst_dot⟩
      · exact Or.inl ⟨c1, hconst_dot⟩
    rcases substAffine_elim_gate0 C1 hC1 h0pos x0 A hconst with ⟨C2, hC2_sz, hC2_comp⟩
    -- Check `rk1XZ (x0 + A y) = rk1F typ y`!
    have hF_eq : (fun y : Vec 7 => rk1XZ (x0 + A y)) = rk1F typ := by
      ext y
      have hlin_sum : x0 + A y = rk1SymWord w (![0, 0, 0, 0, c1, 0, 0, 0] + embLin y) := by
        simp only [x0, A, LinearMap.comp_apply, map_add]
      rw [hlin_sum, rk1SymWord_preserves]
      have hy1sq : y 1 * y 1 = y 1 := zmod2_mul_self _
      have hy3sq : y 3 * y 3 = y 3 := zmod2_mul_self _
      have h2 : (2 : ZMod 2) = 0 := two_eq_zero_zmod2
      cases typ <;> simp only [rk1XZ, rk1F, embLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_add, add_zero, Bool.false_eq_true, ↓reduceIte, c1]
      · calc (lam 1 + lam 3 + (lam 0 * y 0 + lam 1 * y 1 + lam 2 * y 2 + lam 3 * y 3)) * y 1 * y 3 +
              (y 4 + lam 0 * y 1) * y 0 * y 3 + (y 5 + lam 2 * y 3) * y 1 * y 2 + y 6 * y 0 * y 2
            = (lam 1 + lam 3) * (y 1 * y 3) + lam 1 * (y 1 * y 1) * y 3 + lam 3 * y 1 * (y 3 * y 3) +
              y 4 * y 0 * y 3 + y 5 * y 1 * y 2 + y 6 * y 0 * y 2 +
              2 * (lam 0 * y 0 * y 1 * y 3 + lam 2 * y 1 * y 2 * y 3) := by ring
          _ = y 4 * y 0 * y 3 + y 5 * y 1 * y 2 + y 6 * y 0 * y 2 +
              2 * ((lam 1 + lam 3) * y 1 * y 3) + 2 * (lam 0 * y 0 * y 1 * y 3 + lam 2 * y 1 * y 2 * y 3) := by
            rw [hy1sq, hy3sq]; ring
          _ = _ := by rw [h2, zero_mul, add_zero, zero_mul, add_zero]
      · calc (lam 1 + lam 3 + (lam 0 * y 0 + lam 1 * y 1 + lam 2 * y 2 + lam 3 * y 3 + y 6)) * y 1 * y 3 +
              (y 4 + lam 0 * y 1) * y 0 * y 3 + (y 5 + lam 2 * y 3) * y 1 * y 2 + y 6 * y 0 * y 2
            = (lam 1 + lam 3) * (y 1 * y 3) + lam 1 * (y 1 * y 1) * y 3 + lam 3 * y 1 * (y 3 * y 3) +
              y 4 * y 0 * y 3 + y 5 * y 1 * y 2 + y 6 * y 0 * y 2 + y 6 * y 1 * y 3 +
              2 * (lam 0 * y 0 * y 1 * y 3 + lam 2 * y 1 * y 2 * y 3) := by ring
          _ = y 4 * y 0 * y 3 + y 5 * y 1 * y 2 + y 6 * y 0 * y 2 + y 6 * y 1 * y 3 +
              2 * ((lam 1 + lam 3) * y 1 * y 3) + 2 * (lam 0 * y 0 * y 1 * y 3 + lam 2 * y 1 * y 2 * y 3) := by
            rw [hy1sq, hy3sq]; ring
          _ = _ := by rw [h2, zero_mul, add_zero, zero_mul, add_zero]
    have hC2_F : C2.computes (fun _ => rk1F typ) := fun y j => by
      rw [hC2_comp y j]; exact congr_fun hF_eq y
    have hge5 := mc_rk1F_ge_5 typ C2 hC2_F
    omega
  by_cases hL : (C1.program.gateLhsAff t0).mask 4 = 1 ∨ (C1.program.gateLhsAff t0).mask 5 = 1 ∨
      (C1.program.gateLhsAff t0).mask 6 = 1 ∨ (C1.program.gateLhsAff t0).mask 7 = 1
  · exact hkill_factor true hL
  · by_cases hR : (C1.program.gateRhsAff t0).mask 4 = 1 ∨ (C1.program.gateRhsAff t0).mask 5 = 1 ∨
        (C1.program.gateRhsAff t0).mask 6 = 1 ∨ (C1.program.gateRhsAff t0).mask 7 = 1
    · exact hkill_factor false hR
    · push Not at hL hR
      have hL4 : (C1.program.gateLhsAff t0).mask 4 = 0 := (zmod2_eq_zero_or_one _).resolve_right hL.1
      have hL5 : (C1.program.gateLhsAff t0).mask 5 = 0 := (zmod2_eq_zero_or_one _).resolve_right hL.2.1
      have hL6 : (C1.program.gateLhsAff t0).mask 6 = 0 := (zmod2_eq_zero_or_one _).resolve_right hL.2.2.1
      have hL7 : (C1.program.gateLhsAff t0).mask 7 = 0 := (zmod2_eq_zero_or_one _).resolve_right hL.2.2.2
      have hR4 : (C1.program.gateRhsAff t0).mask 4 = 0 := (zmod2_eq_zero_or_one _).resolve_right hR.1
      have hR5 : (C1.program.gateRhsAff t0).mask 5 = 0 := (zmod2_eq_zero_or_one _).resolve_right hR.2.1
      have hR6 : (C1.program.gateRhsAff t0).mask 6 = 0 := (zmod2_eq_zero_or_one _).resolve_right hR.2.2.1
      have hR7 : (C1.program.gateRhsAff t0).mask 7 = 0 := (zmod2_eq_zero_or_one _).resolve_right hR.2.2.2
      apply hdep
      rw [C1.program.gateFun_eq_mul t0, Pi.mul_apply, Pi.mul_apply,
        C1.program.gateLhs_eq_aff t0, C1.program.gateLhs_eq_aff t0,
        C1.program.gateRhs_eq_aff t0, C1.program.gateRhs_eq_aff t0]
      have hsum0 : ∀ (L : MCAffine 8) (v : Vec 8),
          (L.const + (∑ i : Fin 8, L.mask (Fin.castAdd 0 i) * v i) +
            ∑ j : Fin 0, L.mask (Fin.natAdd 8 j) * C1.program.allWires v (Fin.natAdd 8 ⟨j.val, by omega⟩)) =
          L.const + L.mask 0 * v 0 + L.mask 1 * v 1 + L.mask 2 * v 2 + L.mask 3 * v 3 +
            L.mask 4 * v 4 + L.mask 5 * v 5 + L.mask 6 * v 6 + L.mask 7 * v 7 := by
        intro L v; rw [Fin.sum_univ_zero, add_zero, Fin.sum_univ_eight]; simp [add_assoc]
      change (((C1.program.gateLhsAff t0).const + _ + _) * ((C1.program.gateRhsAff t0).const + _ + _)) =
             (((C1.program.gateLhsAff t0).const + _ + _) * ((C1.program.gateRhsAff t0).const + _ + _))
      rw [hsum0, hsum0, hsum0, hsum0, hL4, hL5, hL6, hL7, hR4, hR5, hR6, hR7]
      have h0 : Fin.append xw zw (0 : Fin 8) = Fin.append xw (0 : Vec 4) (0 : Fin 8) :=
        (Fin.append_left xw zw 0).trans (Fin.append_left xw (0 : Vec 4) 0).symm
      have h1 : Fin.append xw zw (1 : Fin 8) = Fin.append xw (0 : Vec 4) (1 : Fin 8) :=
        (Fin.append_left xw zw 1).trans (Fin.append_left xw (0 : Vec 4) 1).symm
      have h2 : Fin.append xw zw (2 : Fin 8) = Fin.append xw (0 : Vec 4) (2 : Fin 8) :=
        (Fin.append_left xw zw 2).trans (Fin.append_left xw (0 : Vec 4) 2).symm
      have h3 : Fin.append xw zw (3 : Fin 8) = Fin.append xw (0 : Vec 4) (3 : Fin 8) :=
        (Fin.append_left xw zw 3).trans (Fin.append_left xw (0 : Vec 4) 3).symm
      simp only [zero_mul, add_zero, h0, h1, h2, h3]


end Internal

end Det3MC7
