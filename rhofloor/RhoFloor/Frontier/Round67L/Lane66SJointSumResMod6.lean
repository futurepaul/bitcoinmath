import Mathlib

/-!
# Round 67L-S · Lane 66S: joint binary/ternary subset sums and the closed marked core

This file formalizes the algebraic and accounting core of Seam 66S.

* **Part I (Loop 1).** Labelled switches `(a_i, b_i) ∈ 𝔽₂^k × 𝔽₃^d`, the strict binary
  dominance condition (1), and an exact Fourier/permanent proof that a doubled-row permanent
  certificate on `S` gives **simultaneous** attainment of every target in `𝔽₂^k × 𝔽₃^d`.
  The Yu / Keevash full-perrank theorem enters only as the explicit proposition
  `YuKeevashPermHyp d`. It is proved here for `d = 0`, `d = 1` and `d = 2`. The `d = 2` case
  uses full `GL(d, 𝔽₃)` basis invariance of the doubled-row permanent, which reduces the
  statement to `P = I`, followed by a kernel enumeration. Loop 1 is therefore unconditional
  for `d ≤ 2` (`jointlyAttains_dim_le_two`). Explicit instances show that
  marginal coverage is insufficient, that ties in (1) can destroy attainment, and that ties
  cancel the isolated top coefficient.
* **Part II (Loops 2–3).** First-touch accounting, the explicit parameter cascade, the
  `exp(O(c log(1/c)) n)` predicate count with no `log n` factor, the cubic neighbor bound, the
  `31 δ n` loss ledger, the contrast with the `48S` cap, and the prism-menu annihilator lemma.
* **Part III (Loop 6 calculus).** The typed closed marked calculus with at most two premises
  and at most 256 marks, its soundness, the Raz–Tzameret rules as steps with at most four
  marks, the `Res(⊕)` row operation, its chains, and the `1/w` transfer arithmetic.
* **Part IV (Loop 6 graph algebra).** Name retention along forward balls, the half-ball
  pigeonhole, the round counting `R · M_R ≤ 2 S₀`, the query budget, the `1/6`-route counting
  algebra, and the closing contradiction for both the self-contained `1/6` exponent and the
  conditional `50S` bridge with exponent `4/21`.
* **Part V (Loop 5).** The first-hit identity (9), the signed depth-`H` bracket behind (10),
  the hazard inequality, and the exact dependent test.

Everything is checked by the kernel. External graph-pebbling statements enter only as named
hypotheses of type `Prop`.
-/

namespace RhoFloor.Frontier.Round67L.Lane66S

open Finset

/-! ## Part I · Loop 1: a simultaneous subset-sum certificate -/

section Loop1

/-- The sign character of `ZMod 2` with values in `ZMod 3`: `0 ↦ 1`, `1 ↦ -1`. -/
def sg (t : ZMod 2) : ZMod 3 := if t = 0 then 1 else -1

/-- The `0/1` lift of a binary digit into `ZMod 3`. -/
def lift3 (t : ZMod 2) : ZMod 3 := if t = 0 then 0 else 1

/-- The indicator `[t = 0]` of a binary residue, as an element of `ZMod 3`. -/
def ind2 (t : ZMod 2) : ZMod 3 := if t = 0 then 1 else 0

theorem sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  revert a b; decide

theorem sg_zero : sg 0 = 1 := rfl

theorem lift3_eq (t : ZMod 2) : lift3 t = 2 + sg t := by
  revert t; decide

theorem ind2_eq (t : ZMod 2) : ind2 t = 2 * ∑ u : ZMod 2, sg (u * t) := by
  revert t; decide

theorem sum_sg_mul (c : ZMod 2) : ∑ t : ZMod 2, sg (c * t) = if c = 0 then 2 else 0 := by
  revert c; decide

theorem one_sub_sq_ne_zero {t : ZMod 3} (h : 1 - t ^ 2 ≠ 0) : t = 0 := by
  revert t h; decide

theorem one_sub_sq_eq_ite (t : ZMod 3) : 1 - t ^ 2 = if t = 0 then 1 else 0 := by
  revert t; decide

theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  revert a b; decide

theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert a; decide

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

theorem sg_sum {κ : Type*} (s : Finset κ) (f : κ → ZMod 2) :
    sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sg_add, ih]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Characters of the Boolean cube `ι → ZMod 2`, with values in `ZMod 3`. -/
def chi (W x : ι → ZMod 2) : ZMod 3 := sg (∑ i, W i * x i)

omit [DecidableEq ι] in
theorem chi_add (W W' x : ι → ZMod 2) : chi (W + W') x = chi W x * chi W' x := by
  unfold chi
  rw [← sg_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [add_mul]

omit [DecidableEq ι] in
theorem chi_zero (x : ι → ZMod 2) : chi 0 x = 1 := by
  simp [chi, sg]

/-- Orthogonality of characters on the whole cube. -/
theorem sum_chi (W : ι → ZMod 2) :
    ∑ x, chi W x = if W = 0 then (2 : ZMod 3) ^ Fintype.card ι else 0 := by
  unfold chi
  simp_rw [sg_sum]
  rw [← Fintype.prod_sum (fun i t => sg (W i * t))]
  simp_rw [sum_sg_mul]
  rw [prod_ite_zero, prod_const, card_univ]
  congr 1
  apply propext
  constructor
  · intro h; funext i; exact h i (mem_univ i)
  · intro h i _; simp [h]

theorem sum_chi_mul (V W : ι → ZMod 2) :
    ∑ x, chi V x * chi W x = if W = V then (2 : ZMod 3) ^ Fintype.card ι else 0 := by
  simp_rw [← chi_add]
  rw [sum_chi]
  congr 1
  apply propext
  constructor
  · intro h; funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    exact (zmod2_eq_of_add_eq_zero this).symm
  · intro h; subst h; funext i; simp only [Pi.add_apply, Pi.zero_apply]
    exact zmod2_add_self _

/-- Hamming weight of a binary vector. -/
def wt (W : ι → ZMod 2) : ℕ := (univ.filter fun i => W i ≠ 0).card

theorem wt_add_le (W W' : ι → ZMod 2) : wt (W + W') ≤ wt W + wt W' := by
  unfold wt
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at hi ⊢
  by_cases h1 : W i = 0
  · right; intro h2; exact hi (by rw [h1, h2, add_zero])
  · left; exact h1

omit [DecidableEq ι] in
theorem wt_zero : wt (0 : ι → ZMod 2) = 0 := by
  simp [wt]

/-- `f` has Fourier degree strictly below `D`: an explicit character expansion with no
coefficient on any character of weight at least `D`. -/
def DegLt (D : ℕ) (f : (ι → ZMod 2) → ZMod 3) : Prop :=
  ∃ c : (ι → ZMod 2) → ZMod 3, (∀ W, D ≤ wt W → c W = 0) ∧ ∀ x, f x = ∑ W, c W * chi W x

theorem DegLt.mono {D D' : ℕ} {f : (ι → ZMod 2) → ZMod 3} (h : D ≤ D') (hf : DegLt D f) :
    DegLt D' f := by
  obtain ⟨c, hc, hf⟩ := hf
  exact ⟨c, fun W hW => hc W (h.trans hW), hf⟩

theorem DegLt.zero (D : ℕ) : DegLt D (fun _ : ι → ZMod 2 => (0 : ZMod 3)) :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩

theorem DegLt.add {D : ℕ} {f g : (ι → ZMod 2) → ZMod 3} (hf : DegLt D f) (hg : DegLt D g) :
    DegLt D (fun x => f x + g x) := by
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨c', hc', hg⟩ := hg
  refine ⟨fun W => c W + c' W, fun W hW => by simp only [hc W hW, hc' W hW, add_zero],
    fun x => ?_⟩
  show f x + g x = ∑ W, (c W + c' W) * chi W x
  rw [hf, hg, ← sum_add_distrib]
  exact sum_congr rfl fun W _ => by ring

theorem DegLt.smul {D : ℕ} {f : (ι → ZMod 2) → ZMod 3} (a : ZMod 3) (hf : DegLt D f) :
    DegLt D (fun x => a * f x) := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨fun W => a * c W, fun W hW => by simp only [hc W hW, mul_zero], fun x => ?_⟩
  show a * f x = ∑ W, a * c W * chi W x
  rw [hf, mul_sum]
  exact sum_congr rfl fun W _ => by ring

theorem DegLt.const {D : ℕ} (hD : 1 ≤ D) (a : ZMod 3) :
    DegLt D (fun _ : ι → ZMod 2 => a) := by
  refine ⟨fun W => if W = 0 then a else 0, fun W hW => ?_, fun x => ?_⟩
  · have : W ≠ 0 := by
      rintro rfl
      rw [wt_zero] at hW
      omega
    simp [this]
  · rw [sum_eq_single (0 : ι → ZMod 2)]
    · simp [chi_zero]
    · intro W _ hW; simp [hW]
    · intro h; exact absurd (mem_univ _) h

theorem DegLt.sgVar (i : ι) : DegLt 2 (fun x : ι → ZMod 2 => sg (x i)) := by
  refine ⟨fun W => if W = Pi.single i 1 then 1 else 0, fun W hW => ?_, fun x => ?_⟩
  · have hwt : wt (Pi.single i (1 : ZMod 2) : ι → ZMod 2) = 1 := by
      unfold wt
      rw [card_eq_one]
      refine ⟨i, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have : W ≠ Pi.single i 1 := by
      rintro rfl; rw [hwt] at hW; omega
    simp [this]
  · rw [sum_eq_single (Pi.single i (1 : ZMod 2) : ι → ZMod 2)]
    · simp only [ite_true, one_mul, chi]
      congr 1
      rw [sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (mem_univ _) h
    · intro W _ hW; simp [hW]
    · intro h; exact absurd (mem_univ _) h

theorem DegLt.mul {D D' : ℕ} {f g : (ι → ZMod 2) → ZMod 3} (hf : DegLt D f)
    (hg : DegLt D' g) : DegLt (D + D' - 1) (fun x => f x * g x) := by
  obtain ⟨c, hc, hf⟩ := hf
  obtain ⟨c', hc', hg⟩ := hg
  refine ⟨fun V => ∑ W, c W * c' (V - W), fun V hV => ?_, fun x => ?_⟩
  · refine sum_eq_zero fun W _ => ?_
    by_cases h1 : D ≤ wt W
    · rw [hc W h1, zero_mul]
    · have h2 : D' ≤ wt (V - W) := by
        have := wt_add_le W (V - W)
        rw [add_sub_cancel] at this
        omega
      rw [hc' _ h2, mul_zero]
  · show f x * g x = ∑ V, (∑ W, c W * c' (V - W)) * chi V x
    rw [hf, hg, sum_mul_sum]
    have key : ∀ W, ∑ W' : ι → ZMod 2, c W * chi W x * (c' W' * chi W' x) =
        ∑ V : ι → ZMod 2, c W * c' (V - W) * chi V x := by
      intro W
      refine Fintype.sum_equiv (Equiv.addLeft W) _ _ fun W' => ?_
      simp only [Equiv.coe_addLeft, add_sub_cancel_left, chi_add]
      ring
    simp_rw [key]
    rw [sum_comm]
    exact sum_congr rfl fun V _ => by rw [sum_mul]

theorem DegLt.sum {κ : Type*} {D : ℕ} (s : Finset κ) (F : κ → (ι → ZMod 2) → ZMod 3)
    (hF : ∀ j ∈ s, DegLt D (F j)) : DegLt D (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DegLt.zero (ι := ι) D
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hF a (mem_insert_self a s)).add (ih fun j hj => hF j (mem_insert_of_mem hj))

theorem DegLt.prod {κ : Type*} (s : Finset κ) (F : κ → (ι → ZMod 2) → ZMod 3)
    (hF : ∀ j ∈ s, DegLt 3 (F j)) : DegLt (2 * s.card + 1) (fun x => ∏ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DegLt.const (ι := ι) (le_refl 1) 1
  | insert a s ha ih =>
    simp_rw [prod_insert ha]
    have := (hF a (mem_insert_self a s)).mul (ih fun j hj => hF j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem ha]
    exact this.mono (by omega)

/-- Expanding a product of factors `a_j + g_j` with `deg a_j ≤ 2`, `deg g_j ≤ 1`: the error
term has degree strictly below `2 |s|`. -/
theorem prod_split {κ : Type*} (s : Finset κ) (a g : κ → (ι → ZMod 2) → ZMod 3)
    (ha : ∀ j ∈ s, DegLt 3 (a j)) (hg : ∀ j ∈ s, DegLt 2 (g j)) :
    ∃ E : (ι → ZMod 2) → ZMod 3, DegLt (2 * s.card) E ∧
      ∀ x, ∏ j ∈ s, (a j x + g j x) = ∏ j ∈ s, a j x + E x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, DegLt.zero _, fun x => by simp⟩
  | insert b s hb ih =>
    obtain ⟨E, hE, hEq⟩ := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj => hg j (mem_insert_of_mem hj))
    have hab := ha b (mem_insert_self b s)
    have hgb := hg b (mem_insert_self b s)
    have hP : DegLt (2 * s.card + 1) (fun x => ∏ j ∈ s, a j x) :=
      DegLt.prod s a fun j hj => ha j (mem_insert_of_mem hj)
    refine ⟨fun x => a b x * E x + g b x * ∏ j ∈ s, a j x + g b x * E x, ?_, fun x => ?_⟩
    · rw [card_insert_of_notMem hb]
      refine ((hab.mul hE).mono (by omega)).add ?_ |>.add ?_
      · exact (hgb.mul hP).mono (by omega)
      · exact (hgb.mul hE).mono (by omega)
    · rw [prod_insert hb, prod_insert hb, hEq x]
      ring

/-- The Fourier functional at `V`. -/
def phi (V : ι → ZMod 2) (f : (ι → ZMod 2) → ZMod 3) : ZMod 3 := ∑ x, chi V x * f x

theorem phi_expansion (V : ι → ZMod 2) {f : (ι → ZMod 2) → ZMod 3}
    {c : (ι → ZMod 2) → ZMod 3} (hf : ∀ x, f x = ∑ W, c W * chi W x) :
    phi V f = (2 : ZMod 3) ^ Fintype.card ι * c V := by
  unfold phi
  simp_rw [hf, mul_sum]
  rw [sum_comm]
  have : ∀ W, ∑ x, chi V x * (c W * chi W x) =
      c W * (if W = V then (2 : ZMod 3) ^ Fintype.card ι else 0) := by
    intro W
    rw [← sum_chi_mul, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  simp_rw [this]
  rw [sum_eq_single V]
  · simp [mul_comm]
  · intro W _ hW; simp [hW]
  · intro h; exact absurd (mem_univ _) h

theorem phi_eq_zero_of_degLt {D : ℕ} {f : (ι → ZMod 2) → ZMod 3} (hf : DegLt D f)
    {V : ι → ZMod 2} (hV : D ≤ wt V) : phi V f = 0 := by
  obtain ⟨c, hc, hf⟩ := hf
  rw [phi_expansion V hf, hc V hV, mul_zero]

theorem phi_add (V : ι → ZMod 2) (f g : (ι → ZMod 2) → ZMod 3) :
    phi V (fun x => f x + g x) = phi V f + phi V g := by
  unfold phi; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring

theorem phi_smul (V : ι → ZMod 2) (a : ZMod 3) (f : (ι → ZMod 2) → ZMod 3) :
    phi V (fun x => a * f x) = a * phi V f := by
  unfold phi; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring

/-! ### The top coefficient is a doubled-row permanent -/

/-- Parity count vector of a map `p : ρ → ι`. -/
def cnt {ρ : Type*} [Fintype ρ] (p : ρ → ι) : ι → ZMod 2 :=
  fun i => ((univ.filter fun r => p r = i).card : ZMod 2)

theorem prod_sg_comp {ρ : Type*} [Fintype ρ] (p : ρ → ι) (x : ι → ZMod 2) :
    ∏ r, sg (x (p r)) = chi (cnt p) x := by
  unfold chi cnt
  rw [← sg_sum]
  congr 1
  rw [← sum_fiberwise univ p (fun r => x (p r))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (g := fun _ => x i) (fun r hr => by rw [(mem_filter.mp hr).2]),
    sum_const, nsmul_eq_mul]

/-- The indicator vector of the image of an embedding. -/
def imgVec {ρ : Type*} [Fintype ρ] (e : ρ ↪ ι) : ι → ZMod 2 :=
  fun i => if i ∈ univ.map e then 1 else 0

theorem wt_imgVec {ρ : Type*} [Fintype ρ] (e : ρ ↪ ι) : wt (imgVec e) = Fintype.card ρ := by
  unfold wt imgVec
  have : (univ.filter fun i => (if i ∈ univ.map e then (1 : ZMod 2) else 0) ≠ 0) =
      univ.map e := by
    ext i
    rw [mem_filter]
    by_cases h : i ∈ univ.map e
    · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => ⟨mem_univ _, one_ne_zero⟩⟩
    · rw [ite_eq_right h]; exact ⟨fun hh => absurd rfl hh.2, fun hh => absurd hh h⟩
  rw [this, card_map, card_univ]

/-- Exact characterization: a map of a `2d`-element set has parity vector equal to the image
indicator of the embedding `e` iff it is `e` composed with a permutation. -/
theorem cnt_eq_imgVec_iff {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (e : ρ ↪ ι) (p : ρ → ι) :
    cnt p = imgVec e ↔ ∃ σ : Equiv.Perm ρ, p = e ∘ σ := by
  constructor
  · intro h
    set T := univ.map e with hT
    have hfib : ∀ i, (univ.filter fun r => p r = i).card % 2 = if i ∈ T then 1 else 0 := by
      intro i
      have := congrFun h i
      unfold cnt imgVec at this
      have hv := congrArg ZMod.val this
      rw [ZMod.val_natCast] at hv
      by_cases hi : i ∈ T
      · rw [ite_eq_left hi] at hv ⊢
        exact hv
      · rw [ite_eq_right hi] at hv ⊢
        exact hv
    set n : ι → ℕ := fun i => (univ.filter fun r => p r = i).card with hn
    have htot : ∑ i, n i = Fintype.card ρ := by
      rw [hn, ← card_univ (α := ρ)]
      exact (card_eq_sum_card_fiberwise (fun r _ => mem_univ (p r))).symm
    have hpos : ∀ i ∈ T, 1 ≤ n i := by
      intro i hi
      have := hfib i
      rw [ite_eq_left hi] at this
      simp only [hn]
      omega
    have hsplit : ∑ i, n i = ∑ i ∈ T, n i + ∑ i ∈ univ \ T, n i := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ T)]
    have hTcard : T.card = Fintype.card ρ := by rw [hT, card_map, card_univ]
    have hle : ∑ i ∈ T, 1 ≤ ∑ i ∈ T, n i := sum_le_sum hpos
    rw [sum_const, smul_eq_mul, mul_one, hTcard] at hle
    have hout : ∑ i ∈ univ \ T, n i = 0 := by omega
    have hin : ∑ i ∈ T, n i = ∑ i ∈ T, 1 := by
      rw [sum_const, smul_eq_mul, mul_one, hTcard]; omega
    have hone : ∀ i ∈ T, n i = 1 :=
      fun i hi => ((sum_eq_sum_iff_of_le (fun j hj => hpos j hj)).mp hin.symm i hi).symm
    have hzero : ∀ i ∉ T, n i = 0 := fun i hi =>
      (sum_eq_zero_iff.mp hout) i (mem_sdiff.mpr ⟨mem_univ i, hi⟩)
    have hmem : ∀ r, p r ∈ T := by
      intro r
      by_contra hr
      have h0 := hzero (p r) hr
      simp only [hn] at h0
      rw [card_eq_zero] at h0
      have : r ∈ univ.filter fun r' => p r' = p r := by simp
      rw [h0] at this
      simp at this
    have hinj : Function.Injective p := by
      intro r r' hrr
      have h1 := hone (p r) (hmem r)
      simp only [hn] at h1
      obtain ⟨a, ha⟩ := card_eq_one.mp h1
      have hr : r ∈ univ.filter fun r'' => p r'' = p r := by simp
      have hr' : r' ∈ univ.filter fun r'' => p r'' = p r := by simp [hrr]
      rw [ha, mem_singleton] at hr hr'
      rw [hr, hr']
    have hex : ∀ r, ∃ c, e c = p r := by
      intro r
      obtain ⟨c, _, hc⟩ := mem_map.mp (hmem r)
      exact ⟨c, hc⟩
    choose f hf using hex
    have hfinj : Function.Injective f := by
      intro r r' hrr
      apply hinj
      rw [← hf r, ← hf r', hrr]
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), ?_⟩
    funext r
    simp [hf r]
  · rintro ⟨σ, rfl⟩
    funext i
    unfold cnt imgVec
    by_cases hi : i ∈ univ.map e
    · obtain ⟨c, _, rfl⟩ := mem_map.mp hi
      rw [ite_eq_left hi]
      have : (univ.filter fun r => (e ∘ σ) r = e c) = {σ.symm c} := by
        ext r
        simp only [Function.comp_apply, mem_filter, mem_univ, true_and, mem_singleton,
          EmbeddingLike.apply_eq_iff_eq]
        constructor
        · intro h; rw [← h, Equiv.symm_apply_apply]
        · intro h; rw [h, Equiv.apply_symm_apply]
      rw [this, card_singleton, Nat.cast_one]
    · rw [ite_eq_right hi]
      have : (univ.filter fun r => (e ∘ σ) r = i) = ∅ := by
        ext r
        simp only [Function.comp_apply, mem_filter, mem_univ, true_and, notMem_empty,
          iff_false]
        intro h
        exact hi (h ▸ mem_map_of_mem e (mem_univ (σ r)))
      rw [this, card_empty, Nat.cast_zero]

/-- The square matrix of selected columns with doubled rows. -/
def doubledMinor {d : ℕ} (B : Fin d → ι → ZMod 3) (e : Fin d × Fin 2 ↪ ι) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) (ZMod 3) :=
  Matrix.of fun r c => B r.1 (e c)

/-- **Top coefficient (2).** The Fourier coefficient of `∏_{rows} L_{row}` at the image of `e`
is the doubled-row permanent of the selected columns, times `2^{|ι|}`. -/
theorem phi_top {d : ℕ} (B : Fin d → ι → ZMod 3) (e : Fin d × Fin 2 ↪ ι) :
    phi (imgVec e) (fun x => ∏ r : Fin d × Fin 2, ∑ i, B r.1 i * sg (x i)) =
      (2 : ZMod 3) ^ Fintype.card ι * (doubledMinor B e).permanent := by
  have hexp : ∀ x : ι → ZMod 2, ∏ r : Fin d × Fin 2, ∑ i, B r.1 i * sg (x i) =
      ∑ p : Fin d × Fin 2 → ι, (∏ r, B r.1 (p r)) * chi (cnt p) x := by
    intro x
    rw [Fintype.prod_sum (fun (r : Fin d × Fin 2) (i : ι) => B r.1 i * sg (x i))]
    exact sum_congr rfl fun p _ => by rw [prod_mul_distrib, prod_sg_comp]
  unfold phi
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  have hin : ∀ p : Fin d × Fin 2 → ι, ∑ x, chi (imgVec e) x * ((∏ r, B r.1 (p r)) * chi (cnt p) x)
      = (∏ r, B r.1 (p r)) * (if cnt p = imgVec e then (2 : ZMod 3) ^ Fintype.card ι else 0) := by
    intro p
    rw [← sum_chi_mul, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  simp_rw [hin, mul_ite, mul_zero]
  rw [← sum_filter, ← sum_mul, mul_comm]
  congr 1
  have hperm : (doubledMinor B e).permanent =
      ∑ σ : Equiv.Perm (Fin d × Fin 2), ∏ r, B r.1 (e (σ r)) := by
    rw [← Matrix.permanent_transpose]
    rfl
  rw [hperm]
  symm
  refine sum_bij (fun σ _ => e ∘ σ) (fun σ _ => ?_) (fun σ _ τ _ h => ?_) (fun p hp => ?_)
    (fun σ _ => rfl)
  · rw [mem_filter]
    exact ⟨mem_univ _, (cnt_eq_imgVec_iff e _).mpr ⟨σ, rfl⟩⟩
  · exact Equiv.ext fun r => e.injective (congrFun h r)
  · obtain ⟨σ, hσ⟩ := (cnt_eq_imgVec_iff e p).mp (mem_filter.mp hp).2
    exact ⟨σ, mem_univ _, hσ.symm⟩

end Loop1

/-! ### Joint attainment from a doubled-row permanent certificate -/

section Joint

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k d : ℕ}

/-- **Binary dominance (1).** `A r i` is coordinate `r` of the binary difference `a_i`. Every
nonzero functional `u` touches strictly more switches of `R` than of `S`. -/
def BinaryDominance (A : Fin k → ι → ZMod 2) (R S : Finset ι) : Prop :=
  ∀ u : Fin k → ZMod 2, u ≠ 0 →
    (S.filter fun i => ∑ r, u r * A r i ≠ 0).card < (R.filter fun i => ∑ r, u r * A r i ≠ 0).card

/-- The weakened version of (1) that allows ties. -/
def WeakBinaryDominance (A : Fin k → ι → ZMod 2) (R S : Finset ι) : Prop :=
  ∀ u : Fin k → ZMod 2, u ≠ 0 →
    (S.filter fun i => ∑ r, u r * A r i ≠ 0).card ≤ (R.filter fun i => ∑ r, u r * A r i ≠ 0).card

/-- Simultaneous attainment of all of `U × V = 𝔽₂^k × 𝔽₃^d` by subset sums of the **same**
switches. `B j i` is coordinate `j` of the ternary difference `b_i`. -/
def JointlyAttains (A : Fin k → ι → ZMod 2) (B : Fin d → ι → ZMod 3) : Prop :=
  ∀ (z : Fin k → ZMod 2) (y : Fin d → ZMod 3), ∃ X : Finset ι,
    (∀ r, ∑ i ∈ X, A r i = z r) ∧ ∀ j, ∑ i ∈ X, B j i = y j

/-- Indicator of the binary fiber `A x = z`, as an element of `ZMod 3`. -/
def binInd (A : Fin k → ι → ZMod 2) (z : Fin k → ZMod 2) (x : ι → ZMod 2) : ZMod 3 :=
  ∏ r, ind2 (∑ i, A r i * x i + z r)

/-- The ternary indicator `P_y(x) = ∏_j (1 - ((B'x)_j - y_j)^2)`. -/
def terInd (B : Fin d → ι → ZMod 3) (y : Fin d → ZMod 3) (x : ι → ZMod 2) : ZMod 3 :=
  ∏ j, (1 - (∑ i, B j i * lift3 (x i) - y j) ^ 2)

/-- The ternary linear forms in the sign variables. -/
def linForm (B : Fin d → ι → ZMod 3) (j : Fin d) (x : ι → ZMod 2) : ZMod 3 :=
  ∑ i, B j i * sg (x i)

omit [DecidableEq ι] in
theorem binInd_ne_zero {A : Fin k → ι → ZMod 2} {z : Fin k → ZMod 2} {x : ι → ZMod 2}
    (h : binInd A z x ≠ 0) (r : Fin k) : ∑ i, A r i * x i = z r := by
  have := (prod_ne_zero_iff.mp h) r (mem_univ r)
  unfold ind2 at this
  by_cases ht : ∑ i, A r i * x i + z r = 0
  · exact zmod2_eq_of_add_eq_zero ht
  · exact absurd (ite_eq_right ht) this

omit [DecidableEq ι] in
theorem terInd_ne_zero {B : Fin d → ι → ZMod 3} {y : Fin d → ZMod 3} {x : ι → ZMod 2}
    (h : terInd B y x ≠ 0) (j : Fin d) : ∑ i, B j i * lift3 (x i) = y j :=
  sub_eq_zero.mp (one_sub_sq_ne_zero ((prod_ne_zero_iff.mp h) j (mem_univ j)))

omit [DecidableEq ι] in
/-- Fourier expansion of the binary fiber indicator. -/
theorem binInd_expand (A : Fin k → ι → ZMod 2) (z : Fin k → ZMod 2) (x : ι → ZMod 2) :
    binInd A z x = (2 : ZMod 3) ^ k *
      ∑ u : Fin k → ZMod 2, sg (∑ r, u r * z r) * chi (fun i => ∑ r, u r * A r i) x := by
  unfold binInd
  simp_rw [ind2_eq]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [Fintype.prod_sum (fun (r : Fin k) (u : ZMod 2) => sg (u * (∑ i, A r i * x i + z r)))]
  refine sum_congr rfl fun u _ => ?_
  rw [← sg_sum, chi, ← sg_add]
  congr 1
  have h1 : ∑ r, u r * (∑ i, A r i * x i + z r) =
      ∑ r, ∑ i, u r * A r i * x i + ∑ r, u r * z r := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [h1, sum_comm, add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [sum_mul]

theorem linForm_degLt (B : Fin d → ι → ZMod 3) (j : Fin d) : DegLt 2 (linForm B j) :=
  DegLt.sum univ _ fun i _ => (DegLt.sgVar i).smul (B j i)

theorem terInd_split (B : Fin d → ι → ZMod 3) (y : Fin d → ZMod 3) :
    ∃ E : (ι → ZMod 2) → ZMod 3, DegLt (2 * d) E ∧ ∀ x, terInd B y x =
      (-1) ^ d * ∏ r : Fin d × Fin 2, linForm B r.1 x + E x := by
  set c : Fin d → ZMod 3 := fun j => 2 * ∑ i, B j i - y j
  have hfac : ∀ j x, 1 - (∑ i, B j i * lift3 (x i) - y j) ^ 2 =
      (-1) * (linForm B j x * linForm B j x) + ((1 - c j ^ 2) + (-2 * c j) * linForm B j x) := by
    intro j x
    have : ∑ i, B j i * lift3 (x i) - y j = linForm B j x + c j := by
      simp only [linForm, c, lift3_eq, mul_add, sum_add_distrib, mul_sum]
      ring_nf
    rw [this]; ring
  obtain ⟨E, hE, hEq⟩ := prod_split (univ : Finset (Fin d))
    (fun j x => (-1) * (linForm B j x * linForm B j x))
    (fun j x => (1 - c j ^ 2) + (-2 * c j) * linForm B j x)
    (fun j _ => ((linForm_degLt B j).mul (linForm_degLt B j)).smul (-1))
    (fun j _ => (DegLt.const (by norm_num) _).add ((linForm_degLt B j).smul _))
  rw [card_univ, Fintype.card_fin] at hE
  refine ⟨E, hE, fun x => ?_⟩
  unfold terInd
  simp_rw [hfac]
  rw [hEq x, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fintype.prod_prod_type]
  simp_rw [Fin.prod_univ_two]

theorem terInd_degLt (B : Fin d → ι → ZMod 3) (y : Fin d → ZMod 3) :
    DegLt (2 * d + 1) (terInd B y) := by
  have h := DegLt.prod (univ : Finset (Fin d))
    (fun j x => 1 - (∑ i, B j i * lift3 (x i) - y j) ^ 2) fun j _ => by
      have hL : DegLt 2 (fun x : ι → ZMod 2 => ∑ i, B j i * lift3 (x i) - y j) := by
        have := (linForm_degLt B j).add (DegLt.const (ι := ι) (D := 2) (by norm_num)
          (2 * ∑ i, B j i - y j))
        refine (show (fun x : ι → ZMod 2 => ∑ i, B j i * lift3 (x i) - y j) =
          (fun x => linForm B j x + (2 * ∑ i, B j i - y j)) from ?_) ▸ this
        funext x
        simp only [linForm, lift3_eq, mul_add, sum_add_distrib, mul_sum]
        ring_nf
      have hsq := (hL.mul hL).smul (-1)
      have := (DegLt.const (ι := ι) (D := 3) (by norm_num) 1).add hsq
      refine (show (fun x : ι → ZMod 2 => 1 - (∑ i, B j i * lift3 (x i) - y j) ^ 2) =
        (fun x => 1 + (-1) * ((∑ i, B j i * lift3 (x i) - y j) *
          (∑ i, B j i * lift3 (x i) - y j))) from ?_) ▸ this
      funext x; ring
  rw [card_univ, Fintype.card_fin] at h
  exact h

/-- **Isolation.** For a nonzero functional, the symmetric difference of its support with the
selected columns `T ⊆ S` is strictly heavier than `|T| = 2d`. -/
theorem wt_shift_gt (A : Fin k → ι → ZMod 2) {R S : Finset ι} (hRS : Disjoint R S)
    (hdom : BinaryDominance A R S) (e : Fin d × Fin 2 ↪ ι) (heS : ∀ c, e c ∈ S)
    {u : Fin k → ZMod 2} (hu : u ≠ 0) :
    2 * d + 1 ≤ wt ((fun i => ∑ r, u r * A r i) + imgVec e) := by
  set W : ι → ZMod 2 := fun i => ∑ r, u r * A r i with hW
  set T := univ.map e with hT
  have hTS : T ⊆ S := by
    intro i hi
    obtain ⟨c, _, rfl⟩ := mem_map.mp hi
    exact heS c
  have hsub : (T.filter fun i => W i = 0) ∪ (R.filter fun i => W i ≠ 0) ⊆
      univ.filter fun i => (W + imgVec e) i ≠ 0 := by
    intro i hi
    simp only [mem_union, mem_filter] at hi
    rw [mem_filter]
    refine ⟨mem_univ i, ?_⟩
    show W i + imgVec e i ≠ 0
    unfold imgVec
    rcases hi with ⟨hiT, hWi⟩ | ⟨hiR, hWi⟩
    · rw [hWi, ite_eq_left hiT]; decide
    · have hiT : i ∉ T := fun h => disjoint_left.mp hRS hiR (hTS h)
      rw [ite_eq_right hiT, add_zero]; exact hWi
  have hdisj : Disjoint (T.filter fun i => W i = 0) (R.filter fun i => W i ≠ 0) :=
    disjoint_left.mpr fun i h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj] at h1
  have h2 := card_filter_add_card_filter_not (s := T) (p := fun i => W i = 0)
  have h3 : (T.filter fun i => ¬ W i = 0).card ≤ (S.filter fun i => W i ≠ 0).card :=
    card_le_card (filter_subset_filter _ hTS)
  have h4 : (S.filter fun i => W i ≠ 0).card < (R.filter fun i => W i ≠ 0).card := hdom u hu
  have hTc : T.card = 2 * d := by
    rw [hT, card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  unfold wt
  omega

/-- The certificate sum `Q = Σ_x [Ax = z] χ_T(x) P_y(x)`. -/
def certSum (A : Fin k → ι → ZMod 2) (B : Fin d → ι → ZMod 3) (e : Fin d × Fin 2 ↪ ι)
    (z : Fin k → ZMod 2) (y : Fin d → ZMod 3) : ZMod 3 :=
  ∑ x, binInd A z x * (chi (imgVec e) x * terInd B y x)

/-- Expansion of the certificate sum over the dual functionals; no dominance is used. -/
theorem certSum_expand (A : Fin k → ι → ZMod 2) (B : Fin d → ι → ZMod 3)
    (e : Fin d × Fin 2 ↪ ι) (z : Fin k → ZMod 2) (y : Fin d → ZMod 3) :
    certSum A B e z y = (2 : ZMod 3) ^ k * ∑ u : Fin k → ZMod 2,
      sg (∑ r, u r * z r) * phi ((fun i => ∑ r, u r * A r i) + imgVec e) (terInd B y) := by
  have hx : ∀ x, binInd A z x * (chi (imgVec e) x * terInd B y x) =
      ∑ u : Fin k → ZMod 2, (2 : ZMod 3) ^ k * (sg (∑ r, u r * z r) *
        (chi ((fun i => ∑ r, u r * A r i) + imgVec e) x * terInd B y x)) := by
    intro x
    rw [binInd_expand, mul_sum, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [chi_add]; ring
  unfold certSum phi
  simp_rw [hx]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, mul_sum]

/-- The isolated top coefficient: at any `2d` columns, `φ_T(P_y) = (-1)^d 2^{|ι|} per`. -/
theorem phi_terInd_top (B : Fin d → ι → ZMod 3) (y : Fin d → ZMod 3) (e : Fin d × Fin 2 ↪ ι) :
    phi (imgVec e) (terInd B y) =
      (-1) ^ d * ((2 : ZMod 3) ^ Fintype.card ι * (doubledMinor B e).permanent) := by
  obtain ⟨E, hE, hEq⟩ := terInd_split B y
  have hsplit : terInd B y = fun x =>
      (-1) ^ d * ∏ r : Fin d × Fin 2, linForm B r.1 x + E x := funext hEq
  rw [hsplit, phi_add, phi_smul, phi_eq_zero_of_degLt hE (by
    rw [wt_imgVec, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega), add_zero]
  unfold linForm
  rw [phi_top]

/-- **Exact evaluation of the certificate sum.** Under strict binary dominance, every
nonconstant character cancels on the fiber and
`Q = 2^k · (-1)^d · 2^{|ι|} · per(B_T^{[2]})`, independently of the targets. -/
theorem certSum_eq (A : Fin k → ι → ZMod 2) (B : Fin d → ι → ZMod 3) {R S : Finset ι}
    (hRS : Disjoint R S) (hdom : BinaryDominance A R S) (e : Fin d × Fin 2 ↪ ι)
    (heS : ∀ c, e c ∈ S) (z : Fin k → ZMod 2) (y : Fin d → ZMod 3) :
    certSum A B e z y = (2 : ZMod 3) ^ k * ((-1) ^ d *
      ((2 : ZMod 3) ^ Fintype.card ι * (doubledMinor B e).permanent)) := by
  have hQ := certSum_expand A B e z y
  rw [hQ]
  congr 1
  rw [sum_eq_single (0 : Fin k → ZMod 2)]
  · have h0 : (fun i => ∑ r, (0 : Fin k → ZMod 2) r * A r i) = 0 := by
      funext i; simp
    rw [h0, zero_add]
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, sg_zero, one_mul]
    exact phi_terInd_top B y e
  · intro u _ hu
    rw [phi_eq_zero_of_degLt (terInd_degLt B y) (wt_shift_gt A hRS hdom e heS hu), mul_zero]
  · intro h; exact absurd (mem_univ _) h

omit [DecidableEq ι] in
theorem attains_of_point {A : Fin k → ι → ZMod 2} {B : Fin d → ι → ZMod 3}
    {z : Fin k → ZMod 2} {y : Fin d → ZMod 3} {x : ι → ZMod 2}
    (hx : binInd A z x * terInd B y x ≠ 0) :
    ∃ X : Finset ι, (∀ r, ∑ i ∈ X, A r i = z r) ∧ ∀ j, ∑ i ∈ X, B j i = y j := by
  refine ⟨univ.filter fun i => x i ≠ 0, fun r => ?_, fun j => ?_⟩
  · rw [← binInd_ne_zero (left_ne_zero_of_mul hx) r, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x i = 0
    · rw [ite_eq_right (not_not.mpr h), h, mul_zero]
    · rw [ite_eq_left h, zmod2_eq_one_of_ne_zero h, mul_one]
  · rw [← terInd_ne_zero (right_ne_zero_of_mul hx) j, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x i = 0
    · rw [ite_eq_right (not_not.mpr h), h]; simp [lift3]
    · rw [ite_eq_left h, zmod2_eq_one_of_ne_zero h]; simp [lift3]

/-- **Loop 1, certificate form.** Strict binary dominance (1) together with `2d` columns in
`S` whose doubled-row permanent is nonzero gives simultaneous attainment of every target. -/
theorem jointlyAttains_of_certificate (A : Fin k → ι → ZMod 2) (B : Fin d → ι → ZMod 3)
    {R S : Finset ι} (hRS : Disjoint R S) (hdom : BinaryDominance A R S)
    (e : Fin d × Fin 2 ↪ ι) (heS : ∀ c, e c ∈ S) (hper : (doubledMinor B e).permanent ≠ 0) :
    JointlyAttains A B := by
  intro z y
  by_contra hno
  have hzero : ∀ x, binInd A z x * terInd B y x = 0 := by
    intro x
    by_contra hx
    exact hno (attains_of_point hx)
  have hQ0 : certSum A B e z y = 0 := by
    unfold certSum
    refine sum_eq_zero fun x _ => ?_
    rw [mul_left_comm, hzero x, mul_zero]
  rw [certSum_eq A B hRS hdom e heS z y] at hQ0
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hm1 : (-1 : ZMod 3) ≠ 0 := by decide
  exact mul_ne_zero (pow_ne_zero _ h2) (mul_ne_zero (pow_ne_zero _ hm1)
    (mul_ne_zero (pow_ne_zero _ h2) hper)) hQ0

/-- **Four label-disjoint bases** of `V = 𝔽₃^d` among the ternary columns of `S`. -/
def FourDisjointBases (B : Fin d → ι → ZMod 3) (S : Finset ι) : Prop :=
  ∃ g : Fin 4 × Fin d ↪ ι, (∀ q, g q ∈ S) ∧
    ∀ t : Fin 4, (Matrix.of fun j l : Fin d => B j (g (t, l))).det ≠ 0

/-- **The external algebraic input, as an explicit hypothesis.** For four nonsingular
`d × d` matrices over `𝔽₃`, the concatenation with every row doubled has full permanent rank:
some `2d` labelled columns carry a nonzero permanent. This is Yu, arXiv:2510.01300v2,
Theorem 3, and independently Keevash, arXiv:2612.28575, Corollary 1.3 at `p = 3`. It is
never assumed globally in this file; it is a parameter of the theorems that use it. -/
def YuKeevashPermHyp (d : ℕ) : Prop :=
  ∀ Q : Fin 4 → Matrix (Fin d) (Fin d) (ZMod 3), (∀ t, (Q t).det ≠ 0) →
    ∃ f : Fin d × Fin 2 ↪ Fin 4 × Fin d,
      (Matrix.of fun r c : Fin d × Fin 2 => Q (f c).1 r.1 (f c).2).permanent ≠ 0

/-- **Loop 1 (66S, claim (1)–(2)).** Strict binary dominance and four label-disjoint ternary
bases in `S` give simultaneous attainment of `U × V`, **parameterized by the Yu/Keevash
permanent-rank hypothesis**. -/
theorem jointlyAttains_of_yuKeevash (hyk : YuKeevashPermHyp d) (A : Fin k → ι → ZMod 2)
    (B : Fin d → ι → ZMod 3) {R S : Finset ι} (hRS : Disjoint R S)
    (hdom : BinaryDominance A R S) (h4 : FourDisjointBases B S) : JointlyAttains A B := by
  obtain ⟨g, hgS, hdet⟩ := h4
  obtain ⟨f, hf⟩ := hyk (fun t => Matrix.of fun j l : Fin d => B j (g (t, l))) hdet
  exact jointlyAttains_of_certificate A B hRS hdom (f.trans g) (fun c => hgS _) hf

end Joint

/-! ### Kernel-verified instances of the Yu/Keevash hypothesis and the scope of (1) -/

section Instances

/-- `d = 0`: the empty minor has permanent one. -/
theorem yuKeevash_zero : YuKeevashPermHyp 0 := by
  intro Q _
  refine ⟨⟨fun c => Fin.elim0 c.1, fun c _ _ => Fin.elim0 c.1⟩, ?_⟩
  rw [Matrix.permanent_isEmpty]
  exact one_ne_zero

theorem perm_two_by_two_doubled :
    ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
      (Matrix.of fun (_ c : Fin 1 × Fin 2) => if c.2 = 0 then a else b).permanent ≠ 0 := by
  decide

/-- `d = 1`: the hypothesis holds for **every** quadruple of nonsingular `1 × 1` matrices; the
columns of the first two blocks give the doubled-row permanent `2 q₀ q₁ ≠ 0`. -/
theorem yuKeevash_one : YuKeevashPermHyp 1 := by
  intro Q hQ
  let f : Fin 1 × Fin 2 ↪ Fin 4 × Fin 1 :=
    ⟨fun c => (Fin.castLE (by norm_num) c.2, 0), by decide⟩
  refine ⟨f, ?_⟩
  have h0 : Q 0 0 0 ≠ 0 := by simpa [Matrix.det_unique] using hQ 0
  have h1 : Q 1 0 0 ≠ 0 := by simpa [Matrix.det_unique] using hQ 1
  have hM : (Matrix.of fun r c : Fin 1 × Fin 2 => Q (f c).1 r.1 (f c).2) =
      Matrix.of fun (_ c : Fin 1 × Fin 2) => if c.2 = 0 then Q 0 0 0 else Q 1 0 0 := by
    ext r c
    obtain ⟨c1, c2⟩ := c
    have hc1 : c1 = 0 := Subsingleton.elim _ _
    have hr1 : r.1 = 0 := Subsingleton.elim _ _
    subst hc1
    fin_cases c2 <;> simp [f, hr1]
  rw [hM]
  exact perm_two_by_two_doubled _ _ h0 h1

theorem perm_diag_doubled :
    ∀ a b c e : ZMod 3, a ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 →
      (Matrix.of fun (r c' : Fin 2 × Fin 2) =>
        if r.1 = c'.1 then (if c'.2 = 0 then (if c'.1 = 0 then a else b)
          else (if c'.1 = 0 then c else e)) else 0).permanent ≠ 0 := by
  decide

/-- `d = 2`, every quadruple of nonsingular **diagonal** matrices: the first two blocks give a
nonzero doubled-row permanent. -/
theorem yuKeevash_two_diagonal (q : Fin 4 → Fin 2 → ZMod 3) (hq : ∀ t j, q t j ≠ 0) :
    ∃ f : Fin 2 × Fin 2 ↪ Fin 4 × Fin 2,
      (Matrix.of fun r c : Fin 2 × Fin 2 =>
        (Matrix.diagonal (q (f c).1)) r.1 (f c).2).permanent ≠ 0 := by
  let f : Fin 2 × Fin 2 ↪ Fin 4 × Fin 2 :=
    ⟨fun c => (Fin.castLE (by norm_num) c.2, c.1), by decide⟩
  refine ⟨f, ?_⟩
  have hM : (Matrix.of fun r c : Fin 2 × Fin 2 => (Matrix.diagonal (q (f c).1)) r.1 (f c).2) =
      Matrix.of fun (r c' : Fin 2 × Fin 2) =>
        if r.1 = c'.1 then (if c'.2 = 0 then (if c'.1 = 0 then q 0 0 else q 0 1)
          else (if c'.1 = 0 then q 1 0 else q 1 1)) else 0 := by
    ext r c
    obtain ⟨r1, r2⟩ := r
    obtain ⟨c1, c2⟩ := c
    fin_cases r1 <;> fin_cases c1 <;> fin_cases c2 <;> simp [f, Matrix.diagonal]
  rw [hM]
  exact perm_diag_doubled _ _ _ _ (hq 0 0) (hq 0 1) (hq 1 0) (hq 1 1)

/-- `d = 2` witness with four identity blocks, checked by evaluation. -/
theorem yuKeevash_two_identity :
    (Matrix.of fun r c : Fin 2 × Fin 2 =>
      ((1 : Matrix (Fin 2) (Fin 2) (ZMod 3))) r.1 c.1).permanent = 1 := by
  decide

/-- **Row-scaling invariance in characteristic three.** Scaling both copies of a row by a
nonzero `λ ∈ 𝔽₃` multiplies a doubled-row permanent by `λ² = 1`. -/
theorem permanent_rowScale_doubled {d : ℕ} (Λ : Fin d → ZMod 3) (hΛ : ∀ j, Λ j ≠ 0)
    (N : Matrix (Fin d × Fin 2) (Fin d × Fin 2) (ZMod 3)) :
    (Matrix.of fun r c => Λ r.1 * N r c).permanent = N.permanent := by
  have hsq : ∀ j, Λ j * Λ j = 1 := by
    intro j
    have := hΛ j
    revert this
    generalize Λ j = t
    revert t
    decide
  have hprod : ∀ σ : Equiv.Perm (Fin d × Fin 2), ∏ c, Λ (σ c).1 = 1 := by
    intro σ
    rw [Equiv.prod_comp σ (fun r => Λ r.1), Fintype.prod_prod_type]
    simp_rw [Fin.prod_univ_two, hsq]
    exact prod_const_one
  unfold Matrix.permanent
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  rw [prod_mul_distrib, hprod σ, one_mul]

/-- **Row-permutation invariance.** Reordering the coordinates of `V` does not change a
doubled-row permanent. -/
theorem permanent_rowPerm_doubled {d : ℕ} (π : Equiv.Perm (Fin d))
    (N : Matrix (Fin d × Fin 2) (Fin d × Fin 2) (ZMod 3)) :
    (Matrix.of fun r c => N (π r.1, r.2) c).permanent = N.permanent := by
  have : (Matrix.of fun r c => N (π r.1, r.2) c) =
      N.submatrix (Equiv.prodCongr π (Equiv.refl (Fin 2))) id := by
    ext r c; rfl
  rw [this, Matrix.permanent_permute_cols]

/-- Consequently a permanent certificate survives every monomial change of basis of `V`. -/
theorem doubledMinor_monomial_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (B : Fin d → ι → ZMod 3) (e : Fin d × Fin 2 ↪ ι) (π : Equiv.Perm (Fin d))
    (Λ : Fin d → ZMod 3) (hΛ : ∀ j, Λ j ≠ 0) :
    (doubledMinor (fun j i => Λ j * B (π j) i) e).permanent = (doubledMinor B e).permanent := by
  have h1 : doubledMinor (fun j i => Λ j * B (π j) i) e =
      Matrix.of fun r c => Λ r.1 * (Matrix.of fun r c => (doubledMinor B e) (π r.1, r.2) c) r c := by
    ext r c; rfl
  rw [h1, permanent_rowScale_doubled Λ hΛ, permanent_rowPerm_doubled]

/-! ### Full `GL(d, 𝔽₃)` invariance from uniqueness of the indicator expansion -/

/-- Left multiplication of the ternary columns by a `d × d` matrix. -/
def lmul {ι : Type*} {d : ℕ} (Q : Matrix (Fin d) (Fin d) (ZMod 3)) (B : Fin d → ι → ZMod 3) :
    Fin d → ι → ZMod 3 :=
  fun j i => ∑ l, Q j l * B l i

theorem terInd_eq_ite {ι : Type*} [Fintype ι] {d : ℕ} (B : Fin d → ι → ZMod 3)
    (y : Fin d → ZMod 3) (x : ι → ZMod 2) :
    terInd B y x = if (∀ j, ∑ i, B j i * lift3 (x i) = y j) then 1 else 0 := by
  unfold terInd
  simp_rw [one_sub_sq_eq_ite, sub_eq_zero]
  rw [prod_boole]
  by_cases h : ∀ j, ∑ i, B j i * lift3 (x i) = y j
  · rw [ite_eq_left (fun j _ => h j), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h fun j => h' j (mem_univ j)), ite_eq_right h]

/-- The ternary indicator is unchanged by an invertible change of coordinates of `V`. -/
theorem terInd_lmul {ι : Type*} [Fintype ι] {d : ℕ} (Q : Matrix (Fin d) (Fin d) (ZMod 3))
    (hQ : Q.det ≠ 0) (B : Fin d → ι → ZMod 3) (y : Fin d → ZMod 3) :
    terInd (lmul Q B) (Q.mulVec y) = terInd B y := by
  funext x
  rw [terInd_eq_ite, terInd_eq_ite]
  set v : ι → ZMod 3 := fun i => lift3 (x i)
  have hinj : Function.Injective Q.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det Q).mpr
      (isUnit_iff_ne_zero.mpr hQ))
  have hcomp : ∀ j, ∑ i, lmul Q B j i * lift3 (x i) =
      Q.mulVec (fun l => ∑ i, B l i * lift3 (x i)) j := by
    intro j
    simp only [lmul, Matrix.mulVec, dotProduct, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  simp_rw [hcomp]
  have hiff : (∀ j, Q.mulVec (fun l => ∑ i, B l i * lift3 (x i)) j = Q.mulVec y j) ↔
      ∀ j, ∑ i, B j i * lift3 (x i) = y j := by
    constructor
    · intro h j
      exact congrFun (hinj (funext h)) j
    · intro h j
      rw [show (fun l => ∑ i, B l i * lift3 (x i)) = y from funext h]
  by_cases h : ∀ j, ∑ i, B j i * lift3 (x i) = y j
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- **Basis invariance (referee 66S §2.2).** For every invertible `Q`, the doubled-row
permanent of any `2d` selected columns is unchanged by `B ↦ Q B`. The proof compares the
isolated top coefficients of the two equal indicator functions; no multilinearity of the
permanent is used. -/
theorem doubledMinor_lmul_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (Q : Matrix (Fin d) (Fin d) (ZMod 3)) (hQ : Q.det ≠ 0) (B : Fin d → ι → ZMod 3)
    (e : Fin d × Fin 2 ↪ ι) :
    (doubledMinor (lmul Q B) e).permanent = (doubledMinor B e).permanent := by
  have h1 := phi_terInd_top (lmul Q B) (Q.mulVec 0) e
  have h2 := phi_terInd_top B 0 e
  rw [terInd_lmul Q hQ B 0] at h1
  rw [h1] at h2
  have hu : ((-1 : ZMod 3) ^ d * (2 : ZMod 3) ^ Fintype.card ι) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
  have h3 : ((-1 : ZMod 3) ^ d * (2 : ZMod 3) ^ Fintype.card ι) *
      (doubledMinor (lmul Q B) e).permanent =
      ((-1 : ZMod 3) ^ d * (2 : ZMod 3) ^ Fintype.card ι) * (doubledMinor B e).permanent := by
    rw [mul_assoc, mul_assoc]; exact h2
  exact mul_left_cancel₀ hu h3

/-- The concatenation `[Q₀ Q₁ Q₂ Q₃]` as ternary columns indexed by `Fin 4 × Fin d`. -/
def catCols {d : ℕ} (Q : Fin 4 → Matrix (Fin d) (Fin d) (ZMod 3)) :
    Fin d → Fin 4 × Fin d → ZMod 3 :=
  fun j c => Q c.1 j c.2

/-- **Normalization `P = I`.** It suffices to prove the Yu/Keevash statement when the first
block is the identity. -/
theorem yuKeevash_of_normalized {d : ℕ}
    (hnorm : ∀ Q : Fin 4 → Matrix (Fin d) (Fin d) (ZMod 3), Q 0 = 1 → (∀ t, (Q t).det ≠ 0) →
      ∃ f : Fin d × Fin 2 ↪ Fin 4 × Fin d,
        (Matrix.of fun r c : Fin d × Fin 2 => Q (f c).1 r.1 (f c).2).permanent ≠ 0) :
    YuKeevashPermHyp d := by
  intro Q hQ
  have hu0 : IsUnit (Q 0).det := isUnit_iff_ne_zero.mpr (hQ 0)
  set P := (Q 0)⁻¹ with hP
  have hPdet : P.det ≠ 0 := (Matrix.isUnit_nonsing_inv_det (Q 0) hu0).ne_zero
  set Q' : Fin 4 → Matrix (Fin d) (Fin d) (ZMod 3) := fun t => P * Q t with hQ'
  have hQ'0 : Q' 0 = 1 := Matrix.nonsing_inv_mul (Q 0) hu0
  have hQ'det : ∀ t, (Q' t).det ≠ 0 := fun t => by
    simp only [hQ', Matrix.det_mul]; exact mul_ne_zero hPdet (hQ t)
  obtain ⟨f, hf⟩ := hnorm Q' hQ'0 hQ'det
  refine ⟨f, ?_⟩
  have hcat : lmul P (catCols Q) = catCols Q' := by
    funext j c
    simp only [lmul, catCols, hQ', Matrix.mul_apply]
  have key := doubledMinor_lmul_invariant P hPdet (catCols Q) f
  rw [hcat] at key
  have e1 : (Matrix.of fun r c : Fin d × Fin 2 => Q (f c).1 r.1 (f c).2) =
      doubledMinor (catCols Q) f := rfl
  have e2 : (Matrix.of fun r c : Fin d × Fin 2 => Q' (f c).1 r.1 (f c).2) =
      doubledMinor (catCols Q') f := rfl
  rw [e1, ← key, ← e2]
  exact hf

/-! ### `d = 2` in full: a kernel enumeration after normalization -/

/-- The fifteen four-column choices among the first three blocks. -/
def choices2 : List (List (Fin 4 × Fin 2)) :=
  [[(0,0),(0,1),(1,0),(1,1)], [(0,0),(0,1),(1,0),(2,0)], [(0,0),(0,1),(1,0),(2,1)],
   [(0,0),(0,1),(1,1),(2,0)], [(0,0),(0,1),(1,1),(2,1)], [(0,0),(0,1),(2,0),(2,1)],
   [(0,0),(1,0),(1,1),(2,0)], [(0,0),(1,0),(1,1),(2,1)], [(0,0),(1,0),(2,0),(2,1)],
   [(0,0),(1,1),(2,0),(2,1)], [(0,1),(1,0),(1,1),(2,0)], [(0,1),(1,0),(1,1),(2,1)],
   [(0,1),(1,0),(2,0),(2,1)], [(0,1),(1,1),(2,0),(2,1)], [(1,0),(1,1),(2,0),(2,1)]]

/-- Column map of a choice. -/
def choiceFun (l : List (Fin 4 × Fin 2)) (c : Fin 2 × Fin 2) : Fin 4 × Fin 2 :=
  l.getD (2 * c.1.val + c.2.val) (0, 0)

/-- Blocks `[I R S I]`. -/
def blocks2 (R S : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  ![1, R, S, 1]

/-- The doubled-row permanent of a choice. -/
def perChoice (Q : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 3)) (l : List (Fin 4 × Fin 2)) :
    ZMod 3 :=
  (Matrix.of fun r c : Fin 2 × Fin 2 => Q (choiceFun l c).1 r.1 (choiceFun l c).2).permanent

theorem choices2_injective : ∀ l ∈ choices2, Function.Injective (choiceFun l) := by
  decide

theorem choices2_blocks : ∀ l ∈ choices2, ∀ c, (choiceFun l c).1 ≠ 3 := by
  decide

/-- **Kernel enumeration.** For all `48²` pairs of invertible `R, S`, some four columns of the
doubled `[I R S]` carry a nonzero permanent. -/
theorem normalized_two_enumeration : ∀ R S : Matrix (Fin 2) (Fin 2) (ZMod 3),
    R.det ≠ 0 → S.det ≠ 0 → ∃ l ∈ choices2, perChoice (blocks2 R S) l ≠ 0 := by
  decide +kernel

/-- **The Yu/Keevash hypothesis holds unconditionally at `d = 2`** (kernel-checked: the
normalization `P = I` by full basis invariance, then an enumeration of all invertible pairs;
even three blocks suffice). -/
theorem yuKeevash_two : YuKeevashPermHyp 2 := by
  refine yuKeevash_of_normalized fun Q hQ0 hQ => ?_
  obtain ⟨l, hl, hper⟩ := normalized_two_enumeration (Q 1) (Q 2) (hQ 1) (hQ 2)
  refine ⟨⟨choiceFun l, choices2_injective l hl⟩, ?_⟩
  have hblk : ∀ c, Q (choiceFun l c).1 = blocks2 (Q 1) (Q 2) (choiceFun l c).1 := by
    intro c
    have h3 := choices2_blocks l hl c
    generalize (choiceFun l c).1 = t at h3 ⊢
    fin_cases t
    · simp [blocks2, hQ0]
    · simp [blocks2]
    · simp [blocks2]
    · exact absurd rfl h3
  have : (Matrix.of fun r c : Fin 2 × Fin 2 =>
      Q ((⟨choiceFun l, choices2_injective l hl⟩ : Fin 2 × Fin 2 ↪ Fin 4 × Fin 2) c).1 r.1
        ((⟨choiceFun l, choices2_injective l hl⟩ : Fin 2 × Fin 2 ↪ Fin 4 × Fin 2) c).2) =
      Matrix.of fun r c : Fin 2 × Fin 2 =>
        blocks2 (Q 1) (Q 2) (choiceFun l c).1 r.1 (choiceFun l c).2 := by
    ext r c
    simp only [Function.Embedding.coeFn_mk, Matrix.of_apply, hblk c]
  rw [this]
  exact hper

/-- Loop 1 is unconditional for ternary dimension at most two. -/
theorem jointlyAttains_dim_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] {k d : ℕ}
    (hd : d ≤ 2) (A : Fin k → ι → ZMod 2) (B : Fin d → ι → ZMod 3) {R S : Finset ι}
    (hRS : Disjoint R S) (hdom : BinaryDominance A R S) (h4 : FourDisjointBases B S) :
    JointlyAttains A B := by
  interval_cases d
  · exact jointlyAttains_of_yuKeevash yuKeevash_zero A B hRS hdom h4
  · exact jointlyAttains_of_yuKeevash yuKeevash_one A B hRS hdom h4
  · exact jointlyAttains_of_yuKeevash yuKeevash_two A B hRS hdom h4

/-- **Marginal coverage is not joint coverage** (66S Loop 1 attack). Two identical switches of
difference `(1,1)` cover each projection, but `(1,0)` is never a subset sum. -/
theorem marginal_not_joint :
    (∀ z : ZMod 2, ∃ X : Finset (Fin 2), ∑ _i ∈ X, (1 : ZMod 2) = z) ∧
    (∀ y : ZMod 3, ∃ X : Finset (Fin 2), ∑ _i ∈ X, (1 : ZMod 3) = y) ∧
    ¬ JointlyAttains (fun (_ : Fin 1) (_ : Fin 2) => (1 : ZMod 2))
        (fun (_ : Fin 1) (_ : Fin 2) => (1 : ZMod 3)) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  obtain ⟨X, hX, hY⟩ := h (fun _ => 1) (fun _ => 0)
  have hX0 := hX 0
  have hY0 := hY 0
  revert X
  decide

/-- **Strictness of (1) is necessary.** Four ternary unit switches give four label-disjoint
bases of `𝔽₃`, the tie version of (1) holds, and yet the binary target `1` is unreachable.
The failing instance has zero binary span, matching the referee's degenerate failures. -/
theorem ties_break_attainment :
    let A : Fin 1 → Fin 4 → ZMod 2 := fun _ _ => 0
    let B : Fin 1 → Fin 4 → ZMod 3 := fun _ _ => 1
    Disjoint (∅ : Finset (Fin 4)) univ ∧ WeakBinaryDominance A ∅ univ ∧
      FourDisjointBases B univ ∧ ¬ BinaryDominance A ∅ univ ∧ ¬ JointlyAttains A B := by
  intro A B
  refine ⟨disjoint_empty_left _, fun u _ => by simp [A], ?_, fun h => ?_, fun h => ?_⟩
  · refine ⟨⟨fun q => q.1, by decide⟩, fun q => mem_univ _, fun t => ?_⟩
    simp [B, Matrix.det_unique]
  · have := h (fun _ => 1) (by decide)
    simp [A] at this
  · obtain ⟨X, hX, _⟩ := h (fun _ => 1) (fun _ => 0)
    have := hX 0
    simp [A] at this


/-- Binary differences of the 66S tie example: support `{0, 1, 4, 5}`. -/
def tieA : Fin 1 → Fin 6 → ZMod 2 := fun _ i => if i = 2 ∨ i = 3 then 0 else 1

/-- All six ternary differences equal one. -/
def tieB : Fin 1 → Fin 6 → ZMod 3 := fun _ _ => 1

/-- The selected columns `T = {0, 1} ⊆ S`. -/
def tieE : Fin 1 × Fin 2 ↪ Fin 6 := ⟨fun c => Fin.castLE (by norm_num) c.2, by decide⟩

/-- `S = {0,1,2,3}`. -/
def tieS : Finset (Fin 6) := {0, 1, 2, 3}

/-- `R = {4,5}`. -/
def tieR : Finset (Fin 6) := {4, 5}

/-- **Isolation fails at a tie** (66S Loop 1, second attack). With a tie in (1) and four
disjoint ternary bases, the certificate sum is nonzero at binary target `0` but vanishes
identically at binary target `1`: the equal top coefficients of `T = {0,1}` and `{4,5}`
cancel. Attainment itself still holds, so this is a failure of the proof method, not of the
conclusion. -/
theorem tie_cancels_certificate :
    Disjoint tieR tieS ∧ WeakBinaryDominance tieA tieR tieS ∧
      ¬ BinaryDominance tieA tieR tieS ∧ FourDisjointBases tieB tieS ∧
      (∀ c, tieE c ∈ tieS) ∧ (doubledMinor tieB tieE).permanent ≠ 0 ∧
      (∀ y, certSum tieA tieB tieE (fun _ => 0) y ≠ 0) ∧
      (∀ y, certSum tieA tieB tieE (fun _ => 1) y = 0) ∧ JointlyAttains tieA tieB := by
  refine ⟨by decide, by unfold WeakBinaryDominance; decide +kernel,
    by unfold BinaryDominance; decide +kernel, ?_, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  · refine ⟨⟨fun q => Fin.castLE (by norm_num) q.1, by decide⟩, by decide, fun t => ?_⟩
    simp [tieB, Matrix.det_unique]
  · unfold JointlyAttains
    decide +kernel

end Instances



/-! ## Part II · Loops 2–3: linear-budget selection and edge-deletion accounting -/

section Loop2

/-- **Binary first touches, (4) left.** On the recorded list, binary steps contribute at most
zero to `X - Y`; with the concentrated counts this bounds the binary-first sites `m₂`. -/
theorem binary_first_touch {K ρ σ lam n m₂ X Y : ℝ}
    (hX : ρ * m₂ / K - lam * n ≤ X) (hY : Y ≤ σ * m₂ + lam * n) (hXY : X - Y ≤ 0) :
    (ρ / K - σ) * m₂ ≤ 2 * lam * n := by
  have : ρ * m₂ / K = ρ / K * m₂ := by ring
  nlinarith

/-- **Ternary first touches, (4) right.** Ternary steps contribute fewer than `4e` hits to `Z`
while losing `e` dimensions; the total rank is `r`. -/
theorem ternary_first_touch {K σ lam n r m₃ Z : ℝ}
    (hZ : σ * m₃ / K - lam * n ≤ Z) (hZr : Z ≤ 4 * r) :
    σ / K * m₃ ≤ 4 * r + lam * n := by
  have : σ * m₃ / K = σ / K * m₃ := by ring
  linarith

/-- The step ledger behind (4): binary steps have `x_s ≤ y_s`, ternary steps have
`z_s ≤ 4 e_s`, and the ternary dimensions lost add up to at most `r`. -/
theorem deletion_ledger {κ κ' : Type*} (bin : Finset κ) (ter : Finset κ')
    (x y : κ → ℝ) (z e : κ' → ℝ) (r : ℝ) (hb : ∀ s ∈ bin, x s - y s ≤ 0)
    (ht : ∀ s ∈ ter, z s ≤ 4 * e s) (hr : ∑ s ∈ ter, e s ≤ r) :
    ∑ s ∈ bin, x s - ∑ s ∈ bin, y s ≤ 0 ∧ ∑ s ∈ ter, z s ≤ 4 * r := by
  constructor
  · rw [← sum_sub_distrib]; exact sum_nonpos hb
  · calc ∑ s ∈ ter, z s ≤ ∑ s ∈ ter, 4 * e s := sum_le_sum ht
      _ = 4 * ∑ s ∈ ter, e s := by rw [mul_sum]
      _ ≤ 4 * r := by linarith

/-- Explicit form `m₂ ≤ 8 K λ n / (3 ρ)` at `σ = ρ/(4K)`. -/
theorem m2_explicit {K ρ σ lam n m₂ X Y : ℝ} (hK : 0 < K) (hρ : 0 < ρ)
    (hσ : σ = ρ / (4 * K)) (hX : ρ * m₂ / K - lam * n ≤ X) (hY : Y ≤ σ * m₂ + lam * n)
    (hXY : X - Y ≤ 0) : m₂ ≤ 8 * K * lam * n / (3 * ρ) := by
  have h := binary_first_touch hX hY hXY
  have hkey : (ρ / K - σ) * m₂ * (4 * K) = 3 * ρ * m₂ := by
    rw [hσ]; field_simp; ring
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 4 * K)]

/-- Explicit form `m₃ ≤ 4 K² (4 r + λ n) / ρ` at `σ = ρ/(4K)`. -/
theorem m3_explicit {K ρ σ lam n r m₃ Z : ℝ} (hK : 0 < K) (hρ : 0 < ρ)
    (hσ : σ = ρ / (4 * K)) (hZ : σ * m₃ / K - lam * n ≤ Z) (hZr : Z ≤ 4 * r) :
    m₃ ≤ 4 * K ^ 2 * (4 * r + lam * n) / ρ := by
  have h := ternary_first_touch hZ hZr
  have hkey : σ / K * m₃ * (4 * K ^ 2) = ρ * m₃ := by
    rw [hσ]; field_simp
  rw [le_div_iff₀ hρ]
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 4 * K ^ 2)]

/-- **Selection lemma accounting (Loop 2).** With the explicit cascade
`ρ = δ/4`, `σ = ρ/(4K)`, `λ = ρδ/(16K²)`, `c_δ = ρδ/(64K²)` and total rank `r ≤ c_δ n`,
the discarded sites satisfy `m₂ + m₃ ≤ δ n` and the colored sites number at most
`(ρ + σ + λ) n ≤ δ n`. No quantity depends on `log n` or on the length of the query list. -/
theorem selection_cascade {K δ n r m₂ m₃ X Y Z ρ σ lam c : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hn : 0 ≤ n) (hρ : ρ = δ / 4) (hσ : σ = ρ / (4 * K))
    (hlam : lam = ρ * δ / (16 * K ^ 2)) (hc : c = ρ * δ / (64 * K ^ 2)) (hr : r ≤ c * n)
    (hX : ρ * m₂ / K - lam * n ≤ X) (hY : Y ≤ σ * m₂ + lam * n) (hXY : X - Y ≤ 0)
    (hZ : σ * m₃ / K - lam * n ≤ Z) (hZr : Z ≤ 4 * r) :
    m₂ + m₃ ≤ δ * n ∧ (ρ + σ + lam) * n ≤ δ * n := by
  have hK0 : 0 < K := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have h2 := m2_explicit hK0 hρ0 hσ hX hY hXY
  have h3 := m3_explicit hK0 hρ0 hσ hZ hZr
  have e2 : 8 * K * lam * n / (3 * ρ) = δ * n / (6 * K) := by
    rw [hlam]; field_simp; ring
  have e3 : 4 * K ^ 2 * (4 * (c * n) + lam * n) / ρ = δ * n / 2 := by
    rw [hlam, hc]; field_simp; ring
  have h3' : m₃ ≤ δ * n / 2 := by
    calc m₃ ≤ 4 * K ^ 2 * (4 * r + lam * n) / ρ := h3
      _ ≤ 4 * K ^ 2 * (4 * (c * n) + lam * n) / ρ := by
          apply div_le_div_of_nonneg_right _ hρ0.le
          have : 0 ≤ 4 * K ^ 2 := by positivity
          nlinarith
      _ = δ * n / 2 := e3
  have h2' : m₂ ≤ δ * n / 6 := by
    calc m₂ ≤ δ * n / (6 * K) := e2 ▸ h2
      _ ≤ δ * n / 6 := by
          apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
          linarith
  have hδn : 0 ≤ δ * n := mul_nonneg hδ.le hn
  refine ⟨by linarith, ?_⟩
  have hσ' : σ ≤ δ / 16 := by
    rw [hσ, hρ, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlam' : lam ≤ δ / 64 := by
    rw [hlam, hρ, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ K ^ 2 := one_le_pow₀ hK
    nlinarith [mul_le_mul_of_nonneg_left hδ1 hδ.le]
  have : ρ + σ + lam ≤ δ := by rw [hρ] at *; linarith
  exact mul_le_mul_of_nonneg_right this hn

/-! ### Counting predicates before proposing: an exponent with no `log n` -/

/-- `Σ_{j ≤ k} C(N, j) ≤ (e N / k)^k`. -/
theorem sum_choose_le_exp_pow {N k : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    (∑ j ∈ range (k + 1), (N.choose j : ℝ)) ≤ (Real.exp 1 * N / k) ^ k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hk.trans_le hkN
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set t : ℝ := k / N with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hN]; exact_mod_cast hkN
  have hstep1 : (∑ j ∈ range (k + 1), (N.choose j : ℝ)) * t ^ k ≤
      ∑ j ∈ range (k + 1), (N.choose j : ℝ) * t ^ j := by
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 hjk) (by positivity)
  have hstep2 : ∑ j ∈ range (k + 1), (N.choose j : ℝ) * t ^ j ≤
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * t ^ j :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      fun _ _ _ => by positivity
  have hstep3 : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * t ^ j = (t + 1) ^ N := by
    rw [add_pow]
    exact sum_congr rfl fun j _ => by ring
  have hstep4 : (t + 1) ^ N ≤ Real.exp k := by
    calc (t + 1) ^ N ≤ (Real.exp t) ^ N :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp t) N
      _ = Real.exp (N * t) := by rw [← Real.exp_nat_mul]
      _ = Real.exp k := by rw [ht]; field_simp
  have hexp : Real.exp k = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hmain : (∑ j ∈ range (k + 1), (N.choose j : ℝ)) * t ^ k ≤ Real.exp 1 ^ k := by
    rw [← hexp]; linarith
  have htk : 0 < t ^ k := by positivity
  calc (∑ j ∈ range (k + 1), (N.choose j : ℝ)) ≤ Real.exp 1 ^ k / t ^ k := by
        rw [le_div_iff₀ htk]; exact hmain
    _ = (Real.exp 1 * N / k) ^ k := by
        rw [ht, div_pow, div_pow, mul_pow]; field_simp

/-- Monotonicity of `x ↦ x (1 + log (N / x))` on `(0, N]`. -/
theorem entropy_mono {x y N : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hyN : y ≤ N) :
    x * (1 + Real.log (N / x)) ≤ y * (1 + Real.log (N / y)) := by
  have hy : 0 < y := hx.trans_le hxy
  have hN : 0 < N := hy.trans_le hyN
  rw [Real.log_div hN.ne' hx.ne', Real.log_div hN.ne' hy.ne']
  have h1 : Real.log y - Real.log x ≤ y / x - 1 := by
    rw [← Real.log_div hy.ne' hx.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have h1' : x * (Real.log y - Real.log x) ≤ y - x := by
    have h := mul_le_mul_of_nonneg_left h1 hx.le
    have he : x * (y / x - 1) = y - x := by field_simp
    linarith
  have h2 : Real.log y ≤ Real.log N := Real.log_le_log hy hyN
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h2)]

/-- **No hidden `log n` (Loop 2 union bound).** If `k ≤ α n` tests are counted on a domain of
size `N = β n`, the logarithm of the trace count is at most `α (1 + log (β/α)) · n`: a linear
function of `n` whose coefficient depends only on `α, β`. -/
theorem predicate_count_linear {n k N : ℕ} {α β : ℝ} (hk : 0 < k) (hkN : k ≤ N)
    (hkα : (k : ℝ) ≤ α * n) (hN : (N : ℝ) = β * n) (hαβ : α ≤ β) :
    Real.log (∑ j ∈ range (k + 1), (N.choose j : ℝ)) ≤ α * (1 + Real.log (β / α)) * n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hαn : 0 < α * n := hk'.trans_le hkα
  have hn : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hαn; exact absurd hαn (lt_irrefl 0)
  have hα : 0 < α := by
    by_contra h; push Not at h; nlinarith
  have hpos : 0 < ∑ j ∈ range (k + 1), (N.choose j : ℝ) :=
    sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp⟩
  have h1 : Real.log (∑ j ∈ range (k + 1), (N.choose j : ℝ)) ≤
      k * (1 + Real.log (N / k)) := by
    have hle := sum_choose_le_exp_pow hk hkN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hk.trans_le hkN
    calc Real.log (∑ j ∈ range (k + 1), (N.choose j : ℝ))
        ≤ Real.log ((Real.exp 1 * N / k) ^ k) := Real.log_le_log hpos hle
      _ = k * (1 + Real.log (N / k)) := by
          rw [Real.log_pow, mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne'
            (by positivity), Real.log_exp]
  have hαN : α * n ≤ N := by rw [hN]; exact mul_le_mul_of_nonneg_right hαβ hn.le
  have h2 := entropy_mono hk' hkα hαN
  have h3 : (N : ℝ) / (α * n) = β / α := by
    rw [hN]; field_simp
  rw [h3] at h2
  linarith

/-- The predicate count beats the Hoeffding tail as soon as the coefficient
`α (1 + log (β / α))` is below `2 λ²`. -/
theorem union_bound_tail {n k N : ℕ} {α β lam : ℝ} (hk : 0 < k) (hkN : k ≤ N)
    (hkα : (k : ℝ) ≤ α * n) (hN : (N : ℝ) = β * n) (hαβ : α ≤ β) :
    (∑ j ∈ range (k + 1), (N.choose j : ℝ)) * (2 * Real.exp (-(2 * lam ^ 2) * n)) ≤
      2 * Real.exp (-(2 * lam ^ 2 - α * (1 + Real.log (β / α))) * n) := by
  have h := predicate_count_linear hk hkN hkα hN hαβ
  have hpos : 0 < ∑ j ∈ range (k + 1), (N.choose j : ℝ) :=
    sum_pos' (fun _ _ => by positivity) ⟨0, by simp, by simp⟩
  have hle : (∑ j ∈ range (k + 1), (N.choose j : ℝ)) ≤
      Real.exp (α * (1 + Real.log (β / α)) * n) := by
    rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr h
  calc (∑ j ∈ range (k + 1), (N.choose j : ℝ)) * (2 * Real.exp (-(2 * lam ^ 2) * n))
      ≤ Real.exp (α * (1 + Real.log (β / α)) * n) * (2 * Real.exp (-(2 * lam ^ 2) * n)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 2 * Real.exp (-(2 * lam ^ 2 - α * (1 + Real.log (β / α))) * n) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- `log z ≤ 2 √z`. -/
theorem log_le_two_sqrt {z : ℝ} (hz : 0 < z) : Real.log z ≤ 2 * Real.sqrt z := by
  have hs : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have h1 : Real.log (Real.sqrt z) ≤ Real.sqrt z - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log z = 2 * Real.log (Real.sqrt z) := by
    rw [Real.log_sqrt hz.le]; ring
  linarith

/-- The exponent coefficient tends to zero with `α`: `α (1 + log (β/α)) ≤ α + 2 √(α β)`. -/
theorem entropy_coeff_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    α * (1 + Real.log (β / α)) ≤ α + 2 * Real.sqrt (α * β) := by
  have h := log_le_two_sqrt (div_pos hβ hα)
  have hsq : α * Real.sqrt (β / α) = Real.sqrt (α * β) := by
    have : α * β = α ^ 2 * (β / α) := by field_simp
    rw [this, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  nlinarith [mul_le_mul_of_nonneg_left h hα.le]

/-- An explicit sufficient choice: `α ≤ λ²/2` and `α ≤ λ⁴/(16 β)` give coefficient `≤ λ²`. -/
theorem entropy_coeff_small {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h1 : α ≤ lam ^ 2 / 2) (h2 : α ≤ lam ^ 4 / (16 * β)) :
    α * (1 + Real.log (β / α)) ≤ lam ^ 2 := by
  have h := entropy_coeff_le hα hβ
  have hab : α * β ≤ (lam ^ 2 / 4) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  have hs : Real.sqrt (α * β) ≤ lam ^ 2 / 4 := by
    calc Real.sqrt (α * β) ≤ Real.sqrt ((lam ^ 2 / 4) ^ 2) := Real.sqrt_le_sqrt hab
      _ = lam ^ 2 / 4 := Real.sqrt_sq (by positivity)
  linarith

/-- **Sauer–Shelah to an exponential with linear exponent.** A family of traces on an
`N`-point domain with VC dimension at most `k` has at most `(e N / k)^k` members. -/
theorem traces_le_exp {α : Type*} [DecidableEq α] [Fintype α] (𝒜 : Finset (Finset α)) {k : ℕ}
    (hk : 0 < k) (hkN : k ≤ Fintype.card α) (hvc : 𝒜.vcDim ≤ k) :
    (𝒜.card : ℝ) ≤ (Real.exp 1 * Fintype.card α / k) ^ k := by
  have h1 := 𝒜.card_le_card_shatterer
  have h2 := 𝒜.card_shatterer_le_sum_vcDim
  have h3 : ∑ j ∈ Iic 𝒜.vcDim, (Fintype.card α).choose j ≤
      ∑ j ∈ range (k + 1), (Fintype.card α).choose j :=
    sum_le_sum_of_subset (fun j hj => mem_range.mpr (by
      have := mem_Iic.mp hj; omega))
  have h4 : (𝒜.card : ℝ) ≤ ∑ j ∈ range (k + 1), ((Fintype.card α).choose j : ℝ) := by
    have : 𝒜.card ≤ ∑ j ∈ range (k + 1), (Fintype.card α).choose j :=
      h1.trans (h2.trans h3)
    exact_mod_cast this
  exact h4.trans (sum_choose_le_exp_pow hk hkN)

end Loop2

/-! ### Loop 3: prism menus span all unary tables; the linear loss ledger -/

section Loop3

/-- **Menu-span annihilator (Loop 3).** A unary table on `𝔽₅` labels, normalized at zero, whose
increments `f(a+1) - f(a)` are constant, vanishes in any field where `5 ≠ 0`: summing over the
five labels kills the constant. -/
theorem unary_vanishes {K : Type*} [Field K] (h5 : (5 : K) ≠ 0) (f : ZMod 5 → K)
    (hf0 : f 0 = 0) (c : K) (hc : ∀ a, f (a + 1) - f a = c) : ∀ a, f a = 0 := by
  have hsum : ∑ a : ZMod 5, (f (a + 1) - f a) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun a => rfl
  simp_rw [hc] at hsum
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hsum with h | h
    · exact absurd (by exact_mod_cast h) h5
    · exact h
  have hstep : ∀ a, f (a + 1) = f a := fun a => by
    have := hc a; rw [hc0, sub_eq_zero] at this; exact this
  have hnat : ∀ m : ℕ, f (m : ZMod 5) = 0 := by
    intro m
    induction m with
    | zero => simpa using hf0
    | succ m ih => rw [Nat.cast_succ, hstep, ih]
  intro a
  rw [← ZMod.natCast_zmod_val a]
  exact hnat _

theorem unary_vanishes_mod2 (f : ZMod 5 → ZMod 2) (hf0 : f 0 = 0) (c : ZMod 2)
    (hc : ∀ a, f (a + 1) - f a = c) : ∀ a, f a = 0 :=
  unary_vanishes (by decide) f hf0 c hc

theorem unary_vanishes_mod3 (f : ZMod 5 → ZMod 3) (hf0 : f 0 = 0) (c : ZMod 3)
    (hc : ∀ a, f (a + 1) - f a = c) : ∀ a, f a = 0 :=
  unary_vanishes (by decide) f hf0 c hc

/-- In characteristic five the identity table has constant increments but does not vanish:
the menu argument genuinely needs readings at the primes two and three. -/
theorem unary_survives_mod5 :
    (∀ a : ZMod 5, (a + 1) - a = 1) ∧ (0 : ZMod 5) = 0 ∧ (1 : ZMod 5) ≠ 0 := by
  decide

/-- **Cubic neighbor bound.** In a graph of maximum degree three, an edge shares an endpoint
with at most four other edges. -/
theorem cubic_edge_neighbors {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3) {u v : V} (huv : G.Adj u v) :
    ((G.incidenceFinset u ∪ G.incidenceFinset v).erase s(u, v)).card ≤ 4 := by
  have hu : s(u, v) ∈ G.incidenceFinset u := by
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨huv, Sym2.mem_mk_left u v⟩
  have hv : s(u, v) ∈ G.incidenceFinset v := by
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨huv, Sym2.mem_mk_right u v⟩
  rw [erase_union_distrib]
  refine (card_union_le _ _).trans ?_
  rw [card_erase_of_mem hu, card_erase_of_mem hv, G.card_incidenceFinset_eq_degree,
    G.card_incidenceFinset_eq_degree]
  have := hdeg u
  have := hdeg v
  omega

/-- Neighbors of a selected set of edges cost at most four per selected edge. -/
theorem selected_neighbors_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3) (sel : Finset (V × V))
    (hsel : ∀ p ∈ sel, G.Adj p.1 p.2) :
    (sel.biUnion fun p =>
      (G.incidenceFinset p.1 ∪ G.incidenceFinset p.2).erase s(p.1, p.2)).card ≤
        4 * sel.card := by
  refine (card_biUnion_le).trans ?_
  calc ∑ p ∈ sel, ((G.incidenceFinset p.1 ∪ G.incidenceFinset p.2).erase s(p.1, p.2)).card
      ≤ ∑ _p ∈ sel, 4 := sum_le_sum fun p hp => cubic_edge_neighbors G hdeg (hsel p hp)
    _ = 4 * sel.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **The `31 δ n` ledger (Loop 3).** An initial deletion and five color batches, each losing
its discarded sites, its selected switches and their neighbors, lose at most `31 D` base edges,
where `D = ⌊δ n⌋`. The bound does not depend on the number of readings. -/
theorem linear_budget_loss {E : Type*} [DecidableEq E] (D : ℕ) (init : Finset E)
    (disc sel nbr : Fin 5 → Finset E) (hinit : init.card ≤ D) (hdisc : ∀ c, (disc c).card ≤ D)
    (hsel : ∀ c, (sel c).card ≤ D) (hnbr : ∀ c, (nbr c).card ≤ 4 * (sel c).card) :
    (init ∪ univ.biUnion fun c => disc c ∪ sel c ∪ nbr c).card ≤ 31 * D := by
  refine (card_union_le _ _).trans ?_
  have hb : (univ.biUnion fun c => disc c ∪ sel c ∪ nbr c).card ≤ 30 * D := by
    refine card_biUnion_le.trans ?_
    calc ∑ c, (disc c ∪ sel c ∪ nbr c).card ≤ ∑ _c : Fin 5, 6 * D := by
          refine sum_le_sum fun c _ => ?_
          refine (card_union_le _ _).trans ?_
          have := card_union_le (disc c) (sel c)
          have := hdisc c; have := hsel c; have := hnbr c
          omega
      _ = 30 * D := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  omega

/-- **Contrast with 48S.** A closure deleting `64 H₀ |F|` base edges at spread `H₀ ≥ C L` stays
below `δ n` only if `|F| ≤ δ n / (64 C L)`: a budget of order `n / log n`. -/
theorem cap48_forces_log_budget {C L H₀ F δ n : ℝ} (hC : 0 < C) (hL : 0 < L)
    (hH : C * L ≤ H₀) (hF : 0 ≤ F) (hcap : 64 * H₀ * F ≤ δ * n) :
    F ≤ δ * n / (64 * C * L) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hH hF]

end Loop3

/-! ## Part III · Loop 6: the typed closed marked calculus -/

section Calculus

variable {N : ℕ}

/-- An affine mod-six score `Σ_i coef_i x_i + const` on Boolean variables. -/
structure AffScore (N : ℕ) where
  coef : Fin N → ZMod 6
  const : ZMod 6

/-- A Boolean value as a residue. -/
def bval (b : Bool) : ZMod 6 := if b then 1 else 0

/-- Evaluation of a score at a Boolean point. -/
def AffScore.eval (f : AffScore N) (α : Fin N → Bool) : ZMod 6 :=
  ∑ i, f.coef i * bval (α i) + f.const

/-- The linear combination `a f + b g` of two scores. -/
def AffScore.lin (a : ZMod 6) (f : AffScore N) (b : ZMod 6) (g : AffScore N) : AffScore N :=
  ⟨fun i => a * f.coef i + b * g.coef i, a * f.const + b * g.const⟩

theorem AffScore.eval_lin (a : ZMod 6) (f : AffScore N) (b : ZMod 6) (g : AffScore N)
    (α : Fin N → Bool) : (AffScore.lin a f b g).eval α = a * f.eval α + b * g.eval α := by
  simp only [AffScore.eval, AffScore.lin, mul_add, mul_sum, add_mul, sum_add_distrib]
  ring_nf

/-- The zero score. -/
def AffScore.zero : AffScore N := ⟨fun _ => 0, 0⟩

/-- The score of a single variable. -/
def AffScore.var (i : Fin N) : AffScore N := ⟨fun j => if j = i then 1 else 0, 0⟩

theorem AffScore.eval_zero (α : Fin N → Bool) : (AffScore.zero : AffScore N).eval α = 0 := by
  simp [AffScore.eval, AffScore.zero]

theorem AffScore.eval_var (i : Fin N) (α : Fin N → Bool) :
    (AffScore.var i).eval α = bval (α i) := by
  simp [AffScore.eval, AffScore.var]

/-- A disjunct: an arbitrary residue table on an affine score. -/
structure Disj (N : ℕ) where
  score : AffScore N
  table : Finset (ZMod 6)

/-- Truth of a disjunct. -/
def Disj.Holds (D : Disj N) (α : Fin N → Bool) : Prop := D.score.eval α ∈ D.table

/-- An affine line is a disjunction of tables. -/
abbrev Line (N : ℕ) := List (Disj N)

/-- Truth of a line. -/
def Line.Holds (L : Line N) (α : Fin N → Bool) : Prop := ∃ D ∈ L, D.Holds α

/-- The equation disjunct `[f = v]`. -/
def eqD (f : AffScore N) (v : ZMod 6) : Disj N := ⟨f, {v}⟩

theorem eqD_holds (f : AffScore N) (v : ZMod 6) (α : Fin N → Bool) :
    (eqD f v).Holds α ↔ f.eval α = v := mem_singleton

/-- A step of the closed marked calculus: present premises as (marked part, unmarked context),
the marked conclusion part, and the unmarked conclusion context. -/
structure MarkedStep (N : ℕ) where
  prem : List (Line N × Line N)
  concl : Line N
  ctx : Line N

/-- Marked occurrences, including outputs. -/
def MarkedStep.marks (s : MarkedStep N) : ℕ :=
  (s.prem.map fun p => p.1.length).sum + s.concl.length

/-- The premise lines. -/
def MarkedStep.premLines (s : MarkedStep N) : List (Line N) := s.prem.map fun p => p.1 ++ p.2

/-- The conclusion line. -/
def MarkedStep.conclLine (s : MarkedStep N) : Line N := s.concl ++ s.ctx

/-- **Closed marked validity (66S Loop 6).** At most two premises, at most 256 marked
occurrences, contexts preserved up to contraction and weakening, and the conjunction of the
present marked premise disjunctions implies the marked conclusion on the whole Boolean cube.
An empty marked part of a present premise is false; a missing premise imposes nothing. -/
def MarkedStep.Valid (s : MarkedStep N) : Prop :=
  s.prem.length ≤ 2 ∧ s.marks ≤ 256 ∧ (∀ p ∈ s.prem, ∀ D ∈ p.2, D ∈ s.ctx) ∧
    ∀ α, (∀ p ∈ s.prem, Line.Holds p.1 α) → Line.Holds s.concl α

/-- **Soundness of the closed marked calculus.** -/
theorem MarkedStep.sound {s : MarkedStep N} (hs : s.Valid) (α : Fin N → Bool)
    (hp : ∀ L ∈ s.premLines, Line.Holds L α) : Line.Holds s.conclLine α := by
  obtain ⟨_, _, hctx, himp⟩ := hs
  by_cases h : ∀ p ∈ s.prem, Line.Holds p.1 α
  · obtain ⟨D, hD, hDα⟩ := himp α h
    exact ⟨D, List.mem_append_left _ hD, hDα⟩
  · push Not at h
    obtain ⟨p, hp_mem, hnot⟩ := h
    obtain ⟨D, hD, hDα⟩ := hp (p.1 ++ p.2) (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)
    rcases List.mem_append.mp hD with h1 | h2
    · exact absurd ⟨D, h1, hDα⟩ hnot
    · exact ⟨D, List.mem_append_right _ (hctx p hp_mem D h2), hDα⟩

/-- Any sound inference whose premise and conclusion parts together carry at most 256
disjuncts is a single marked step: local semantic weakening costs one line. -/
theorem semantic_local_step {P Q : Line N} (hPQ : P.length + Q.length ≤ 256)
    (himp : ∀ α, Line.Holds P α → Line.Holds Q α) : (MarkedStep.mk [(P, [])] Q []).Valid := by
  refine ⟨by simp, by simpa [MarkedStep.marks] using hPQ, by simp, fun α h => ?_⟩
  exact himp α (h _ (List.mem_singleton_self _))

/-- **Raz–Tzameret addition with arbitrary `ℤ/6` coefficients.** From `C ∨ [f = u]` and
`D ∨ [g = v]` derive `C ∨ D ∨ [a f + b g = a u + b v]`. -/
def rtLinComb (f g : AffScore N) (a b u v : ZMod 6) (C D : Line N) : MarkedStep N :=
  ⟨[([eqD f u], C), ([eqD g v], D)], [eqD (AffScore.lin a f b g) (a * u + b * v)], C ++ D⟩

theorem rtLinComb_valid (f g : AffScore N) (a b u v : ZMod 6) (C D : Line N) :
    (rtLinComb f g a b u v C D).Valid ∧ (rtLinComb f g a b u v C D).marks ≤ 4 ∧
      (rtLinComb f g a b u v C D).prem.length ≤ 2 := by
  refine ⟨⟨by simp [rtLinComb], by simp [rtLinComb, MarkedStep.marks], ?_, ?_⟩,
    by simp [rtLinComb, MarkedStep.marks], by simp [rtLinComb]⟩
  · intro p hp E hE
    simp only [rtLinComb, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact List.mem_append_left _ hE
    · exact List.mem_append_right _ hE
  · intro α h
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    obtain ⟨E1, hE1, hE1α⟩ := h1
    obtain ⟨E2, hE2, hE2α⟩ := h2
    simp only [List.mem_singleton] at hE1 hE2
    subst hE1 hE2
    rw [eqD_holds] at hE1α hE2α
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [eqD_holds, AffScore.eval_lin, hE1α, hE2α]

/-- **Weakening.** From `C` derive `C ∨ E`. -/
def rtWeaken (C : Line N) (E : Disj N) : MarkedStep N := ⟨[([], C)], [E], C⟩

theorem rtWeaken_valid (C : Line N) (E : Disj N) :
    (rtWeaken C E).Valid ∧ (rtWeaken C E).marks ≤ 4 := by
  refine ⟨⟨by simp [rtWeaken], by simp [rtWeaken, MarkedStep.marks], ?_, ?_⟩,
    by simp [rtWeaken, MarkedStep.marks]⟩
  · intro p hp E' hE'
    simp only [rtWeaken, List.mem_singleton] at hp
    subst hp; exact hE'
  · intro α h
    obtain ⟨_, hD, _⟩ := h _ (List.mem_singleton_self _)
    exact absurd hD (List.not_mem_nil)

/-- **Simplification.** From `C ∨ [0 = c]` with `c ≠ 0` derive `C`. -/
def rtSimplify (C : Line N) (c : ZMod 6) : MarkedStep N :=
  ⟨[([eqD AffScore.zero c], C)], [], C⟩

theorem rtSimplify_valid (C : Line N) {c : ZMod 6} (hc : c ≠ 0) :
    (rtSimplify C c).Valid ∧ (rtSimplify C c).marks ≤ 4 := by
  refine ⟨⟨by simp [rtSimplify], by simp [rtSimplify, MarkedStep.marks], ?_, ?_⟩,
    by simp [rtSimplify, MarkedStep.marks]⟩
  · intro p hp E' hE'
    simp only [rtSimplify, List.mem_singleton] at hp
    subst hp; exact hE'
  · intro α h
    obtain ⟨E, hE, hEα⟩ := h _ (List.mem_singleton_self _)
    simp only [List.mem_singleton] at hE
    subst hE
    rw [eqD_holds, AffScore.eval_zero] at hEα
    exact absurd hEα.symm hc

/-- **Boolean input rule** `[x_i = 0] ∨ [x_i = 1]`, with no premise. -/
def rtBool (i : Fin N) : MarkedStep N :=
  ⟨[], [eqD (AffScore.var i) 0, eqD (AffScore.var i) 1], []⟩

theorem rtBool_valid (i : Fin N) : (rtBool i).Valid ∧ (rtBool i).marks ≤ 4 := by
  refine ⟨⟨by simp [rtBool], by simp [rtBool, MarkedStep.marks], by simp [rtBool], ?_⟩,
    by simp [rtBool, MarkedStep.marks]⟩
  intro α _
  cases h : α i
  · exact ⟨_, List.mem_cons_self .., by rw [eqD_holds, AffScore.eval_var, h]; rfl⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _),
      by rw [eqD_holds, AffScore.eval_var, h]; rfl⟩

/-- **Contraction.** From `C ∨ E ∨ E` derive `C ∨ E`. -/
def rtContract (C : Line N) (E : Disj N) : MarkedStep N := ⟨[([E, E], C)], [E], C⟩

theorem rtContract_valid (C : Line N) (E : Disj N) :
    (rtContract C E).Valid ∧ (rtContract C E).marks ≤ 4 := by
  refine ⟨⟨by simp [rtContract], by simp [rtContract, MarkedStep.marks], ?_, ?_⟩,
    by simp [rtContract, MarkedStep.marks]⟩
  · intro p hp E' hE'
    simp only [rtContract, List.mem_singleton] at hp
    subst hp; exact hE'
  · intro α h
    obtain ⟨E', hE', hE'α⟩ := h _ (List.mem_singleton_self _)
    have : E' = E := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE'
      rcases hE' with h | h <;> exact h
    subst this
    exact ⟨E', List.mem_singleton_self _, hE'α⟩

/-! ### `Res(⊕)` inside mod six: the row operation and its chains -/

/-- The parity disjunct `[3F = 3A]`, the embedding of `Res(⊕)` into `ℤ/6`. -/
def xd (F : AffScore N) (A : ZMod 6) : Disj N := eqD (AffScore.lin 3 F 0 F) (3 * A)

/-- Sum of two scores. -/
def AffScore.add (F G : AffScore N) : AffScore N := AffScore.lin 1 F 1 G

theorem parity_row_op : ∀ F G A B : ZMod 6,
    (3 * F = 3 * A ∨ 3 * G = 3 * B) → (3 * (F + G) = 3 * (A + B + 1) ∨ 3 * G = 3 * B) := by
  decide

theorem parity_row_op_inv : ∀ F G A B : ZMod 6,
    (3 * (F + G) = 3 * (A + B + 1) ∨ 3 * G = 3 * B) → (3 * F = 3 * A ∨ 3 * G = 3 * B) := by
  decide

theorem xd_holds (F : AffScore N) (A : ZMod 6) (α : Fin N → Bool) :
    (xd F A).Holds α ↔ 3 * F.eval α = 3 * A := by
  rw [xd, eqD_holds, AffScore.eval_lin]; ring_nf

theorem xd_add_holds (F G : AffScore N) (A : ZMod 6) (α : Fin N → Bool) :
    (xd (AffScore.add F G) A).Holds α ↔ 3 * (F.eval α + G.eval α) = 3 * A := by
  rw [xd_holds, AffScore.add, AffScore.eval_lin]; ring_nf

/-- **The row operation** `[3F = 3A] ∨ [3G = 3B] ⊢ [3(F+G) = 3(A+B+1)] ∨ [3G = 3B]`: one
premise, four marks. It is a linear-equivalence identification of two disjuncts. -/
def rowOp (F G : AffScore N) (A B : ZMod 6) (Γ : Line N) : MarkedStep N :=
  ⟨[([xd F A, xd G B], Γ)], [xd (AffScore.add F G) (A + B + 1), xd G B], Γ⟩

theorem rowOp_valid (F G : AffScore N) (A B : ZMod 6) (Γ : Line N) :
    (rowOp F G A B Γ).Valid ∧ (rowOp F G A B Γ).marks = 4 := by
  refine ⟨⟨by simp [rowOp], by simp [rowOp, MarkedStep.marks], ?_, ?_⟩,
    by simp [rowOp, MarkedStep.marks]⟩
  · intro p hp E' hE'
    simp only [rowOp, List.mem_singleton] at hp
    subst hp; exact hE'
  · intro α h
    obtain ⟨E, hE, hEα⟩ := h _ (List.mem_singleton_self _)
    have hor : 3 * F.eval α = 3 * A ∨ 3 * G.eval α = 3 * B := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
      rcases hE with rfl | rfl
      · exact Or.inl ((xd_holds _ _ _).mp hEα)
      · exact Or.inr ((xd_holds _ _ _).mp hEα)
    rcases parity_row_op _ _ _ _ hor with h1 | h2
    · exact ⟨_, List.mem_cons_self .., (xd_add_holds _ _ _ _).mpr h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), (xd_holds _ _ _).mpr h2⟩

/-- Lines with the same disjuncts. -/
def Line.Same (L M : Line N) : Prop := ∀ D, D ∈ L ↔ D ∈ M

/-- A chain of valid single-premise marked steps, each premise matching the previous line up
to repetition and order. -/
def Chain : Line N → List (MarkedStep N) → Line N → Prop
  | L, [], M => Line.Same L M
  | L, s :: ss, M => s.Valid ∧ (∃ p, s.prem = [p] ∧ Line.Same (p.1 ++ p.2) L) ∧
      Chain s.conclLine ss M

theorem Chain.sound : ∀ (ss : List (MarkedStep N)) (L M : Line N), Chain L ss M →
    ∀ α, L.Holds α → M.Holds α
  | [], L, M, h, α, hL => by
    obtain ⟨D, hD, hDα⟩ := hL
    exact ⟨D, (h D).mp hD, hDα⟩
  | s :: ss, L, M, ⟨hs, ⟨p, hp, hpL⟩, hc⟩, α, hL => by
    refine Chain.sound ss _ M hc α (MarkedStep.sound hs α fun L' hL' => ?_)
    simp only [MarkedStep.premLines, hp, List.map_cons, List.map_nil,
      List.mem_singleton] at hL'
    subst hL'
    obtain ⟨D, hD, hDα⟩ := hL
    exact ⟨D, (hpL D).mpr hD, hDα⟩

/-- **One-disjunct identification as a chain.** Adding `j` other parity disjuncts of the
context to one disjunct costs exactly `j` row operations, each with four marks. Hence a
`w`-disjunct identification of one disjunct costs at most `w - 1` marked lines. -/
theorem identification_chain (Γ : Line N) :
    ∀ (gs : List (AffScore N × ZMod 6)) (F : AffScore N) (A : ZMod 6) (L : Line N),
      (∀ q ∈ gs, xd q.1 q.2 ∈ Γ) → Line.Same L (xd F A :: Γ) →
      ∃ ss : List (MarkedStep N), ss.length = gs.length ∧ (∀ s ∈ ss, s.marks = 4) ∧
        Chain L ss (xd (gs.foldl (fun F q => AffScore.add F q.1) F)
          (gs.foldl (fun A q => A + q.2 + 1) A) :: Γ)
  | [], F, A, L, _, hL => ⟨[], rfl, by simp, hL⟩
  | q :: gs, F, A, L, hq, hL => by
    have hqΓ : xd q.1 q.2 ∈ Γ := hq q (List.mem_cons_self ..)
    obtain ⟨ss, hlen, hmarks, hchain⟩ := identification_chain Γ gs (AffScore.add F q.1)
      (A + q.2 + 1) (rowOp F q.1 A q.2 Γ).conclLine
      (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) (by
        intro D
        simp only [rowOp, MarkedStep.conclLine, List.cons_append, List.nil_append,
          List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (h ▸ hqΓ)
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h))
    refine ⟨rowOp F q.1 A q.2 Γ :: ss, by simp [hlen], ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact (rowOp_valid _ _ _ _ _).2
      · exact hmarks s hs
    · refine ⟨(rowOp_valid _ _ _ _ _).1, ⟨_, rfl, ?_⟩, hchain⟩
      intro D
      rw [hL D]
      simp only [List.cons_append, List.nil_append, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (h ▸ hqΓ)
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

/-- **The exact `1/w` transfer.** If each step of a proof in a stronger system is simulated by
at most `w` marked lines, a lower bound `X` on marked lines gives `X / w` lines there. -/
theorem transfer_scaling {X marked s w : ℕ} (hw : 0 < w) (hsim : marked ≤ w * s)
    (hlb : X ≤ marked) : (X : ℝ) / w ≤ s := by
  rw [div_le_iff₀ (by exact_mod_cast hw)]
  have : (X : ℝ) ≤ w * s := by exact_mod_cast hlb.trans hsim
  linarith

end Calculus

/-! ## Part IV · Loop 6: forward-ball hitting and the superquadratic algebra -/

section Loop6

/-- **Name retention along a forward path.** If at most `μ` live names disappear per edge,
a vertex at distance `ℓ` loses at most `μ ℓ` of the center's names. -/
theorem names_lost_along_path {α : Type*} [DecidableEq α] (Nm : ℕ → Finset α) (μ : ℕ)
    (h : ∀ t, (Nm t \ Nm (t + 1)).card ≤ μ) (ℓ : ℕ) : (Nm 0 \ Nm ℓ).card ≤ μ * ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hsub : Nm 0 \ Nm (ℓ + 1) ⊆ (Nm 0 \ Nm ℓ) ∪ (Nm ℓ \ Nm (ℓ + 1)) := by
      intro x hx
      rw [mem_sdiff] at hx
      rw [mem_union, mem_sdiff, mem_sdiff]
      by_cases hxl : x ∈ Nm ℓ
      · exact Or.inr ⟨hxl, hx.2⟩
      · exact Or.inl ⟨hx.1, hxl⟩
    calc (Nm 0 \ Nm (ℓ + 1)).card ≤ (Nm 0 \ Nm ℓ).card + (Nm ℓ \ Nm (ℓ + 1)).card :=
          (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ μ * ℓ + μ := Nat.add_le_add ih (h ℓ)
      _ = μ * (ℓ + 1) := by ring

/-- At radius `⌊B/4096⌋` with at most 256 names lost per edge, every ball vertex keeps at least
half of the names of a wide center (more than `⌊B/8⌋` names). -/
theorem half_retained {α : Type*} [DecidableEq α] (Nm : ℕ → Finset α)
    (h : ∀ t, (Nm t \ Nm (t + 1)).card ≤ 256) (B ℓ : ℕ) (hℓ : ℓ ≤ B / 4096)
    (hwide : B / 8 < (Nm 0).card) : (Nm 0).card ≤ 2 * (Nm 0 ∩ Nm ℓ).card := by
  have h1 := names_lost_along_path Nm 256 h ℓ
  have h2 := card_inter_add_card_sdiff (Nm 0) (Nm ℓ)
  have h3 : 256 * ℓ ≤ 256 * (B / 4096) := Nat.mul_le_mul_left _ hℓ
  omega

/-- **Half-ball pigeonhole.** If every vertex of a ball keeps at least half of the center's
names, one name is retained on at least half of the ball. -/
theorem exists_name_hits_half {V α : Type*} [DecidableEq α] (ball : Finset V)
    (names : Finset α) (live : V → Finset α)
    (hhalf : ∀ v ∈ ball, names.card ≤ 2 * (names ∩ live v).card) (hne : names.Nonempty) :
    ∃ a ∈ names, ball.card ≤ 2 * (ball.filter fun v => a ∈ live v).card := by
  have hdc : ∑ a ∈ names, (ball.filter fun v => a ∈ live v).card =
      ∑ v ∈ ball, (names ∩ live v).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter, filter_mem_eq_inter]
  by_contra hcon
  push Not at hcon
  have hlt : ∑ a ∈ names, 2 * (ball.filter fun v => a ∈ live v).card <
      ∑ _a ∈ names, ball.card := sum_lt_sum_of_nonempty hne hcon
  have hge : ∑ _v ∈ ball, names.card ≤ ∑ v ∈ ball, 2 * (names ∩ live v).card :=
    sum_le_sum hhalf
  rw [← mul_sum, hdc, sum_const, smul_eq_mul] at hlt
  rw [← mul_sum, sum_const, smul_eq_mul] at hge
  nlinarith [mul_comm names.card ball.card]

/-- **Round counting.** If every round removes at least half of the current maximum ball and the
maximum ball size never grows, then after `R` rounds `R · M_R ≤ 2 S₀`. -/
theorem rounds_bound (W M : ℕ → ℕ) (hrem : ∀ t, M t ≤ 2 * (W t - W (t + 1)))
    (hW : ∀ t, W (t + 1) ≤ W t) (hM : ∀ t, M (t + 1) ≤ M t) :
    ∀ R, R * M R + 2 * W R ≤ 2 * W 0 := by
  intro R
  induction R with
  | zero => simp
  | succ R ih =>
    have h1 := hrem R
    have h2 := hW R
    have h3 := hM R
    have h4 : R * M (R + 1) ≤ R * M R := Nat.mul_le_mul_left _ h3
    have h5 : (R + 1) * M (R + 1) = R * M (R + 1) + M (R + 1) := by ring
    omega

/-- The simulated pebbling budget `B/4 + b₀ + B/4 + b₀ + 256` stays below `B`. -/
theorem price_budget (B : ℕ) (hB : 2048 ≤ B) : B / 4 + B / 8 + B / 4 + B / 8 + 256 < B := by
  omega

/-- Query slack of the ball hitting: `⌊B/8⌋` rounds on top of a blocker of length `B/8`. -/
theorem query_slack (B : ℕ) : B / 8 + B / 8 ≤ B / 4 := by omega

/-- Radius loss: `2 · 256 · ⌊B/4096⌋ ≤ ⌊B/8⌋`. -/
theorem radius_loss (B : ℕ) : 2 * (256 * (B / 4096)) ≤ B / 8 := by omega

/-! ### The `1/6` counting algebra: where `f⁶` comes from -/

/-- **One cover.** Each cover step covers at least `a` new vertices and adds at most `V / a`
cuts. With `|W| ≤ b² f`, `V ≤ C₁ b f` and `b ≤ κ₀ a`, the cut set has `|C| ≤ C₁ κ₀² b f²`. -/
theorem cover_count {b f a V Nv steps Cc C₁ κ₀ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hC₁ : 0 ≤ C₁) (hsteps : steps * a ≤ Nv) (hCc : Cc * a ≤ steps * V) (hV0 : 0 ≤ V)
    (hNv : Nv ≤ b ^ 2 * f) (hV : V ≤ C₁ * b * f) (hba : b ≤ κ₀ * a) :
    Cc ≤ C₁ * κ₀ ^ 2 * b * f ^ 2 := by
  have h1 : Cc * a * a ≤ steps * a * V := by nlinarith
  have h2 : steps * a * V ≤ b ^ 2 * f * (C₁ * b * f) := by
    have := mul_le_mul_of_nonneg_right hsteps hV0
    have h' : Nv * V ≤ b ^ 2 * f * (C₁ * b * f) :=
      mul_le_mul hNv hV hV0 (by positivity)
    linarith
  have hb2 : b ^ 2 ≤ (κ₀ * a) ^ 2 := pow_le_pow_left₀ hb hba 2
  have h3 : b ^ 2 * f * (C₁ * b * f) ≤ (κ₀ * a) ^ 2 * (C₁ * b * f ^ 2) := by
    have : b ^ 2 * f * (C₁ * b * f) = b ^ 2 * (C₁ * b * f ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hb2 (by positivity)
  have h4 : Cc * (a * a) ≤ (C₁ * κ₀ ^ 2 * b * f ^ 2) * (a * a) := by nlinarith
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- **Compressed edges.** With `|C| ≤ C κ b f²`, compressed outdegree `O(f k)` and
`k = A f³`, the compressed graph has `m' ≤ C' A b f⁶` edges. -/
theorem compressed_edges {b f Cc m' C₂ A K : ℝ} (hf : 0 ≤ f) (hA : 0 ≤ A) (hC₂ : 0 ≤ C₂)
    (hCc : Cc ≤ K * b * f ^ 2) (hm : m' ≤ Cc * (C₂ * f * (A * f ^ 3))) :
    m' ≤ K * C₂ * A * b * f ^ 6 := by
  have hdeg : 0 ≤ C₂ * f * (A * f ^ 3) := by positivity
  calc m' ≤ Cc * (C₂ * f * (A * f ^ 3)) := hm
    _ ≤ K * b * f ^ 2 * (C₂ * f * (A * f ^ 3)) := mul_le_mul_of_nonneg_right hCc hdeg
    _ = K * C₂ * A * b * f ^ 6 := by ring

/-- **Second cut.** Assigning more than `k = A f³` cover members per radius-`8a` ball costs
`|Y| ≤ (|C| / k)(V / a) = O(b / A)` exceptional vertices. -/
theorem second_cut_count {b f a A Cc V Y K C₁ κ₀ : ℝ} (ha : 0 < a) (hf : 0 < f) (hA : 0 < A)
    (hb : 0 ≤ b) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hV0 : 0 ≤ V)
    (hCc : Cc ≤ K * b * f ^ 2) (hV : V ≤ C₁ * b * f) (hba : b ≤ κ₀ * a)
    (hY : Y * (A * f ^ 3) * a ≤ Cc * V) : Y ≤ K * C₁ * κ₀ * b / A := by
  have h1 : Cc * V ≤ K * b * f ^ 2 * (C₁ * b * f) :=
    mul_le_mul hCc hV hV0 (by positivity)
  have h2 : K * b * f ^ 2 * (C₁ * b * f) ≤ K * b * f ^ 2 * (C₁ * (κ₀ * a) * f) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := mul_le_mul_of_nonneg_left hba hC₁
    nlinarith [mul_le_mul_of_nonneg_right this hf.le]
  have h3 : Y * (A * f ^ 3 * a) ≤ (K * C₁ * κ₀ * b / A) * (A * f ^ 3 * a) := by
    have : (K * C₁ * κ₀ * b / A) * (A * f ^ 3 * a) = K * b * f ^ 2 * (C₁ * (κ₀ * a) * f) := by
      field_simp
    rw [this]
    nlinarith
  exact le_of_mul_le_mul_right h3 (by positivity)

/-! ### Closing the contradiction -/

/-- **The graph price estimate at a single stage, as an explicit hypothesis.** This is the
display of 66S Loop 6 (the `1/6` route: replay facts, cover, second cut, compression and the
Bilardi–De Stefani edge bound) with the `D`-term expanded, at exponent `κ`. -/
def GraphPriceBound (C₀ A κ b ℓ a f p : ℝ) : Prop :=
  p ≤ 2 * a + C₀ * (1 + b * f * (1 + Real.log ℓ) / ℓ + b / A + Real.sqrt (A * b * f ^ κ) +
    A * b * f ^ κ / ℓ)

/-- **The `50S §2 (1)` graph estimate, as an explicit hypothesis** (exponent `21/4`, cut term
`b / A²`). -/
def GraphPriceBound50S (C₀ A b ℓ a f p : ℝ) : Prop :=
  p ≤ 2 * a + C₀ * (1 + b * f * (1 + Real.log ℓ) / ℓ + b / A ^ 2 +
    A * b * f ^ (21 / 4 : ℝ) / ℓ + Real.sqrt (A * b * f ^ (21 / 4 : ℝ)))

theorem GraphPriceBound50S.toGraphPriceBound {C₀ A b ℓ a f p : ℝ} (hC₀ : 0 ≤ C₀)
    (hA : 1 ≤ A) (hb : 0 ≤ b) (h : GraphPriceBound50S C₀ A b ℓ a f p) :
    GraphPriceBound C₀ A (21 / 4) b ℓ a f p := by
  unfold GraphPriceBound50S at h
  unfold GraphPriceBound
  have hA2 : b / A ^ 2 ≤ b / A := by
    apply div_le_div_of_nonneg_left hb (by positivity)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hA2 hC₀]

/-- **The price estimate is below `b/4` once `f ≤ ε ℓ^e` with `κ e = 1`, `e ≤ 1/2`.** All
constants are explicit; `ℓ ≤ θ² b` and `C₀ ≤ b/100` encode `b` large. -/
theorem price_bound_lt {C₀ A ε θ b ℓ f κ e a : ℝ} (hC₀ : 1 ≤ C₀) (hb : 0 < b)
    (hℓ : 1 ≤ ℓ) (hf : 0 ≤ f) (hε : 0 < ε) (he : 0 < e) (he2 : e ≤ 1 / 2) (hκ : κ * e = 1)
    (hκ0 : 0 < κ) (hfε : f ≤ ε * ℓ ^ e) (hθ0 : 0 ≤ θ) (hθ : ℓ ≤ θ ^ 2 * b)
    (ha : 2 * a ≤ b / 100) (h1 : C₀ ≤ b / 100) (hAc : 100 * C₀ ≤ A)
    (hε1 : 300 * C₀ * ε ≤ 1) (hε2 : 100 * C₀ * A * ε ^ κ ≤ 1)
    (hε3 : 100 * C₀ * Real.sqrt (A * ε ^ κ) * θ ≤ 1) :
    2 * a + C₀ * (1 + b * f * (1 + Real.log ℓ) / ℓ + b / A + Real.sqrt (A * b * f ^ κ) +
      A * b * f ^ κ / ℓ) < b / 4 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hA0 : 0 < A := by linarith
  have hsℓ : Real.sqrt ℓ = ℓ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow ℓ
  -- the `D` term
  have hfs : f ≤ ε * Real.sqrt ℓ := by
    rw [hsℓ]
    exact hfε.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hℓ he2) hε.le)
  have hlog : 1 + Real.log ℓ ≤ 3 * Real.sqrt ℓ := by
    have := log_le_two_sqrt hℓ0
    have : 1 ≤ Real.sqrt ℓ := by rw [Real.one_le_sqrt]; exact hℓ
    linarith
  have hD : b * f * (1 + Real.log ℓ) / ℓ ≤ 3 * ε * b := by
    rw [div_le_iff₀ hℓ0]
    have hlog0 : 0 ≤ 1 + Real.log ℓ := by have := Real.log_nonneg hℓ; linarith
    have hss : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt hℓ0.le
    calc b * f * (1 + Real.log ℓ) ≤ b * (ε * Real.sqrt ℓ) * (3 * Real.sqrt ℓ) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hfs hb.le) hlog hlog0
          positivity
      _ = 3 * ε * b * (Real.sqrt ℓ * Real.sqrt ℓ) := by ring
      _ = 3 * ε * b * ℓ := by rw [hss]
  -- the power terms
  have hfκ : f ^ κ ≤ ε ^ κ * ℓ := by
    calc f ^ κ ≤ (ε * ℓ ^ e) ^ κ := Real.rpow_le_rpow hf hfε hκ0.le
      _ = ε ^ κ * ℓ := by
          rw [Real.mul_rpow hε.le (by positivity), ← Real.rpow_mul hℓ0.le, mul_comm e κ, hκ,
            Real.rpow_one]
  have hεκ : 0 ≤ ε ^ κ := by positivity
  have hT5 : A * b * f ^ κ / ℓ ≤ A * ε ^ κ * b := by
    rw [div_le_iff₀ hℓ0]
    have := mul_le_mul_of_nonneg_left hfκ (by positivity : (0 : ℝ) ≤ A * b)
    linarith
  have hT4 : Real.sqrt (A * b * f ^ κ) ≤ Real.sqrt (A * ε ^ κ) * θ * b := by
    have hin : A * b * f ^ κ ≤ (A * ε ^ κ) * (θ * b) ^ 2 := by
      have h' := mul_le_mul_of_nonneg_left hfκ (by positivity : (0 : ℝ) ≤ A * b)
      have h'' : A * b * (ε ^ κ * ℓ) ≤ A * b * (ε ^ κ * (θ ^ 2 * b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hεκ) (by positivity)
      nlinarith
    calc Real.sqrt (A * b * f ^ κ) ≤ Real.sqrt ((A * ε ^ κ) * (θ * b) ^ 2) :=
          Real.sqrt_le_sqrt hin
      _ = Real.sqrt (A * ε ^ κ) * θ * b := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  have hT3 : C₀ * (b / A) ≤ b / 100 := by
    rw [mul_div_assoc', div_le_div_iff₀ hA0 (by norm_num)]
    nlinarith
  have hS : 0 ≤ Real.sqrt (A * ε ^ κ) := Real.sqrt_nonneg _
  have e1 : C₀ * (3 * ε * b) ≤ b / 100 := by nlinarith
  have e2 : C₀ * (A * ε ^ κ * b) ≤ b / 100 := by nlinarith
  have e3 : C₀ * (Real.sqrt (A * ε ^ κ) * θ * b) ≤ b / 100 := by nlinarith
  have hC0 : 0 ≤ C₀ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hD hC0, mul_le_mul_of_nonneg_left hT4 hC0,
    mul_le_mul_of_nonneg_left hT5 hC0]

/-- **Loop 6 size bound (abstract form).** The price lower bound `p > b/4` (from transport,
extension, restriction and sound joint readings) and a graph price estimate at exponent `κ`
force the visited wide graph to have more than `ε ℓ^e b²` vertices, where `f = max 1 (S₀/b²)`. -/
theorem wide_graph_large {S₀ C₀ A ε θ b ℓ κ e a p : ℝ} (hC₀ : 1 ≤ C₀) (hb : 0 < b)
    (hℓ : 1 ≤ ℓ) (hε : 0 < ε) (he : 0 < e) (he2 : e ≤ 1 / 2) (hκ : κ * e = 1) (hκ0 : 0 < κ)
    (hθ0 : 0 ≤ θ) (hθ : ℓ ≤ θ ^ 2 * b) (ha : 2 * a ≤ b / 100) (h1 : C₀ ≤ b / 100)
    (hAc : 100 * C₀ ≤ A) (hε1 : 300 * C₀ * ε ≤ 1) (hε2 : 100 * C₀ * A * ε ^ κ ≤ 1)
    (hε3 : 100 * C₀ * Real.sqrt (A * ε ^ κ) * θ ≤ 1) (hone : 1 ≤ ε * ℓ ^ e)
    (hprice : b / 4 < p) (hgraph : GraphPriceBound C₀ A κ b ℓ a (max 1 (S₀ / b ^ 2)) p) :
    ε * ℓ ^ e * b ^ 2 < S₀ := by
  by_contra hcon
  push Not at hcon
  have hb2 : 0 < b ^ 2 := by positivity
  have hfle : max 1 (S₀ / b ^ 2) ≤ ε * ℓ ^ e :=
    max_le hone (by rw [div_le_iff₀ hb2]; linarith)
  have hlt := price_bound_lt hC₀ hb hℓ (le_trans zero_le_one (le_max_left _ _)) hε he he2 hκ
    hκ0 hfle hθ0 hθ ha h1 hAc hε1 hε2 hε3
  exact absurd (lt_of_lt_of_le hprice (hgraph.trans hlt.le)) (lt_irrefl _)

/-- **Self-contained `Ω(B² (log B)^{1/6})`** (66S Loop 6, the shorter graph argument). -/
theorem wide_graph_one_sixth {S₀ C₀ A ε θ b ℓ a p : ℝ} (hC₀ : 1 ≤ C₀) (hb : 0 < b)
    (hℓ : 1 ≤ ℓ) (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : ℓ ≤ θ ^ 2 * b) (ha : 2 * a ≤ b / 100)
    (h1 : C₀ ≤ b / 100) (hAc : 100 * C₀ ≤ A) (hε1 : 300 * C₀ * ε ≤ 1)
    (hε2 : 100 * C₀ * A * ε ^ (6 : ℝ) ≤ 1)
    (hε3 : 100 * C₀ * Real.sqrt (A * ε ^ (6 : ℝ)) * θ ≤ 1) (hone : 1 ≤ ε * ℓ ^ (1 / 6 : ℝ))
    (hprice : b / 4 < p)
    (hgraph : GraphPriceBound C₀ A 6 b ℓ a (max 1 (S₀ / b ^ 2)) p) :
    ε * ℓ ^ (1 / 6 : ℝ) * b ^ 2 < S₀ :=
  wide_graph_large hC₀ hb hℓ hε (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ0 hθ
    ha h1 hAc hε1 hε2 hε3 hone hprice hgraph

/-- **The conditional `50S` bridge: `Ω(B² (log B)^{4/21})`.** -/
theorem wide_graph_four_21 {S₀ C₀ A ε θ b ℓ a p : ℝ} (hC₀ : 1 ≤ C₀) (hb : 0 < b)
    (hℓ : 1 ≤ ℓ) (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : ℓ ≤ θ ^ 2 * b) (ha : 2 * a ≤ b / 100)
    (h1 : C₀ ≤ b / 100) (hAc : 100 * C₀ ≤ A) (hε1 : 300 * C₀ * ε ≤ 1)
    (hε2 : 100 * C₀ * A * ε ^ (21 / 4 : ℝ) ≤ 1)
    (hε3 : 100 * C₀ * Real.sqrt (A * ε ^ (21 / 4 : ℝ)) * θ ≤ 1)
    (hone : 1 ≤ ε * ℓ ^ (4 / 21 : ℝ)) (hprice : b / 4 < p)
    (hgraph : GraphPriceBound50S C₀ A b ℓ a (max 1 (S₀ / b ^ 2)) p) :
    ε * ℓ ^ (4 / 21 : ℝ) * b ^ 2 < S₀ :=
  wide_graph_large hC₀ hb hℓ hε (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ0 hθ
    ha h1 hAc hε1 hε2 hε3 hone hprice
    (hgraph.toGraphPriceBound (by linarith) (by linarith) hb.le)

/-- **Ceiling of the price method (Round 68).** Whatever the exponent `κ`, the
`D`-term `b f (1 + log ℓ) / ℓ` alone reaches `b/4` once `f ≥ ℓ / (4 C₀ (1 + log ℓ))`, so no
graph price bound of this shape can contradict `p > b/4` beyond `f ≍ ℓ / log ℓ`. With
`ℓ = Θ(log n)` and `b = Θ(n)`, this route stops at `n² log n / log log n`. -/
theorem price_method_ceiling {C₀ A κ b ℓ a f : ℝ} (hC₀ : 0 ≤ C₀) (hA : 0 < A) (hb : 0 ≤ b)
    (hℓ : 0 < ℓ) (ha : 0 ≤ a) (hf : 0 ≤ f) (hceil : ℓ ≤ 4 * C₀ * f * (1 + Real.log ℓ)) :
    b / 4 ≤ 2 * a + C₀ * (1 + b * f * (1 + Real.log ℓ) / ℓ + b / A +
      Real.sqrt (A * b * f ^ κ) + A * b * f ^ κ / ℓ) := by
  have hfκ : 0 ≤ f ^ κ := Real.rpow_nonneg hf κ
  have hD : b / 4 ≤ C₀ * (b * f * (1 + Real.log ℓ) / ℓ) := by
    have e : C₀ * (b * f * (1 + Real.log ℓ) / ℓ) = b * (C₀ * f * (1 + Real.log ℓ)) / ℓ := by
      ring
    rw [e, le_div_iff₀ hℓ]
    nlinarith [mul_le_mul_of_nonneg_left hceil hb]
  have hrest : 0 ≤ C₀ * (1 + b / A + Real.sqrt (A * b * f ^ κ) + A * b * f ^ κ / ℓ) :=
    mul_nonneg hC₀ (by
      have : 0 ≤ b / A := div_nonneg hb hA.le
      have : 0 ≤ A * b * f ^ κ / ℓ := div_nonneg (mul_nonneg (mul_nonneg hA.le hb) hfκ) hℓ.le
      have : 0 ≤ Real.sqrt (A * b * f ^ κ) := Real.sqrt_nonneg _
      linarith)
  have e2 : C₀ * (1 + b * f * (1 + Real.log ℓ) / ℓ + b / A +
      Real.sqrt (A * b * f ^ κ) + A * b * f ^ κ / ℓ) =
      C₀ * (b * f * (1 + Real.log ℓ) / ℓ) +
        C₀ * (1 + b / A + Real.sqrt (A * b * f ^ κ) + A * b * f ^ κ / ℓ) := by ring
  rw [e2]
  linarith

end Loop6

/-! ## Part V · Loop 5: the 65X PORT, a signed lower bound on dependent responses -/

section Loop5

variable {Ω : Type*} [DecidableEq Ω] (μ : Ω → ℚ)

/-- Mass of a finite event. -/
def mass (X : Finset Ω) : ℚ := ∑ ω ∈ X, μ ω

/-- Avoidance mass of the **positive intersection** `F` with carried event `U` and list `L`:
`Pr(F ∖ U ∖ ⋃ L)`. -/
def avoid (U F : Finset Ω) (L : List (Finset Ω)) : ℚ :=
  mass μ (F.filter fun ω => ω ∉ U ∧ ∀ E ∈ L, ω ∉ E)

/-- Sum over the children of a node. Lists are stored latest first, so the child of `E` in
`E :: L` is the positive intersection `F ∩ E` retaining only the earlier list `L`. -/
def childSum (g : Finset Ω → List (Finset Ω) → ℚ) (F : Finset Ω) : List (Finset Ω) → ℚ
  | [] => 0
  | E :: L => g (F ∩ E) L + childSum g F L

/-- The truncated signed expansion `D_H`. -/
def expD (U : Finset Ω) : ℕ → Finset Ω → List (Finset Ω) → ℚ
  | 0, _, _ => 0
  | H + 1, F, L => mass μ (F \ U) - childSum (expD U H) F L

/-- The depth-`H` frontier mass `b_H = Σ_{|v| = H} Pr(F_v)`, with multiplicities. -/
def frontier : ℕ → Finset Ω → List (Finset Ω) → ℚ
  | 0, F, _ => mass μ F
  | H + 1, F, L => childSum (frontier H) F L

variable {μ}

omit [DecidableEq Ω] in
theorem mass_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (X : Finset Ω) : 0 ≤ mass μ X :=
  sum_nonneg fun ω _ => hμ ω

omit [DecidableEq Ω] in
theorem mass_mono (hμ : ∀ ω, 0 ≤ μ ω) {X Y : Finset Ω} (h : X ⊆ Y) : mass μ X ≤ mass μ Y :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hμ ω

theorem childSum_sub_smul (c : ℚ) (g h : Finset Ω → List (Finset Ω) → ℚ) (F : Finset Ω) :
    ∀ L, childSum (fun G L' => c * (g G L' - h G L')) F L =
      c * (childSum g F L - childSum h F L)
  | [] => by simp [childSum]
  | E :: L => by
    simp only [childSum]
    rw [childSum_sub_smul c g h F L]
    ring

theorem childSum_bounds (g h : Finset Ω → List (Finset Ω) → ℚ) (F : Finset Ω)
    (hg : ∀ G L', 0 ≤ g G L' ∧ g G L' ≤ h G L') :
    ∀ L, 0 ≤ childSum g F L ∧ childSum g F L ≤ childSum h F L
  | [] => by simp [childSum]
  | E :: L => by
    simp only [childSum]
    have := childSum_bounds g h F hg L
    have := hg (F ∩ E) L
    constructor <;> linarith

/-- **The first-hit identity (9)**, one step: `Pr(F, avoid E :: L) = Pr(F, avoid L) -
Pr(F ∩ E, avoid L)`. -/
theorem avoid_cons (U F E : Finset Ω) (L : List (Finset Ω)) :
    avoid μ U F (E :: L) = avoid μ U F L - avoid μ U (F ∩ E) L := by
  unfold avoid mass
  rw [eq_sub_iff_add_eq,
    ← sum_filter_add_sum_filter_not (F.filter fun ω => ω ∉ U ∧ ∀ E ∈ L, ω ∉ E) (· ∈ E)]
  rw [add_comm]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_inter]
    tauto
  · refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, List.mem_cons, forall_eq_or_imp]
    tauto

/-- **The first-hit identity (9)** in unrolled form: charge each point to its first hit. -/
theorem avoid_eq (U F : Finset Ω) :
    ∀ L, avoid μ U F L = mass μ (F \ U) - childSum (avoid μ U) F L
  | [] => by
    simp only [avoid, childSum, List.not_mem_nil, sub_zero]
    congr 1
    ext ω; simp [mem_sdiff]
  | E :: L => by
    rw [avoid_cons, avoid_eq U F L]
    simp only [childSum]
    ring

theorem avoid_nonneg (hμ : ∀ ω, 0 ≤ μ ω) (U F : Finset Ω) (L : List (Finset Ω)) :
    0 ≤ avoid μ U F L := mass_nonneg hμ _

theorem avoid_le_mass (hμ : ∀ ω, 0 ≤ μ ω) (U F : Finset Ω) (L : List (Finset Ω)) :
    avoid μ U F L ≤ mass μ F := mass_mono hμ (filter_subset _ _)

/-- **The signed bracket.** For every depth `H`, the avoidance mass equals
`D_H + (-1)^H r` with `0 ≤ r ≤ b_H`. -/
theorem bracket (hμ : ∀ ω, 0 ≤ μ ω) (U : Finset Ω) :
    ∀ H F L, 0 ≤ (-1) ^ H * (avoid μ U F L - expD μ U H F L) ∧
      (-1) ^ H * (avoid μ U F L - expD μ U H F L) ≤ frontier μ H F L
  | 0, F, L => by
    simp only [pow_zero, one_mul, expD, sub_zero, frontier]
    exact ⟨avoid_nonneg hμ U F L, avoid_le_mass hμ U F L⟩
  | H + 1, F, L => by
    have hrew : (-1 : ℚ) ^ (H + 1) * (avoid μ U F L - expD μ U (H + 1) F L) =
        childSum (fun G L' => (-1) ^ H * (avoid μ U G L' - expD μ U H G L')) F L := by
      rw [childSum_sub_smul, avoid_eq U F L]
      simp only [expD]
      ring
    rw [hrew]
    exact childSum_bounds _ _ F (fun G L' => bracket hμ U H G L') L

/-- **One-sided form behind (10).** `Pr(avoid) ≤ D_H + 1_{H even} b_H`. -/
theorem avoid_le_expansion (hμ : ∀ ω, 0 ≤ μ ω) (U F : Finset Ω) (L : List (Finset Ω))
    (H : ℕ) : avoid μ U F L ≤ expD μ U H F L + if Even H then frontier μ H F L else 0 := by
  obtain ⟨h0, h1⟩ := bracket hμ U H F L
  by_cases hH : Even H
  · rw [hH.neg_one_pow, one_mul] at h0 h1
    rw [ite_eq_left hH]; linarith
  · rw [(Nat.not_even_iff_odd.mp hH).neg_one_pow] at h0
    rw [ite_eq_right hH]; linarith

/-- **The guard charge in (10).** The certified mass of the cut events inside a guard of mass
`m = Pr(F)` is at least `[m - D_H - 1_{H even} b_H]_+`. -/
theorem guard_charge (hμ : ∀ ω, 0 ≤ μ ω) (F : Finset Ω) (L : List (Finset Ω)) (H : ℕ) :
    max 0 (mass μ F - expD μ ∅ H F L - if Even H then frontier μ H F L else 0) ≤
      mass μ F - avoid μ ∅ F L := by
  have h1 := avoid_le_expansion hμ ∅ F L H
  have h2 := avoid_le_mass hμ ∅ F L
  exact max_le (by linarith) (by linarith)

/-- **Inequality (10).** If at each stage `i` the next-action mass `p_i(J)` with no completion
to `J` dominates the guard-weighted certified cut masses, the signed charges summed over all
stages and guards are at most `Σ_i p_i(J)`. -/
theorem stage_sum_le {I G : Type*} (stages : Finset I) (guards : I → Finset G)
    (w lower cut : I → G → ℚ) (p : I → ℚ) (hw : ∀ i g, 0 ≤ w i g)
    (hlc : ∀ i g, lower i g ≤ cut i g) (hp : ∀ i ∈ stages, ∑ g ∈ guards i, w i g * cut i g ≤ p i) :
    ∑ i ∈ stages, ∑ g ∈ guards i, w i g * lower i g ≤ ∑ i ∈ stages, p i :=
  sum_le_sum fun i hi => (sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (hlc i g) (hw i g)).trans (hp i hi)

/-- Duplicates in the list are absorbed exactly. -/
theorem avoid_dup (U F E : Finset Ω) (L : List (Finset Ω)) (hE : E ∈ L) :
    avoid μ U F (E :: L) = avoid μ U F L := by
  unfold avoid
  congr 1
  ext ω
  simp only [mem_filter, List.mem_cons, forall_eq_or_imp]
  constructor
  · rintro ⟨h1, h2, _, h4⟩; exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩; exact ⟨h1, h2, h4 E hE, h4⟩

/-- An event containing the positive intersection is absorbed: the cell avoids nothing. -/
theorem avoid_absorbed (U F E : Finset Ω) (L : List (Finset Ω)) (hE : E ∈ L) (hF : F ⊆ E) :
    avoid μ U F L = 0 := by
  unfold avoid mass
  rw [sum_eq_zero]
  intro ω hω
  rw [mem_filter] at hω
  exact absurd (hF hω.1) (hω.2.2 E hE)

/-! ### Hazards along the simultaneous path -/

/-- `(1 - p) e^p ≤ 1`: the supermartingale factor. -/
theorem hazard_factor (p : ℝ) : (1 - p) * Real.exp p ≤ 1 := by
  have h := Real.add_one_le_exp (-p)
  have hp := Real.exp_pos p
  calc (1 - p) * Real.exp p ≤ Real.exp (-p) * Real.exp p := by
        apply mul_le_mul_of_nonneg_right _ hp.le; linarith
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Survival bounds the summed hazards: if `∏(1 - p_i) ≥ q > 0` then `Σ p_i ≤ log (1/q)`. -/
theorem hazard_sum_le {κ : Type*} (s : Finset κ) (p : κ → ℝ) (hp : ∀ i ∈ s, p i ≤ 1)
    {q : ℝ} (hq : 0 < q) (hsurv : q ≤ ∏ i ∈ s, (1 - p i)) :
    ∑ i ∈ s, p i ≤ Real.log (1 / q) := by
  have hprod : ∏ i ∈ s, (1 - p i) ≤ Real.exp (-∑ i ∈ s, p i) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun i hi => by linarith [hp i hi]) fun i _ => ?_
    have := Real.add_one_le_exp (-p i); linarith
  have h1 : q ≤ Real.exp (-∑ i ∈ s, p i) := hsurv.trans hprod
  have h2 : Real.log q ≤ -∑ i ∈ s, p i := by
    rw [← Real.log_exp (-∑ i ∈ s, p i)]; exact Real.log_le_log hq h1
  rw [one_div, Real.log_inv]; linarith

/-! ### The dependent test of Loop 5 -/

/-- The uniform law on two fair bits. -/
def fair2 : ZMod 2 × ZMod 2 → ℚ := fun _ => 1 / 4

/-- `[x = 1]`. -/
def evX : Finset (ZMod 2 × ZMod 2) := univ.filter fun ω => ω.1 = 1

/-- `[y = 1]`. -/
def evY : Finset (ZMod 2 × ZMod 2) := univ.filter fun ω => ω.2 = 1

/-- `[x + y = 1]`. -/
def evXY : Finset (ZMod 2 × ZMod 2) := univ.filter fun ω => ω.1 + ω.2 = 1

/-- **Dependent test, first guard.** Cut indicators `x, y, x + y, x` (stored latest first). The
duplicate is absorbed, the three distinct events have pairwise intersections `1/4` and empty
triple intersection; at depth three the expansion is exact and certifies `3/4`. -/
theorem dependent_test_first_guard :
    mass fair2 univ - avoid fair2 ∅ univ [evX, evXY, evY, evX] = 3 / 4 ∧
    avoid fair2 ∅ univ [evX, evXY, evY, evX] = avoid fair2 ∅ univ [evXY, evY, evX] ∧
    expD fair2 ∅ 3 univ [evXY, evY, evX] = 1 / 4 ∧ frontier fair2 3 univ [evXY, evY, evX] = 0 ∧
    mass fair2 univ - expD fair2 ∅ 3 univ [evXY, evY, evX] = 3 / 4 := by
  refine ⟨?_, avoid_dup _ _ _ _ (by simp), ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Dependent test, second guard.** Indicators `x, x, 0, x` certify exactly `1/2`. -/
theorem dependent_test_second_guard :
    mass fair2 univ - avoid fair2 ∅ univ [evX, ∅, evX, evX] = 1 / 2 := by
  decide +kernel

/-- At guard masses `1/2, 1/4` with the remaining quarter inert, (10) charges `1/2` per stage. -/
theorem dependent_test_charge : (1 / 2 : ℚ) * (3 / 4) + (1 / 4) * (1 / 2) = 1 / 2 := by
  norm_num

end Loop5

/-! ## Supplements: prime components, the packing attack, and the Loop 4 exponents -/

section Supplements

/-- A mod-six residue is determined by its two prime components (CRT), so an affine reading
"returns the entire residue mod six, or a single prime component" without loss. -/
theorem zmod6_crt : ∀ x y : ZMod 6,
    x = y ↔ ((x.val : ZMod 2) = (y.val : ZMod 2) ∧ (x.val : ZMod 3) = (y.val : ZMod 3)) := by
  decide

/-- The seven ternary columns of the Loop 2 attack: multiplicities `2, 1, 2, 2` on the four
projective directions of `𝔽₃²`. -/
def packingCols : List (ZMod 3 × ZMod 3) := [(1, 0), (1, 0), (0, 1), (1, 1), (1, 1), (1, 2), (1, 2)]

/-- **Singleton tests do not imply four bases (Loop 2 attack).** Every one-dimensional dual
test detects at least five of the seven columns, but the whole dual space detects only seven,
below the required eight; four label-disjoint bases need eight columns. -/
theorem packing_union_needed :
    (∀ φ : ZMod 3 × ZMod 3, φ ≠ 0 →
      5 ≤ (packingCols.filter fun v => φ.1 * v.1 + φ.2 * v.2 ≠ 0).length) ∧
    packingCols.length < 4 * 2 := by
  decide

/-- The Loop 4 recursion `g_j = 2^j - 1` satisfies `g_{j+1} = 2 g_j + 1`. -/
theorem loop4_g_rec (j : ℕ) : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_succ]; omega

/-- **Stage payments are balanced (Loop 4).** With `J_j = X₀^{g_j (s-1)}`, the exponent of
`X₀^{s-1} J_{j-1}² / J_j` vanishes because `g_j = 2 g_{j-1} + 1`. -/
theorem loop4_stage_exponent (s gj gj1 : ℝ) (hg : gj = 2 * gj1 + 1) :
    (s - 1) + 2 * (gj1 * (s - 1)) - gj * (s - 1) = 0 := by
  rw [hg]; ring

/-- **The walk closes (Loop 4).** With `(1 + g_m + g_{m-1})(s-1) = 1` the walk cost
`D_F L² J_m J_{m-1} / B` has `X₀`-exponent exactly one. -/
theorem loop4_walk_exponent (s gm gm1 : ℝ) (hs : (1 + gm + gm1) * (s - 1) = 1) :
    (s - 1) + gm * (s - 1) + gm1 * (s - 1) = 1 := by
  linarith [hs]

/-- At depth three (`m = 1`, `g₁ = 1`, `g₀ = 0`) the exponent is `s = 3/2`, so the pure bound
`n (n / L²)^{s-1}` is `n^{3/2} / L`. -/
theorem loop4_depth_three {n L : ℝ} (hn : 0 < n) (hL : 0 < L) :
    (1 + 1 + 0) * ((3 / 2 : ℝ) - 1) = 1 ∧
      n * (n / L ^ 2) ^ ((3 / 2 : ℝ) - 1) = n ^ (3 / 2 : ℝ) / L := by
  refine ⟨by norm_num, ?_⟩
  have h1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [h1, Real.div_rpow hn.le (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hL.le]
  have h2 : n ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [h2]; ring

end Supplements

end RhoFloor.Frontier.Round67L.Lane66S
