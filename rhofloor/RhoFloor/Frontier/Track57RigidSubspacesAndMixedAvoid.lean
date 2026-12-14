module

public import RhoFloor.Frontier.Track57PolyRankWeilAndKernelWalls
public import RhoFloor.Frontier.Track57SubquadWhiteBoxAvoid
public import RhoFloor.Frontier.Track50CodeRigidity

@[expose] public section

namespace RhoFloor.Track57
open AlmanSuperlogRigidityFloor RangeAvoidanceDeepFloor ExplicitRigidityFloor
open BeamAvoidFloor Finset Module
open scoped Matrix Polynomial
noncomputable section

variable {p D B M k n d r s : ℕ}

section Shift
variable [Fact p.Prime]

def shiftFactor (p : ℕ) [Fact p.Prime] {D : ℕ} (q : Fin (p-D) × Fin D) :
    Polynomial (ZMod p) := Polynomial.X + Polynomial.C (↑(q.1.val + q.2.val) : ZMod p)

def shifted (p : ℕ) [Fact p.Prime] {D : ℕ} (C : Finset (Fin D)) :
    Matrix (ZMod p) (Fin (p-D)) Bit :=
  Matrix.of fun x y => ∑ a ∈ C, legendreHankelF2 p x ↑(y.val + a.val)

def shiftMap (p D : ℕ) [Fact p.Prime] :
    Word (Fin D) →ₗ[Bit] Matrix (ZMod p) (Fin (p-D)) Bit :=
  linearOfAdd (fun c => Matrix.of fun x y =>
    ∑ a, c a * legendreHankelF2 p x ↑(y.val + a.val)) (by
      intro c e; ext; simp [add_mul, sum_add_distrib])

theorem shiftMap_support (c : Word (Fin D)) :
    shiftMap p D c = shifted p (univ.filter fun a => c a ≠ 0) := by
  ext x y
  change ∑ a, c a * legendreHankelF2 p x ↑(y.val + a.val) =
    ∑ a ∈ univ.filter (fun a => c a ≠ 0), legendreHankelF2 p x ↑(y.val + a.val)
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rcases bit_cases (c a) with h|h <;> simp [h]

/-- Only one irreducible factor needs to occur exactly once. -/
private theorem unique_factor {K : Type*} [Field K] {α : Type*} [DecidableEq α]
    (P : α → Polynomial K) (hmonic : ∀ y, (P y).Monic) (hirred : ∀ y, Irreducible (P y))
    {S : Finset α} (y₀ : α) (hy₀ : y₀ ∈ S)
    (hinj : ∀ y ∈ S, P y₀ = P y → y₀ = y) :
    ¬ IsSquare (∏ y ∈ S, P y) := by
  rintro ⟨g, hg⟩
  have hsplit : ∏ y ∈ S, P y = P y₀ * ∏ y ∈ S.erase y₀, P y :=
    (Finset.mul_prod_erase S P hy₀).symm
  have hprime : Prime (P y₀) := (hirred y₀).prime
  have hdvd_gg : P y₀ ∣ g * g := ⟨∏ y ∈ S.erase y₀, P y, hg.symm.trans hsplit⟩
  have hdvd_g : P y₀ ∣ g := (hprime.dvd_mul.mp hdvd_gg).elim id id
  obtain ⟨h, rfl⟩ := hdvd_g
  have hcancel : ∏ y ∈ S.erase y₀, P y = P y₀ * (h * h) := by
    have hmul : P y₀ * ∏ y ∈ S.erase y₀, P y = P y₀ * (P y₀ * (h * h)) := by
      calc P y₀ * ∏ y ∈ S.erase y₀, P y = ∏ y ∈ S, P y := hsplit.symm
        _ = (P y₀ * h) * (P y₀ * h) := hg
        _ = P y₀ * (P y₀ * (h * h)) := by ring
    exact mul_left_cancel₀ (hirred y₀).ne_zero hmul
  have hdvd_rest : P y₀ ∣ ∏ y ∈ S.erase y₀, P y := ⟨h * h, hcancel⟩
  obtain ⟨y₁, hy₁, hdvd₁⟩ := (prime_dvd_finset_prod_iff hprime (S.erase y₀) P).mp hdvd_rest
  have hassoc : Associated (P y₀) (P y₁) := by
    obtain ⟨c, hc⟩ := hdvd₁
    rcases (hirred y₁).isUnit_or_isUnit hc with h | h
    · exact absurd h (hirred y₀).not_isUnit
    · exact ⟨h.unit, hc.symm⟩
  have heq : P y₀ = P y₁ := Polynomial.eq_of_monic_of_associated (hmonic y₀) (hmonic y₁) hassoc
  exact (Finset.mem_erase.mp hy₁).1 (hinj y₁ (mem_of_mem_erase hy₁) heq).symm

theorem nonWrapShiftedLegendre_not_isSquare {C : Finset (Fin D)} (hc : C.Nonempty)
    {T : Finset (Fin (p-D))} (ht : T.Nonempty) :
    ¬ IsSquare (∏ q ∈ T ×ˢ C, shiftFactor p q) := by
  have mon (q : Fin (p-D) × Fin D) : (shiftFactor p q).Monic := Polynomial.monic_X_add_C _
  have irr (q : Fin (p-D) × Fin D) : Irreducible (shiftFactor p q) :=
    Polynomial.irreducible_of_degree_eq_one (by
      rw [Polynomial.degree_eq_natDegree (mon q).ne_zero]
      unfold shiftFactor; rw [Polynomial.natDegree_X_add_C]; rfl)
  apply unique_factor _ mon irr (T.max' ht,C.max' hc)
    (mem_product.mpr ⟨max'_mem T ht,max'_mem C hc⟩)
  rintro ⟨y,a⟩ hq he
  have h1 := T.le_max' y (mem_product.mp hq).1
  have h2 := C.le_max' a (mem_product.mp hq).2
  have h : ((↑((T.max' ht).val + (C.max' hc).val) : ZMod p)) = ↑(y.val + a.val) := by
    simpa [shiftFactor] using congrArg (fun f : Polynomial (ZMod p) => f.coeff 0) he
  have hh := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hh
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- The usual root correction for binary signs, on the full product of shift
and column indices. Repetition of the other factors is harmless. -/
theorem shiftedWeilSubspace_all_nonzero_overlap_le (hp3 : 3 ≤ p)
    {C : Finset (Fin D)} (hc : C.Nonempty) (hsmall : (2*D*k)^2 ≤ p)
    {S₁ S₂ : Finset (Fin (p-D))} (hS₁ : S₁.card = k) (hS₂ : S₂.card = k) (hne : S₁ ≠ S₂) :
    ‖cInner (encF2 (shifted p C *ᵥ subsetVec S₁)) (encF2 (shifted p C *ᵥ subsetVec S₂))‖ ≤
      ((2*D*k : ℕ) : ℝ) / Real.sqrt p := by
  set T : Finset (Fin (p-D)) := symmDiff S₁ S₂
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hne (symmDiff_eq_bot.mp h)
  have hT_card : T.card ≤ 2 * k := by
    dsimp only [T]
    rw [Finset.symmDiff_def]
    calc ((S₁ \ S₂) ∪ (S₂ \ S₁)).card
        ≤ (S₁ \ S₂).card + (S₂ \ S₁).card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₂.card :=
          Nat.add_le_add (Finset.card_le_card Finset.sdiff_subset)
            (Finset.card_le_card Finset.sdiff_subset)
      _ = 2 * k := by omega
  let P := shiftFactor p (D := D)
  let U := T ×ˢ C
  let f := ∏ q ∈ U, P q
  have hf_monic : f.Monic := Polynomial.monic_prod_of_monic U P (fun _ _ => Polynomial.monic_X_add_C _)
  have hf_ne := hf_monic.ne_zero
  have hf_nsq : ¬ IsSquare f := nonWrapShiftedLegendre_not_isSquare hc hT_ne
  have hf_deg : f.natDegree = T.card * C.card := by
    rw [Polynomial.natDegree_prod_of_monic U P (fun _ _ => Polynomial.monic_X_add_C _)]
    simp only [P, U, shiftFactor, Polynomial.natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, card_product]
  have hf_deg_pos : 1 ≤ f.natDegree := by
    rw [hf_deg]; exact Nat.mul_pos hT_ne.card_pos hc.card_pos
  have hf_deg_le : f.natDegree ≤ 2 * D * k := by
    rw [hf_deg, mul_right_comm]
    exact Nat.mul_le_mul hT_card (by simpa using card_le_univ C)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  -- Rewrite inner product and compare term-by-term with `quadraticChar (f.eval x)`
  rw [cInner_encF2, ZMod.card, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp_pos]
  let g : ZMod p → ℝ := fun x =>
    ∏ y ∈ U, zmod2SignR (polyLegendreMatrix p P x y)
  have hsum_eq : ∑ x : ZMod p, zmod2SignR ((shifted p C *ᵥ subsetVec S₁) x +
      (shifted p C *ᵥ subsetVec S₂) x) = ∑ x : ZMod p, g x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mulVec_subsetVec, mulVec_subsetVec, sum_subset_add_zmod2, zmod2SignR_sum]
    unfold g U
    rw [prod_product]
    refine prod_congr rfl fun y _ => ?_
    change zmod2SignR (∑ a ∈ C, legendreHankelF2 p x ↑(y.val + a.val)) = _
    rw [zmod2SignR_sum]
    rfl
  rw [hsum_eq]
  let h : ZMod p → ℝ := fun x => (quadraticChar (ZMod p) (f.eval x) : ℝ)
  have hdiff_le : |∑ x : ZMod p, (g x - h x)| ≤ (f.natDegree : ℝ) := by
    have hzero : ∀ x : ZMod p, f.eval x ≠ 0 → g x - h x = 0 := fun x hx => by
      dsimp only [g, h]
      change (∏ q ∈ U, P q).eval x ≠ 0 at hx
      rw [Polynomial.eval_prod] at hx
      have hne_all : ∀ y ∈ U, (P y).eval x ≠ 0 := fun y hy h0 =>
        hx (Finset.prod_eq_zero hy h0)
      have h1 : ∏ y ∈ U, zmod2SignR (polyLegendreMatrix p P x y) =
          ∏ y ∈ U, (quadraticChar (ZMod p) ((P y).eval x) : ℝ) :=
        Finset.prod_congr rfl fun y hy => zmod2SignR_polyLegendreMatrix_eq_char P x y (hne_all y hy)
      unfold f
      rw [h1, Polynomial.eval_prod, map_prod, Int.cast_prod, sub_self]
    have hroot : ∀ x : ZMod p, f.eval x = 0 → |g x - h x| ≤ 1 := fun x hx => by
      dsimp only [g, h]
      rw [hx, MulChar.map_zero, Int.cast_zero, sub_zero, Finset.abs_prod]
      simp_rw [abs_zmod2SignR, Finset.prod_const_one]; exact le_refl 1
    let R := Finset.univ.filter (fun x : ZMod p => f.eval x = 0)
    have hR_card : R.card ≤ f.natDegree := by
      have hsub : R ⊆ f.roots.toFinset := fun x hx => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
        exact (Finset.mem_filter.mp hx).2
      calc R.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' _
    have hsum_R : ∑ x : ZMod p, (g x - h x) = ∑ x ∈ R, (g x - h x) := by
      rw [← Finset.sum_subset (Finset.subset_univ R)]
      intro x _ hxR
      have : f.eval x ≠ 0 := fun h0 => hxR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      exact hzero x this
    rw [hsum_R]
    calc |∑ x ∈ R, (g x - h x)|
        ≤ ∑ x ∈ R, |g x - h x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ R, (1 : ℝ) := Finset.sum_le_sum fun x hx => hroot x (Finset.mem_filter.mp hx).2
      _ = (R.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (f.natDegree : ℝ) := by exact_mod_cast hR_card
  have hweil_real : |∑ x : ZMod p, h x| ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by
    have h1 := RhoFloor.WeilCharSumEngine.norm_sum_quadraticChar_eval_le hp3 hf_monic hf_nsq
    have heq : ‖∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)‖ = |∑ x : ZMod p, h x| := by
      dsimp only [h]
      rw [show (∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℂ)) =
          ((∑ x : ZMod p, (quadraticChar (ZMod p) (f.eval x) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rwa [heq] at h1
  have htri : |∑ x : ZMod p, g x| ≤ |∑ x : ZMod p, (g x - h x)| + |∑ x : ZMod p, h x| := by
    have hadd : ∑ x : ZMod p, g x = (∑ x : ZMod p, (g x - h x)) + ∑ x : ZMod p, h x := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hadd]; exact abs_add_le _ _
  have hdeg_le_sqrt : (f.natDegree : ℝ) ≤ Real.sqrt p := by
    have hsq : ((f.natDegree : ℝ)) ^ 2 ≤ (p : ℝ) := by
      have h1 : f.natDegree ^ 2 ≤ (2 * D * k) ^ 2 := Nat.pow_le_pow_left hf_deg_le 2
      exact_mod_cast h1.trans hsmall
    calc (f.natDegree : ℝ) = Real.sqrt ((f.natDegree : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt p := Real.sqrt_le_sqrt hsq
  have hcomb : |∑ x : ZMod p, g x| ≤ ((2 * D * k : ℕ) : ℝ) * Real.sqrt p := by
    have hsub1 : ((f.natDegree - 1 : ℕ) : ℝ) + 1 = (f.natDegree : ℝ) := by
      rw [Nat.cast_sub hf_deg_pos, Nat.cast_one, sub_add_cancel]
    have hle1 : ((f.natDegree : ℝ)) ≤ ((2 * D * k : ℕ) : ℝ) := by exact_mod_cast hf_deg_le
    calc |∑ x : ZMod p, g x|
        ≤ (f.natDegree : ℝ) + ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by linarith
      _ ≤ Real.sqrt p + ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt p := by linarith
      _ = (((f.natDegree - 1 : ℕ) : ℝ) + 1) * Real.sqrt p := by ring
      _ = (f.natDegree : ℝ) * Real.sqrt p := by rw [hsub1]
      _ ≤ ((2 * D * k : ℕ) : ℝ) * Real.sqrt p :=
          mul_le_mul_of_nonneg_right hle1 (Real.sqrt_nonneg _)
  calc |∑ x : ZMod p, g x| / (p : ℝ)
      ≤ (((2 * D * k : ℕ) : ℝ) * Real.sqrt p) / (p : ℝ) :=
        div_le_div_of_nonneg_right hcomb hp_pos.le
    _ = ((2 * D * k : ℕ) : ℝ) / Real.sqrt p := by
        field_simp [(Real.sqrt_pos.mpr hp_pos).ne']
        rw [Real.sq_sqrt hp_pos.le]


theorem shifted_polynomial_rank (hd : 1 ≤ D) (hm : 2 ≤ M) (hb : 64*M ≤ B)
    (hn : 2^B ≤ p-D) (ev : Even k) (lo : B ≤ 16*M*k) (hi : D*k ≤ 2^width B M)
    (hr : r ≤ k*B/16) {c : Word (Fin D)} (hc : c ≠ 0) :
    fraction B M k * (p * (↑(p-D : ℕ) : ℝ)) < matrixRigidity (shiftMap p D c) r := by
  have hp : 2^B ≤ p := hn.trans (Nat.sub_le _ _)
  have hp3 : 3 ≤ p := (by decide : 3 ≤ 2^2).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ B)).trans hp)
  have hs : (univ.filter fun a => c a ≠ 0).Nonempty := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hc
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  rw [shiftMap_support]
  simpa only [Fintype.card_fin] using polyRank_of_overlap (shifted p _) hm hb hp
    (by simpa using hn) ev lo hd hi hr
    (fun _ _ => shiftedWeilSubspace_all_nonzero_overlap_le hp3 hs (width_small hm hb hp hi))

theorem shiftedWeilSubspace_rigidity (hd : 1 ≤ D) (hm : 2 ≤ M) (hb : 64*M ≤ B)
    (hn : 2^B ≤ p-D) (ev : Even k) (lo : B ≤ 16*M*k) (hi : D*k ≤ 2^width B M) :
    finrank Bit (LinearMap.range (shiftMap p D)) = D ∧
    ∀ A ∈ LinearMap.range (shiftMap p D), A ≠ 0 →
      fraction B M k * (p * (↑(p-D : ℕ) : ℝ)) < matrixRigidity A (k*B/16) := by
  have h (c : Word (Fin D)) := shifted_polynomial_rank hd hm hb hn ev lo hi (le_refl (k*B/16)) (c := c)
  constructor
  · have hin : Function.Injective (shiftMap p D) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro c he
      by_contra hc
      have hx := h c hc
      rw [he] at hx
      have hz := matrixRigidity_le_of_rank_le (A := (0 : Matrix (ZMod p) (Fin (p-D)) Bit))
        (L := 0) (r := k*B/16) (by rw [Matrix.rank_zero]; omega)
      simp [matHammingDist] at hz
      rw [hz,Nat.cast_zero] at hx
      exact (not_lt_of_ge (by unfold fraction; positivity)) hx
    rw [LinearMap.finrank_range_of_inj hin]
    simp [Word]
  · rintro _ ⟨c,rfl⟩ ha
    exact h c (by rintro rfl; exact ha (map_zero _))

theorem shifted_entire_spectrum (hd : 1 ≤ D) (hm : 2 ≤ M) (hb : 64*M ≤ B)
    (hn : 2^B ≤ p-D) (low : B*B ≤ 256*M*r)
    (high : D*(16*r+2*B) ≤ 2^width B M * B) {c : Word (Fin D)} (hc : c ≠ 0) :
    (B:ℝ)^2 / (4096*M) * (p * (↑(p-D : ℕ) : ℝ) / r) < matrixRigidity (shiftMap p D c) r := by
  obtain ⟨j,ev,lo,hi,hr,hu⟩ := even_probe_for_rank hm hb low high
  exact interpolation_bound hm hb low lo hu (by positivity)
    (shifted_polynomial_rank hd hm hb hn ev lo hi hr hc)

/-- A constant error fraction for the subspace, using a block of 96 bits. -/
theorem shifted_quarter_power (j : ℕ) (hj : 6 ≤ j) (hd : 1 ≤ D)
    (hp : 2^(96*j) ≤ p-D) (hu : p ≤ 2^(96*j+100)) (hD : D^4 ≤ p) :
    finrank Bit (LinearMap.range (shiftMap p D)) = D ∧
    ∀ A ∈ LinearMap.range (shiftMap p D), A ≠ 0 →
      (3/32:ℝ) * (p * (↑(p-D : ℕ) : ℝ)) < matrixRigidity A (24*j^2) := by
  have h1 : D ≤ 2^(24*j+25) := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    rw [← pow_mul, show (24*j+25)*4 = 96*j+100 by ring] at hh
    exact hh.not_ge (hD.trans hu)
  have hi : D*(4*j) ≤ 2^width (96*j) 2 := by
    have he : 4*j ≤ 2^(2+j) := by
      rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
    apply (Nat.mul_le_mul h1 he).trans
    rw [← pow_add]; apply Nat.pow_le_pow_right (by decide)
    unfold width; omega
  have h := shiftedWeilSubspace_rigidity hd (by decide : 2 ≤ 2) (by omega) hp
    (show Even (4*j) from (by exact ⟨2*j, by omega⟩)) (by omega) hi
  have he : 4*j*(96*j)/16 = 24*j^2 := by
    rw [show 4*j*(96*j) = 24*j^2*16 by ring, Nat.mul_div_cancel _ (by decide)]
  have hf : fraction (96*j) 2 (4*j) = 3/32 := by
    have hpos : 0 < j := by omega
    unfold fraction; push_cast; field_simp; norm_num
  rwa [hf,he] at h

end Shift

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) Bit

section Code

def regular (hk : 0 < k) : GaloisField 2 k →ₗ[Bit] Square k :=
  (LinearMap.toMatrix (binaryBasis k hk.ne') (binaryBasis k hk.ne')).toLinearMap.comp
    (LinearMap.mul Bit _)

theorem regular_inverse (hk : 0 < k) {a : GaloisField 2 k} (ha : a ≠ 0) :
    regular hk a * regular hk a⁻¹ = 1 := by
  let e := binaryBasis k hk.ne'
  change LinearMap.toMatrix e e (LinearMap.mul Bit _ a) *
    LinearMap.toMatrix e e (LinearMap.mul Bit _ a⁻¹) = _
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id e]
  congr 1
  ext x
  change a * (a⁻¹ * x) = x
  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]

theorem fieldAction_distance (hk : 0 < k) {G : Matrix (Fin k) (Fin n) Bit}
    (hG : HasRowCodeDist d G) {a : GaloisField 2 k} (ha : a ≠ 0) :
    HasRowCodeDist d (regular hk a * G) := by
  intro x hx
  rw [← Matrix.vecMul_vecMul]
  apply hG
  intro hz
  apply hx
  have hh := congrArg (fun y => y ᵥ* regular hk a⁻¹) hz
  simpa [Matrix.vecMul_vecMul, regular_inverse hk ha] using hh

def codeMap (hk : 0 < k) (G : Matrix (Fin k) (Fin n) Bit) :
    GaloisField 2 k →ₗ[Bit] Square n :=
  linearOfAdd (fun a => stackedCodeMatrix hk (regular hk a * G)) (by
    intro a b
    rw [map_add,Matrix.add_mul]
    ext i j
    simp only [stackedCodeMatrix, Matrix.of_apply, Matrix.add_apply]
    split <;> simp)

theorem fieldAction_code_rigid_subspace (hk : 0 < k) {G : Matrix (Fin k) (Fin n) Bit}
    (hG : HasRowCodeDist d G) {m t : ℕ} (hm : m ≤ k) (ht : 1 ≤ t)
    (hv : 2^r < Compression.hammingBallVolume 2 m t) (hs : 2*t*s < n/k*((k-m+1)*d)) :
    finrank Bit (LinearMap.range (codeMap hk G)) = k ∧
    ∀ A ∈ LinearMap.range (codeMap hk G), A ≠ 0 → IsRigidMatrix n r s A := by
  have hall (a : GaloisField 2 k) (ha : a ≠ 0) : IsRigidMatrix n r s (codeMap hk G a) :=
    stackedCodeMatrix_isRigidMatrix hk (fieldAction_distance hk hG ha) hm ht hv hs
  constructor
  · have hi : Function.Injective (codeMap hk G) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro a he
      by_contra ha
      have hx := hall a ha 0 ((hasRankLe_iff_rank_le _ _).mpr (by simp))
      simp [he,matrixHammingDist] at hx
    rw [LinearMap.finrank_range_of_inj hi]
    exact GaloisField.finrank 2 hk.ne'
  · rintro _ ⟨a,rfl⟩ h
    exact hall a (by rintro rfl; exact h (map_zero _))

end Code

section Mixed

theorem rank_difference (A B : Square n) : (A-B).rank ≤ A.rank + B.rank := by
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
  exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x,rfl⟩) (Submodule.mem_sup_right ⟨x,rfl⟩)

theorem sparse_difference (A B : Square n) :
    matrixSparsity (A-B) ≤ matrixSparsity A + matrixSparsity B := by
  unfold matrixSparsity
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  have h := (mem_filter.mp hx).2
  apply mem_union.mpr
  by_cases ha : A x.1 x.2 = 0
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, fun hb => h (by simp [ha,hb])⟩)
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,ha⟩)

def StrongSpace (W : Submodule Bit (Square n)) (r s : ℕ) :=
  ∀ A ∈ W, A ≠ 0 → IsRigidMatrix n (2*r) (2*s) A

theorem difference_cancellation {W : Submodule Bit (Square n)} (hW : StrongSpace W r s)
    {X Y : W} {Z : Square n} (hx : ¬IsRigidMatrix n r s (X.val + Z))
    (hy : ¬IsRigidMatrix n r s (Y.val + Z)) : X = Y := by
  rw [isRigidMatrix_iff_no_decomp] at hx hy
  push Not at hx hy
  obtain ⟨A,S,ha,hs,he⟩ := hx
  obtain ⟨B,T,hb,ht,hf⟩ := hy
  by_contra h
  have hr := hW _ (W.sub_mem X.property Y.property) (sub_ne_zero.mpr (mt Subtype.ext h))
  apply (isRigidMatrix_iff_no_decomp _).mp hr (A-B) (S-T)
  · rw [hasRankLe_iff_rank_le, two_mul]
    exact (rank_difference A B).trans (Nat.add_le_add ((hasRankLe_iff_rank_le _ _).mp ha)
      ((hasRankLe_iff_rank_le _ _).mp hb))
  · rw [two_mul]; exact (sparse_difference S T).trans (Nat.add_le_add hs ht)
  · rw [← add_sub_add_right_eq_sub X.val Y.val Z,he,hf]; abel

def winners {W : Submodule Bit (Square n)} (K : Submodule Bit (Square n))
    (r s : ℕ) (A : Finset W) : Finset W := by
  classical
  exact A.filter fun x => ∀ z : K, IsRigidMatrix n r s (x.val + z.val)

theorem winner_count {W : Submodule Bit (Square n)} (K : Submodule Bit (Square n))
    (hW : StrongSpace W r s) (A : Finset W) :
    #A ≤ #(winners K r s A) + 2 ^ finrank Bit K := by
  classical
  let P (x : W) := ∀ z : K, IsRigidMatrix n r s (x.val + z.val)
  let bad := A.filter fun x => ¬ P x
  have he (x : bad) : ∃ z : K, ¬IsRigidMatrix n r s (x.val.val + z.val) :=
    not_forall.mp (mem_filter.mp x.property).2
  choose f hf using he
  have hin : Function.Injective f := by
    intro x y h
    have hx := hf x
    rw [h] at hx
    exact Subtype.ext (difference_cancellation hW hx (hf y))
  have hh := Fintype.card_le_of_injective f hin
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := Bit),show Fintype.card Bit = 2 from ZMod.card 2] at hh
  have hu : #(winners K r s A) + #bad = #A := card_filter_add_card_filter_not P
  omega

theorem rigid_subspace_difference_cancellation (W K : Submodule Bit (Square n))
    (hW : StrongSpace W r s) (hd : finrank Bit K < finrank Bit W) :
    ∃ A : Finset W, 2 ^ finrank Bit W - 2 ^ finrank Bit K ≤ #A ∧ A.Nonempty ∧
      ∀ x ∈ A, ∀ z : K, IsRigidMatrix n r s (x.val + z.val) := by
  classical
  have h := winner_count K hW univ
  rw [card_univ, Module.card_eq_pow_finrank (K := Bit),show Fintype.card Bit = 2 from ZMod.card 2] at h
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) hd
  exact ⟨winners K r s univ, by omega, card_pos.mp (by omega), fun _ hx => (mem_filter.mp hx).2⟩

variable {V : Type} [AddCommGroup V] [Module Bit V]

def AvoidMixed (A : Square n →ₗ[Bit] V) (b : V) (r s : ℕ) (y : V) :=
  ∀ (L : Matrix (Fin n) (Fin r) Bit) (R : Matrix (Fin r) (Fin n) Bit) (S : Square n),
    matrixSparsity S ≤ s → A (L*R + S) + b ≠ y

theorem mixed_of_coset (A : Square n →ₗ[Bit] V) (b : V) (X : Square n)
    (h : ∀ z : LinearMap.ker A, IsRigidMatrix n r s (X + z.val)) :
    AvoidMixed A b r s (A X + b) := by
  intro L R S hs he
  have hz : L*R + S - X ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]; exact add_right_cancel he
  exact (isRigidMatrix_iff_no_decomp _).mp (h ⟨_,hz⟩) (L*R) S ⟨L,R,rfl⟩ hs (by dsimp; abel)

theorem mixedRigidityGen_whitebox_pullback_avoid (A : Square n →ₗ[Bit] V) (b : V)
    (X : Square n) (hk : ∀ z ∈ LinearMap.ker A, z.rank ≤ d) (hr : IsRigidMatrix n (r+d) s X) :
    AvoidMixed A b r s (A X + b) := by
  apply mixed_of_coset
  intro z
  rw [isRigidMatrix_iff_no_decomp]
  intro L S hl hs he
  apply (isRigidMatrix_iff_no_decomp _).mp hr (L-z.val) S _ hs
  · rw [← add_sub_cancel_right X z.val,he]; abel
  · rw [hasRankLe_iff_rank_le]
    exact (rank_difference _ _).trans (Nat.add_le_add ((hasRankLe_iff_rank_le _ _).mp hl)
      (hk _ z.property))

theorem rank_deficient_avoid [Module.Finite Bit V] (A : Square n →ₗ[Bit] V)
    (b : V) (r s : ℕ) (hd : finrank Bit (LinearMap.range A) < finrank Bit V) :
    ∃ (φ : V →ₗ[Bit] Bit) (y : V), φ.comp A = 0 ∧ φ y ≠ φ b ∧ AvoidMixed A b r s y := by
  obtain ⟨φ,hφ,h⟩ := (LinearMap.range A).exists_le_ker_of_lt_top
    (Submodule.lt_top_of_finrank_lt_finrank hd)
  obtain ⟨z,hz⟩ : ∃ z, φ z ≠ 0 := by
    by_contra! he
    exact hφ (LinearMap.ext he)
  have ha (x) : φ (A x) = 0 := h ⟨x,rfl⟩
  have he : φ (z+b) ≠ φ b := by rw [map_add]; simpa using hz
  refine ⟨φ,z+b,LinearMap.ext ha,he,fun L R S _ hx => he ?_⟩
  rw [← hx,map_add,ha,zero_add]

theorem fixed_target_kill (X : Square n) (hx : X ≠ 0) :
    let K := Submodule.span Bit ({X} : Set (Square n))
    finrank Bit (LinearMap.ker K.mkQ) = 1 ∧ X ∈ LinearMap.ker K.mkQ ∧
      ∀ b r s, ¬AvoidMixed K.mkQ b r s (K.mkQ X + b) := by
  intro K
  have hh : X ∈ LinearMap.ker K.mkQ := by rw [Submodule.ker_mkQ]; exact Submodule.subset_span rfl
  refine ⟨by rw [Submodule.ker_mkQ]; exact finrank_span_singleton hx,hh,fun b r s h => ?_⟩
  exact h 0 0 0 (by simp [matrixSparsity]) (by simp [LinearMap.mem_ker.mp hh])

end Mixed

section Gabidulin

def linearized {l : ℕ} (c : Fin l → GaloisField 2 n) :
    GaloisField 2 n →ₗ[Bit] GaloisField 2 n :=
  linearOfAdd (fun x => ∑ i, c i * x^(2^i.val)) (by
    intro x y
    simp only [add_pow_char_pow, mul_add, sum_add_distrib])

def gabidulin (hn : 0 < n) (l : ℕ) :
    (Fin l → GaloisField 2 n) →ₗ[Bit] Square n :=
  linearOfAdd (fun c => LinearMap.toMatrix (binaryBasis n hn.ne') (binaryBasis n hn.ne')
      (linearized c)) (by
    intro a b
    rw [← map_add]
    congr 1
    ext x
    change (∑ i, (a i + b i) * x^(2^i.val)) =
      (∑ i, a i * x^(2^i.val)) + ∑ i, b i * x^(2^i.val)
    simp only [add_mul,sum_add_distrib])

theorem linearized_kernel_bound {l : ℕ} {c : Fin l → GaloisField 2 n} (hc : c ≠ 0) :
    finrank Bit (LinearMap.ker (linearized c)) < l := by
  classical
  let K := GaloisField 2 n
  let P : Polynomial K := ∑ i, Polynomial.C (c i) * Polynomial.X^(2^i.val)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  have hp : P ≠ 0 := by
    intro h
    apply hj
    change c j = 0
    have he := congrArg (fun f : Polynomial K => f.coeff (2^j.val)) h
    dsimp only [P] at he
    rw [Polynomial.finsetSum_coeff, sum_eq_single j] at he
    · simpa [Polynomial.coeff_C_mul_X_pow] using he
    · intro i _ hi
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      exact fun eq => hi (Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) eq.symm))
    · simp
  have hd : P.natDegree ≤ 2^(l-1) := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [Polynomial.natDegree_X_pow]; exact Nat.pow_le_pow_right (by decide) (by omega))
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (LinearMap.ker (linearized c))
  have hmem (x : LinearMap.ker (linearized c)) : x.val ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
    unfold P
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    exact x.property
  have hh := Fintype.card_le_of_injective (fun x : LinearMap.ker (linearized c) => (⟨x.val,hmem x⟩ : P.roots.toFinset))
    (fun x y he => Subtype.ext (congrArg (fun z : P.roots.toFinset => z.val) he))
  rw [Module.card_eq_pow_finrank (K := Bit), show Fintype.card Bit = 2 from ZMod.card 2,
    Fintype.card_coe] at hh
  have hle := hh.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hd))
  have hpos : 0 < l := Nat.zero_lt_of_lt j.isLt
  by_contra! h
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega :
    l-1 < finrank Bit (LinearMap.ker (linearized c)))).not_ge hle

theorem gabidulin_rank (hn : 0 < n) {l : ℕ} {c : Fin l → GaloisField 2 n} (hc : c ≠ 0) :
    n < (gabidulin hn l c).rank + l := by
  let e := binaryBasis n hn.ne'
  change n < (LinearMap.toMatrix e e (linearized c)).rank + l
  rw [Matrix.rank_eq_finrank_range_toLin _ e e, Matrix.toLin_toMatrix]
  have h := (linearized c).finrank_range_add_finrank_ker
  have he : finrank Bit (GaloisField 2 n) = n := GaloisField.finrank 2 hn.ne'
  have := linearized_kernel_bound hc
  change n < finrank Bit (LinearMap.range (linearized c)) + l
  omega

theorem zero_sparse_iff_rank (X : Square n) :
    IsRigidMatrix n r 0 X ↔ r < X.rank := by
  constructor
  · intro h
    by_contra! he
    have hx := h X ((hasRankLe_iff_rank_le _ _).mpr he)
    simp [matrixHammingDist] at hx
  · intro he L hL
    have hl := (hasRankLe_iff_rank_le _ _).mp hL
    obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ L i j := by
      by_contra! h
      have hh : X = L := Matrix.ext h
      rw [hh] at he; omega
    exact card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩⟩

theorem gabidulin_space (hn : 0 < n) (r : ℕ) :
    let W := LinearMap.range (gabidulin hn (n-2*r))
    finrank Bit W = n*(n-2*r) ∧ StrongSpace W r 0 := by
  intro W
  have hin : Function.Injective (gabidulin hn (n-2*r)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c he
    by_contra hc
    have h := gabidulin_rank hn hc
    rw [he, Matrix.rank_zero] at h; omega
  constructor
  · unfold W
    rw [LinearMap.finrank_range_of_inj hin, finrank_pi_fintype]
    have hh : finrank Bit (GaloisField 2 n) = n := GaloisField.finrank 2 hn.ne'
    simp [hh,mul_comm]
  · rintro _ ⟨c,rfl⟩ hx
    have hc : c ≠ 0 := by rintro rfl; exact hx (map_zero _)
    have hp : 0 < n-2*r := by
      obtain ⟨i,_⟩ := Function.ne_iff.mp hc
      exact Nat.zero_lt_of_lt i.isLt
    rw [mul_zero, zero_sparse_iff_rank]
    have := gabidulin_rank hn hc
    omega

/-- Any enumeration of distinct candidates works. Return the first passing index. -/
theorem gabidulin_mixed_avoid {V : Type} [AddCommGroup V] [Module Bit V]
    (hn : 0 < n) (A : Square n →ₗ[Bit] V) (b : V)
    (hd : finrank Bit (LinearMap.ker A) < n*(n-2*r)) :
    let W := LinearMap.range (gabidulin hn (n-2*r))
    let I := Fin (2^finrank Bit (LinearMap.ker A)+1)
    Nonempty (I ↪ W) ∧ ∀ e : I ↪ W, ∃ i : I,
      (∀ z : LinearMap.ker A, r < ((e i).val + z.val).rank) ∧
      (∀ j < i, ∃ z : LinearMap.ker A, ((e j).val + z.val).rank ≤ r) ∧
      AvoidMixed A b r 0 (A (e i).val + b) := by
  classical
  intro W I
  have hW := gabidulin_space hn r
  have he : Fintype.card I ≤ Fintype.card W := by
    rw [Module.card_eq_pow_finrank (K := Bit) (V := W),hW.1,
      show Fintype.card Bit = 2 from ZMod.card 2]
    unfold I
    rw [Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) hd
  refine ⟨Function.Embedding.nonempty_of_card_le he, fun e => ?_⟩
  let T := univ.map e
  have h := winner_count (LinearMap.ker A) hW.2 T
  have hc : #T = 2^finrank Bit (LinearMap.ker A)+1 := by
    rw [card_map,card_univ,Fintype.card_fin]
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < #(winners (LinearMap.ker A) r 0 T))
  obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx1
  let good (j : I) := ∀ z : LinearMap.ker A, r < ((e j).val + z.val).rank
  let U := univ.filter good
  have hu : U.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,fun z => (zero_sparse_iff_rank _).mp (hx2 z)⟩⟩
  have hg := (mem_filter.mp (min'_mem U hu)).2
  refine ⟨U.min' hu, hg, ?_, mixed_of_coset _ _ _ fun z => (zero_sparse_iff_rank _).mpr (hg z)⟩
  intro j hj
  by_contra! hbad
  exact hj.not_ge (min'_le U j (mem_filter.mpr ⟨mem_univ _,hbad⟩))

end Gabidulin

section Projection

variable {m N : ℕ}

def augment (x : Word (Fin m)) : Word (Fin (m+1)) := Fin.snoc x 1

def projection (G : QuadPrinter m N) :
    Word (Fin (m+1) × Fin (m+1)) →ₗ[Bit] Word (Fin N) :=
  linearOfAdd (fun z i =>
    (∑ a : Fin m, G.lin i a * z (Fin.last m,a.castSucc)) +
    ∑ p ∈ upperPairs m, G.quad i p.1 p.2 * z (p.2.castSucc,p.1.castSucc)) (by
      intro x y; funext i
      simp only [Pi.add_apply,mul_add,sum_add_distrib]; abel)

theorem quadPrinter_eq_projected_rank1_bilinear (G : QuadPrinter m N) (x : Word (Fin m)) :
    G.eval x = LinearMap.toMatrix' (projection G) *ᵥ
      (Matrix.vec (Matrix.vecMulVec (augment x) (augment x))) + G.constBit := by
  rw [LinearMap.toMatrix'_mulVec]
  funext i
  simp only [projection,linearOfAdd,AddMonoidHom.toZModLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk,Pi.add_apply,QuadPrinter.eval,Matrix.vec,
    Matrix.vecMulVec_apply,augment,Fin.snoc_castSucc,Fin.snoc_last,mul_one,mul_assoc]
  abel

theorem projection_nullity (G : QuadPrinter m N) :
    finrank Bit (LinearMap.ker (projection G)) =
      (m+1)^2 - (LinearMap.toMatrix' (projection G)).rank := by
  have he := (projection G).finrank_range_add_finrank_ker
  have h : (LinearMap.toMatrix' (projection G)).mulVecLin = projection G :=
    LinearMap.ext fun x => LinearMap.toMatrix'_mulVec _ x
  rw [Matrix.rank,h]
  have hdim : finrank Bit (Word (Fin (m+1) × Fin (m+1))) = (m+1)^2 := by simp [Word,sq]
  rw [← hdim, ← he, Nat.add_sub_cancel_left]

theorem projection_deficient_example :
    let G : QuadPrinter 1 1 := ⟨0,0,0⟩
    finrank Bit (LinearMap.ker (projection G)) = 4 ∧ (1+1:ℕ)^2 - 1 ≠ 4 := by
  intro G
  have he : projection G = 0 := by
    apply LinearMap.ext; intro z; funext i
    change (∑ a : Fin 1, (0:Bit) * z (Fin.last 1,a.castSucc)) +
      (∑ p ∈ upperPairs 1, (0:Bit)*z (p.2.castSucc,p.1.castSucc)) = 0
    simp
  rw [he,LinearMap.ker_zero,finrank_top]
  simp [Word]

theorem augmented_rank_one (x : Word (Fin m)) :
    (Matrix.vecMulVec (augment x) (augment x)).rank = 1 := by
  let X := Matrix.vecMulVec (augment x) (augment x)
  have hu : X.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hp : 0 < X.rank := by
    rw [← zero_sparse_iff_rank]
    rw [isRigidMatrix_iff_no_decomp]
    rintro L S ⟨U,V,rfl⟩ hs he
    have hz : U*V = 0 := by ext; simp [Matrix.mul_apply]
    rw [hz,zero_add] at he
    have hnn : X (Fin.last m) (Fin.last m) ≠ 0 := by simp [X,augment,Matrix.vecMulVec_apply]
    have hpos : 0 < matrixSparsity S := by
      rw [← he]
      exact card_pos.mpr ⟨(_, _),mem_filter.mpr ⟨mem_univ _,hnn⟩⟩
    omega
  exact Nat.le_antisymm hu hp

end Projection

def mixingMap {q : ℕ} (A : Matrix (Fin q) (Fin n × Fin n) Bit) :
    Square n →ₗ[Bit] Word (Fin q) :=
  A.mulVecLin.comp (linearOfAdd Matrix.vec (fun _ _ => rfl))

theorem mixed_matrix_pullback {q : ℕ} (A : Matrix (Fin q) (Fin n × Fin n) Bit)
    (b : Word (Fin q)) (X : Square n) (hk : ∀ z : Square n, A *ᵥ z.vec = 0 → z.rank ≤ d)
    (hr : IsRigidMatrix n (r+d) s X) (L : Matrix (Fin n) (Fin r) Bit)
    (R : Matrix (Fin r) (Fin n) Bit) (S : Square n) (hs : matrixSparsity S ≤ s) :
    A *ᵥ (L*R + S).vec + b ≠ A *ᵥ X.vec + b :=
  mixedRigidityGen_whitebox_pullback_avoid (mixingMap A) b X hk hr L R S hs

theorem fieldAction_dimension (hk : 0 < k) {G : Matrix (Fin k) (Fin n) Bit}
    (hd : 0 < d) (hG : HasRowCodeDist d G) :
    ∃ W : Submodule Bit (Matrix (Fin k) (Fin n) Bit), finrank Bit W = k ∧
      ∀ X ∈ W, X ≠ 0 → HasRowCodeDist d X := by
  let f : GaloisField 2 k →ₗ[Bit] Matrix (Fin k) (Fin n) Bit :=
    linearOfAdd (fun a => regular hk a * G) (by intros; rw [map_add, Matrix.add_mul])
  have h (a) (ha : a ≠ 0) : HasRowCodeDist d (f a) := fieldAction_distance hk hG ha
  have hin : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a he
    by_contra ha
    have hx : (1 : Word (Fin k)) ≠ 0 := fun hh => one_ne_zero (congrFun hh ⟨0,hk⟩ : (1:Bit) = 0)
    have hv := h a ha 1 hx
    simp [he,vecWeight] at hv
    omega
  refine ⟨LinearMap.range f, ?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hin]; exact GaloisField.finrank 2 hk.ne'
  · rintro _ ⟨a,rfl⟩ he
    exact h a (by rintro rfl; exact he (map_zero _))

end
end RhoFloor.Track57
