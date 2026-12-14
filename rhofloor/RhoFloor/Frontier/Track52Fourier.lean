module

public import RhoFloor.Frontier.Track52Characters

/-! The subspace mass bound and the signed probe overlap. Matching opposite frequencies lets us
extract the rational first component after summing over the inputs. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open Module
open scoped Classical
local notation "T" => ZMod 3
variable {m k : ℕ}

private lemma coordinates (D : Submodule T (V3 k)) :
    ∃ J : Finset (Fin k), J.card ≤ finrank T D ∧
      Function.Injective (fun u : D => fun i : J => u.val i.val) := by
  let P (J : Finset (Fin k)) := ∀ u : D, (∀ i ∈ J, u.val i = 0) → u = 0
  have hall : P univ := fun u hu => Subtype.ext (funext fun i => hu i (mem_univ _))
  obtain ⟨J,hJ,hmin⟩ := exists_min_image (univ.filter P) card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,hall⟩⟩
  have hj := (mem_filter.mp hJ).2
  let p (u : D) (i : J) := u.val i.val
  have hi : Function.Injective p := by
    intro u v h
    exact sub_eq_zero.mp (hj (u-v) fun i hi => sub_eq_zero.mpr (congrFun h ⟨i,hi⟩))
  refine ⟨J,?_,hi⟩
  have hw (i : J) : ∃ u : D, ∀ j : J, p u j = if i = j then 1 else 0 := by
    have hn : ¬ P (J.erase i.val) := fun h =>
      (card_erase_lt_of_mem i.property).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    unfold P at hn
    push Not at hn
    obtain ⟨u,hu,une⟩ := hn
    have hne : u.val i.val ≠ 0 := by
      intro hh
      apply une
      apply hj
      intro j hj'
      by_cases h : j = i.val
      · rwa [h]
      · exact hu j (mem_erase.mpr ⟨h,hj'⟩)
    refine ⟨(u.val i.val)⁻¹ • u,fun j => ?_⟩
    change (u.val i.val)⁻¹ * u.val j.val = _
    split
    · subst j; exact inv_mul_cancel₀ (a := u.val i.val) hne
    · rw [hu j.val (mem_erase.mpr ⟨fun h => by apply ‹i ≠ j›; exact Subtype.ext h.symm,
        j.property⟩), mul_zero]
  choose w hw using hw
  have hs : Function.Surjective p := by
    intro y
    refine ⟨∑ i : J, y i • w i,funext fun j => ?_⟩
    simp [p, show ∀ i, (w i).val j.val = if i = j then 1 else 0 from
      fun i => hw i j]
  have h := Fintype.card_le_of_surjective p hs
  rw [Fintype.card_fun,Fintype.card_coe,Module.card_eq_pow_finrank (K := T) (V := D),
    ZMod.card] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp h

def amplitude (u : V3 k) : ℚ := ∏ i, coeff3 (u i)

private lemma coord_weight (D : Submodule T (V3 k)) :
    ∑ u : D, amplitude u.val ^ 2 ≤ (4/9 : ℚ) ^ (k - finrank T D) := by
  obtain ⟨J,hJ,hi⟩ := coordinates D
  let p (u : D) (i : J) := u.val i.val
  let w (y : J → T) := ∏ i : J, coeff3 (y i) ^ 2
  have hw : ∑ y, w y = 1 := by
    have h := Fintype.prod_sum (κ := fun _ : J => T) (fun _ i => coeff3 i ^ 2)
    have he : ∑ i, coeff3 i ^ 2 = 1 := by rw [sum_z3]; decide +kernel
    simpa only [he, prod_const_one] using h.symm
  have hw' : ∑ u : D, w (p u) ≤ 1 := by
    rw [← hw, ← sum_image (f := w) (s := univ) (g := p) hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
      prod_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ u : D, w (p u) * (4/9 : ℚ) ^ (k - finrank T D) := by
      refine sum_le_sum fun u _ => ?_
      unfold amplitude
      rw [← prod_pow, ← prod_mul_prod_compl J]
      have he : ∏ i ∈ J, coeff3 (u.val i) ^ 2 = w (p u) :=
        (prod_attach J (fun i => coeff3 (u.val i)^2)).symm
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => sq_nonneg _)
      refine (prod_le_prod₀ (fun _ _ => sq_nonneg _) (g := fun _ => (4/9 : ℚ))
        (fun i _ => ?_)).trans ?_
      · rw [(dft_weights _ 0).2]; split <;> norm_num
      · rw [prod_const, card_compl, Fintype.card_fin]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left hJ _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (by positivity) hw'

theorem subspace_fourier_weight_f4 (a : Good m k) (W : Submodule T (V3 m)) :
    (∑ u : V3 k, if a.val u ∈ W then amplitude u ^ 2 else 0) ≤
      (4/9 : ℚ) ^ (k - finrank T W) := by
  let D := W.comap a.val
  let f : D →ₗ[T] W := (a.val.comp D.subtype).codRestrict W (fun u => u.property)
  have hd : finrank T D ≤ finrank T W :=
    LinearMap.finrank_le_finrank_of_injective (f := f) fun _ _ h =>
      Subtype.ext (a.property (congrArg Subtype.val h))
  rw [← sum_filter, sum_subtype _ (p := fun u => u ∈ D) (fun u => by simp [D])]
  exact (coord_weight D).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left hd _))

private lemma zeta_sum {I : Type*} (s : Finset I) (f : I → T) :
    zetaPow (∑ i ∈ s, f i) = ∏ i ∈ s, zetaPow (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; rfl
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, zetaPow_add, ih]

private lemma orthogonal (y : V3 m) :
    ∑ x : V3 m, zetaPow (x ⬝ᵥ y) = if y = 0 then ofRat (Fintype.card (V3 m)) else 0 := by
  by_cases h : y = 0
  · subst y
    simp only [dotProduct_zero,show zetaPow 0 = 1 by rfl,sum_const,card_univ,
      nsmul_eq_mul,mul_one,ite_true,map_natCast]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  simp only [dotProduct, zeta_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => T) (fun j t => zetaPow (t * y j))]
  apply prod_eq_zero (mem_univ i)
  rw [sum_z3]
  exact (show ∀ a : T, a ≠ 0 → zetaPow (0*a)+zetaPow (1*a)+zetaPow (2*a) = 0 by
    decide +kernel) _ hi

private lemma expansion (a : ProbeF4 m k) (x : V3 m) :
    ofRat (probeVec (dftF3F4 m) a x) =
      ∑ u : V3 k, ofRat (amplitude u) * zetaPow (u ⬝ᵥ a.2 + x ⬝ᵥ a.1.val u) := by
  have he (v : T) : ofRat (psiF4 (f4OmegaPow v)) =
      ∑ j : T, ofRat (coeff3 j) * zetaPow (j*v) := by
    rw [sum_z3]; revert v; decide +kernel
  simp only [probeVec,signedVec,dftF3F4,Matrix.of_apply,psi_sum,map_prod,← f4OmegaPow_add,he]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_mul_distrib, amplitude, map_prod, ← zeta_sum, ← frame_sum a.1.val u, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, mul_add, sum_add_distrib]
  rfl

private def rePart : EisensteinQ →+ ℚ where
  toFun := QuadraticAlgebra.re
  map_zero' := rfl
  map_add' _ _ := rfl

private def matchTerm (a b : ProbeF4 m k) (u v : V3 k) :=
  if a.1.val u + b.1.val v = 0 then
    amplitude u * amplitude v * (zetaPow (u ⬝ᵥ a.2 + v ⬝ᵥ b.2)).re else 0

private lemma inner_expansion (a b : ProbeF4 m k) :
    normInnerG (probeVec (dftF3F4 m) a) (probeVec (dftF3F4 m) b) =
      ∑ u, ∑ v, matchTerm a b u v := by
  let N := (Fintype.card (V3 m) : ℚ)
  have hn : N ≠ 0 := by unfold N; positivity
  unfold normInnerG avg
  rw [inv_mul_eq_iff_eq_mul₀ hn]
  change rePart (ofRat (∑ x, probeVec (dftF3F4 m) a x * probeVec (dftF3F4 m) b x)) = _
  simp only [map_sum ofRat,map_mul ofRat,expansion,sum_mul_sum]
  simp only [map_sum rePart,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  -- Take the first coordinate only after summing over the input.
  let z := zetaPow (u ⬝ᵥ a.2 + v ⬝ᵥ b.2)
  have h : (∑ x : V3 m, ofRat (amplitude u) * zetaPow (u ⬝ᵥ a.2 + x ⬝ᵥ a.1.val u) *
        (ofRat (amplitude v) * zetaPow (v ⬝ᵥ b.2 + x ⬝ᵥ b.1.val v))) =
      ofRat (amplitude u * amplitude v) * z *
        ∑ x : V3 m, zetaPow (x ⬝ᵥ (a.1.val u + b.1.val v)) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [dotProduct_add, map_mul, mul_mul_mul_comm, ← zetaPow_add,
      add_add_add_comm, zetaPow_add, ← mul_assoc]
  rw [← map_sum, h,orthogonal]
  unfold matchTerm
  split
  · rw [mul_right_comm]
    change (ofRat _ * ofRat _ * z).re = _
    rw [← map_mul]
    change ((⟨amplitude u * amplitude v * N,0⟩ : EisensteinQ) * z).re = _
    rw [QuadraticAlgebra.re_mul]
    ring
  · simp

private def cost (a b : ProbeF4 m k) (u v : V3 k) :=
  if a.1.val u + b.1.val v = 0 then amplitude u ^ 2 else 0

private lemma cost_bound (a b : ProbeF4 m k) :
    ∑ u, ∑ v, cost a b u v ≤
      (4/9 : ℚ) ^ (k - finrank T ↥(probeSpan a ⊓ probeSpan b)) := by
  refine le_trans ?_ (subspace_fourier_weight_f4 a.1 _)
  refine sum_le_sum fun u _ => ?_
  by_cases h : ∃ v, a.1.val u + b.1.val v = 0
  · obtain ⟨v,hv⟩ := h
    have he : a.1.val u ∈ probeSpan a ⊓ probeSpan b :=
      ⟨⟨u,rfl⟩,⟨-v,by rw [map_neg, ← eq_neg_of_add_eq_zero_left hv]⟩⟩
    rw [ite_eq_left he, sum_eq_single v]
    · simp [cost,hv]
    · intro w _ hw
      exact ite_eq_right fun h' => hw (b.1.property (add_left_cancel (h'.trans hv.symm)))
    · simp
  · push Not at h
    simp only [cost, h, ite_false, sum_const_zero]
    split <;> first | exact sq_nonneg _ | exact le_rfl

theorem overlap_bound_f4 (a b : ProbeF4 m k) :
    |normInnerG (probeVec (dftF3F4 m) a) (probeVec (dftF3F4 m) b)| ≤
      (4/9 : ℚ) ^ (k - finrank T ↥(probeSpan a ⊓ probeSpan b)) := by
  rw [inner_expansion]
  have h (u v : V3 k) : |matchTerm a b u v| ≤ (cost a b u v + cost b a v u) / 2 := by
    unfold matchTerm cost
    rw [add_comm (b.1.val v) (a.1.val u)]
    split
    · have hz : ∀ t, |(zetaPow t).re| ≤ 1 := by decide +kernel
      rw [abs_mul,abs_mul]
      refine (mul_le_of_le_one_right (by positivity) (hz _)).trans ?_
      nlinarith [sq_nonneg (|amplitude u| - |amplitude v|),sq_abs (amplitude u),sq_abs (amplitude v)]
    · norm_num
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun u _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => h u v)).trans ?_)
  simp only [← sum_div, sum_add_distrib]
  have hb := cost_bound b a
  rw [inf_comm, sum_comm] at hb
  linarith only [cost_bound a b,hb]
