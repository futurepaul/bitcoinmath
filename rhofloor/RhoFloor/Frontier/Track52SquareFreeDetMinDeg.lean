module

public import RhoFloor.Frontier.Track52MinorIdeal
public import RhoFloor.Frontier.Track48VarietyMM
public import RhoFloor.Frontier.Track52Witnesses
public import RhoFloor.Frontier.Track52CubicDimension

/-! Square-free minor ideal membership gives a degree bound through a least nonzero Boolean moment.
The resulting four-by-four theorem supplies the missing rank-two cost in Track 48. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track48
open Reduction SFPoly
local notation "F" => ZMod 2
variable {m n k d : ℕ}

private def consZero (n : ℕ) : (Fin n → F) →ₗ[F] (Fin (n+1) → F) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' c x := by ext i; cases i using Fin.cases <;> simp

private lemma low_sum {f : (Fin n → F) → F} (h : IsDegLe d f) (hd : d < n) : ∑ x, f x = 0 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    let a := (Fin.cons (1:F) (0 : Fin n → F) : Fin (n+1) → F)
    have he (v : Fin n → F) : consZero n v + a = Fin.cons 1 v := by
      ext i; cases i using Fin.cases <;> simp [a,consZero]
    have hh : ∑ x, f x = ∑ v, f2Deriv a f (consZero n v) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => F)) f, Fintype.sum_prod_type,
        show (univ : Finset F) = {1,0} by decide,sum_insert (by decide),sum_singleton]
      simp only [f2Deriv,he,sum_add_distrib]
      rfl
    rw [hh]
    cases d with
    | zero => exact sum_eq_zero fun _ _ => h (fun _ => a) _
    | succ d => exact ih (isDegLe_comp_linear (consZero n) (isDegLe_deriv h a)) (by omega)

theorem parity_degree_floor {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    {f : V → F} (h : IsDegLe d f) (hs : ∑ x, f x ≠ 0) : Module.finrank F V ≤ d := by
  by_contra! hd
  let e := (Module.finBasis F V).equivFun.symm
  apply hs
  rw [← Equiv.sum_comp e.toEquiv f]
  exact low_sum (isDegLe_comp_linear e.toLinearMap h) hd

def moment (g : Mat48 m n → F) (E : Edges m n) := ∑ A, g A * mono A E

private lemma moment_exists (g : Mat48 m n → F) (hne : ∃ A, g A ≠ 0) :
    ∃ E, moment g E ≠ 0 := by
  let s (A : Mat48 m n) := univ.filter fun z : Fin m × Fin n => A z.1 z.2 ≠ 0
  obtain ⟨A,hA⟩ := hne
  obtain ⟨B,hb,hmax⟩ := exists_max_image (univ.filter fun M => g M ≠ 0) (fun M => (s M).card)
    ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩
  refine ⟨s B,?_⟩
  unfold moment
  rw [sum_eq_single B]
  · exact mul_ne_zero (mem_filter.mp hb).2 (prod_ne_zero_iff.mpr fun z hz => (mem_filter.mp hz).2)
  · intro C _ hC
    by_contra he
    have hc : g C ≠ 0 := left_ne_zero_of_mul he
    have hu := prod_ne_zero_iff.mp (right_ne_zero_of_mul he)
    have hsub : s B ⊆ s C := fun z hz => mem_filter.mpr ⟨mem_univ _,hu z hz⟩
    have heq := eq_of_subset_of_card_le hsub (hmax C (mem_filter.mpr ⟨mem_univ _,hc⟩))
    apply hC
    ext i j
    have hx : (i,j) ∈ s B ↔ (i,j) ∈ s C := by rw [heq]
    simp [s] at hx
    rcases zmod2_eq_zero_or_one (B i j) with h|h <;>
      rcases zmod2_eq_zero_or_one (C i j) with h'|h' <;> grind
  · simp

private lemma bool_union (A : Mat48 m n) (E G : Edges m n) :
    mono A E * mono A G = mono A (E ∪ G) := by
  unfold mono
  rw [← prod_union_inter]
  by_cases h : ∀ z ∈ E ∩ G, A z.1 z.2 = 1
  · rw [prod_eq_one h,mul_one]
  push Not at h
  obtain ⟨z,hz,hn⟩ := h
  have he := (zmod2_eq_zero_or_one _).resolve_right hn
  rw [prod_eq_zero (mem_union_left _ (mem_inter.mp hz).1) he,zero_mul]

private def dual (g : Mat48 m n → F) (d : ℕ) :=
  pairing (RingHom.id F) (fun E => if E.card = d then moment g E else 0)

private lemma dual_term (g : Mat48 m n → F) (hmin : ∀ E, moment g E ≠ 0 → d ≤ E.card)
    (E G : Edges m n) (c : F) :
    dual g d (term E c * sfMonomial F G) =
      if E.card + G.card = d then c * moment g (E ∪ G) else 0 := by
  unfold dual sfMonomial
  rw [term_mul,mul_one]
  by_cases h : Disjoint E G
  · rw [ite_eq_left h,pair_term,card_union_of_disjoint h]
    simp [mul_ite]
  rw [ite_eq_right h,map_zero]
  split
  · rename_i he
    have hl : (E ∪ G).card < d := by
      have hh := card_union_add_card_inter E G
      have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr h))
      omega
    rw [show moment g (E ∪ G) = 0 by exact by_contra fun hh => hl.not_ge (hmin _ hh),mul_zero]
  · rfl

private lemma dual_minor (g : Mat48 m n → F) (hmin : ∀ E, moment g E ≠ 0 → d ≤ E.card)
    (hs : ∀ A, g A ≠ 0 → A ∈ detSet m n k)
    (E : Edges m n) (c : F) (u : Fin (k+1) ↪ Fin m) (v : Fin (k+1) ↪ Fin n) :
    dual g d (term E c * sfMinor F u v) = 0 := by
  let P (σ : Equiv.Perm (Fin (k+1))) := univ.image fun l => (u (σ l),v l)
  have hi (σ : Equiv.Perm (Fin (k+1))) : Function.Injective (fun l => (u (σ l),v l)) :=
    fun _ _ hh => v.injective (congrArg Prod.snd hh)
  have hc (σ) : (P σ).card = k+1 := by
    unfold P; rw [card_image_of_injective _ (hi σ),card_univ,Fintype.card_fin]
  have hp (σ) : ∏ l, sfX F (u (σ l)) (v l) = sfMonomial F (P σ) := by
    rw [← sf_prod]; symm; exact prod_image (hi σ).injOn
  rw [apply_minor]
  simp only [hp,dual_term g hmin,hc]
  by_cases he : E.card+(k+1) = d
  · have hm (σ) : moment g (E ∪ P σ) =
        ∑ A, g A * (mono A E * ∏ l, A (u (σ l)) (v l)) := by
      refine sum_congr rfl fun A _ => ?_
      rw [← bool_union]
      congr 2
      exact prod_image (hi σ).injOn
    simp only [he,ite_true,hm,mul_sum,Units.smul_def,smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun A _ => ?_
    by_cases ha : g A = 0
    · simp [ha]
    have hr : A.rank ≤ k := hs A ha
    have hdet : (A.submatrix u v).det = 0 := by
      by_contra hn
      have hh := (A.rank_submatrix_le u v).trans hr
      rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at hh
      omega
    have hh := congrArg (fun z => c * (g A * (mono A E * z))) hdet
    simpa only [Matrix.det_apply, Matrix.submatrix_apply, mul_sum, Units.smul_def,
      mul_smul_comm,mul_zero] using hh
  · simp [he]

/-- A least nonzero moment is a homogeneous functional on the square-free ring. -/
theorem sfMinorIdeal_top_implies_detMinDeg (_hmn : m ≤ n) (_hk : k < m)
    (hSF : ∀ E : Edges m n, E.card = k*n+1 → sfMonomial F E ∈ sfMinorIdeal F m n k) :
    ExactDegree (detSet m n k) (n*(m-k)) := by
  refine ⟨?_,determinantal_upper ..⟩
  intro d g hg hn hs
  obtain ⟨E,he⟩ := moment_exists g hn
  obtain ⟨G,hG,hmin⟩ := exists_min_image (univ.filter fun Q => moment g Q ≠ 0) card
    ⟨E,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hne := (mem_filter.mp hG).2
  have hle : G.card ≤ k*n := by
    by_contra! hl
    obtain ⟨Q,hq,hc⟩ := exists_subset_card_eq hl
    have hz := annihilate (dual g G.card) (dual_minor g
      (fun U h => hmin U (mem_filter.mpr ⟨mem_univ _,h⟩)) hs) (sf_upward hq (hSF Q hc))
    exact hne (by simpa [dual,sfMonomial,pair_term] using hz)
  let L (z : Fin m × Fin n) : Mat48 m n →ₗ[F] F :=
    {toFun := fun A => A z.1 z.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  have ht : IsDegLe G.card (fun A : Mat48 m n => mono A G) := by
    change IsDegLe G.card (fun A => ∏ z ∈ G, L z A)
    simpa using deg_prod48 G (fun z A => L z A) (fun _ => 1)
      (fun z _ => isDegLe_linear 1 le_rfl (L z))
  have hh := parity_degree_floor (isDegLe_mul hg ht) hne
  rw [finrank_matrix_fin] at hh
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  nlinarith

theorem detMinDeg_m_sub_2 (hm : 2 ≤ m) (hmn : m ≤ n) :
    ExactDegree (detSet m n (m-2)) (2*n) := by
  rw [show 2*n=n*(m-(m-2)) by rw [show m-(m-2)=2 by omega,mul_comm]]
  exact sfMinorIdeal_top_implies_detMinDeg hmn (by omega)
    fun E h => sfMinorIdeal_k_eq_m_sub_2 m n hm hmn E h.ge

theorem detMinDeg_four_all_k (k : ℕ) (hk : k < 4) :
    ExactDegree (detSet 4 4 k) (4*(4-k)) := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
  · exact determinantal_min_deg_k0 ..
  · exact determinantal_min_deg_k1 _ _ (by decide) le_rfl
  · exact detMinDeg_m_sub_2 (by decide) le_rfl
  · exact determinantal_min_deg_km1 _ _ (by decide) le_rfl

theorem variety_cut_mm_output_non_erasure_sharp_le4 {r : ℕ} (hn : n ≤ 4)
    (q : Fin r → MMInput n → F) (d : Fin r → ℕ) (hd : ∀ i, IsDegLe (d i) (q i))
    (V : Set (MMInput n)) (hV : V = {x | ∀ i, q i x = 0}) (hne : V.Nonempty) :
    n*n ≤ outputDim V + ∑ i, d i := by
  rcases hn.eq_or_lt with rfl | hn
  · subst V
    obtain ⟨x,hx⟩ := hne
    refine mm_support_floor (fun j => 4*(4-j)) ?_ (fun j hj => by rw [← mul_add,Nat.sub_add_cancel hj])
      _ _ (mask_deg q d hd) ⟨x,(mask_ne q x).mpr hx⟩ (fun y => (mask_ne q y).mp)
    intro j hj
    rcases hj.eq_or_lt with rfl|ht
    · simp [DegreeFloor]
    exact (detMinDeg_four_all_k j ht).1
  · exact variety_cut_mm_output_non_erasure_sharp_le3 (by omega) q d hd V hV hne

theorem variety_cut_mm_output_non_erasure_sharp_four {r : ℕ}
    (q : Fin r → MMInput 4 → F) (d : Fin r → ℕ) (hd : ∀ i, IsDegLe (d i) (q i))
    (V : Set (MMInput 4)) (hV : V = {x | ∀ i, q i x = 0}) (hne : V.Nonempty) :
    16 - ∑ i, d i ≤ outputDim V := by
  rw [Nat.sub_le_iff_le_add]
  exact variety_cut_mm_output_non_erasure_sharp_le4 le_rfl q d hd V hV hne

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma dense_zero (φ : R →+* S) (X : Fin n → Fin n → S) (hn : NilSq X)
    (hk : k+2 < n) (ht : SFTop R (n-1) (n-1) k)
    (hm : ∀ u v : Fin (k+2) → Fin n, minor X u v = 0)
    (E : Edges n n) (hd : (k+1)*n < E.card) (he : ∃ i, n ≤ (neighbors E i).card+1) :
    mono X E = 0 := by
  obtain ⟨i,hi⟩ := he
  rw [← one_mul (mono X E)]
  refine zrow_le_one_elimination (A := univ) (B := univ) hn (mem_univ i) (by simp)
    (by simpa) (by simpa) (by simpa) ?_ ?_
  · intro j _
    exact sf_restrict φ X hn (by simp) (by simp) ht
  · intro q z _ _ u v _ _
    rw [hm,mul_zero]

theorem sfMinorIdeal_zrow_or_col (hk : k+2 < n) (ht : SFTop R (n-1) (n-1) k)
    (E : Edges n n) (hd : (k+1)*n < E.card)
    (he : (∃ i, n ≤ (neighbors E i).card+1) ∨
      (∃ j, n ≤ (neighbors (E.image Prod.swap) j).card+1)) :
    sfMonomial R E ∈ sfMinorIdeal R n n (k+1) := by
  rw [q_mem]
  let φ := (Ideal.Quotient.mk (sfMinorIdeal R n n (k+1))).comp (scalarSF R n n)
  let X := qX R n n (k+1)
  rcases he with hi|hj
  · exact dense_zero φ X q_nil hk ht q_minor E hd hi
  have heq : mono (fun i j => X j i) (E.image Prod.swap) = mono X E :=
    prod_image Prod.swap_injective.injOn
  rw [← heq]
  refine dense_zero φ _ (fun _ _ => q_nil ..) hk ht ?_ _
    (by rwa [card_image_of_injective _ Prod.swap_injective]) hj
  intro u v
  exact (Matrix.det_transpose (Matrix.of fun i j => X (v i) (u j))).trans (q_minor v u)

theorem sfMinorIdeal_k_eq_0 (m n : ℕ) : SFTop R m n 0 :=
  sf_of_top (top_zero _ _ _)

theorem detMinDeg_m_sub_1 (hm : 1 ≤ m) (hmn : m ≤ n) :
    ExactDegree (detSet m n (m-1)) n := by
  have h := sfMinorIdeal_top_implies_detMinDeg hmn (show m-1 < m by omega)
    (fun E hE => sfMinorIdeal_k_eq_m_sub_1 hm hmn E hE.ge)
  rwa [show m-(m-1) = 1 by omega,mul_one] at h

theorem detMinDeg_k_eq_1 (hm : 2 ≤ m) (hmn : m ≤ n) :
    ExactDegree (detSet m n 1) (n*(m-1)) :=
  sfMinorIdeal_top_implies_detMinDeg hmn hm
    (fun E hE => sfMinorIdeal_k_eq_1 hm hmn E hE.ge)
