module

public import RhoFloor.Frontier.Track41RectCore

/-!
# Three simultaneous constraints

Use the trace pairing in both orientations, including simultaneous
transposition. This makes it possible to select a separating vector for
a pair of independent matrices even when all their images lie on one line.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track46

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track20
open RhoFloor.Frontier.Track31
open RhoFloor.Frontier.Track37
open RhoFloor.Frontier.Track41

variable {K : Type*} [Field K] {m : ℕ}

abbrev Sq (K : Type*) (m : ℕ) := Matrix (Fin m) (Fin m) K

private lemma shiftMat {n : ℕ} (hn : n = 2 ∨ n = 3) (Y : Sq K n) :
    ∃ Q : Sq K n, IsUnit Q ∧ IsUnit (Y - Q) := by
  obtain ⟨L, R, he⟩ := exists_diag_normal_form Y
  let r := finrank K (LinearMap.range Y.mulVecLin)
  have hr : r ≤ n := (Submodule.finrank_le _).trans (by simp)
  let D : Sq K n := Matrix.of fun i j => if i = j ∧ i.val < r then 1 else 0
  have hd : ∃ Q : Sq K n, IsUnit Q ∧ IsUnit (D - Q) := by
    unfold D
    rcases hn with rfl | rfl
    · interval_cases r
      · refine ⟨1, isUnit_one, ?_⟩
        simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
      · refine ⟨!![0, 1; 1, 0], ?_, ?_⟩ <;>
          simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; norm_num [Matrix.vecHead, Matrix.vecTail]
      · refine ⟨!![0, 1; 1, 1], ?_, ?_⟩ <;>
          simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; norm_num [Matrix.vecHead, Matrix.vecTail]
    · interval_cases r
      · refine ⟨1, isUnit_one, ?_⟩
        simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
      · refine ⟨!![0, 1, 0; 1, 0, 0; 0, 0, 1], ?_, ?_⟩ <;>
          simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]; norm_num [Matrix.vecHead, Matrix.vecTail]
      · refine ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], ?_, ?_⟩ <;>
          simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]; norm_num [Matrix.vecHead, Matrix.vecTail]
      · refine ⟨!![0, 1, 0; 0, 0, 1; 1, 1, 0], ?_, ?_⟩ <;>
          simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]; norm_num [Matrix.vecHead, Matrix.vecTail]
  obtain ⟨Q, hQ, hD⟩ := hd
  have hi : IsUnit (R⁻¹).1ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact (R⁻¹).isUnit
  refine ⟨(L⁻¹).1 * Q * (R⁻¹).1ᵀ, ((L⁻¹).isUnit.mul hQ).mul hi, ?_⟩
  have h := ((L⁻¹).isUnit.mul hD).mul hi
  rw [Matrix.mul_sub, Matrix.sub_mul, show D = _ from he.symm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, L.inv_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
    R.inv_mul, Matrix.transpose_one, Matrix.mul_one] at h
  exact h

private lemma shiftFamily {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {n : ℕ} (hn : n = 2 ∨ n = 3) (hd : n ≤ finrank K V) (y : Fin n → V) :
    ∃ q : Fin n → V, LinearIndependent K q ∧ LinearIndependent K (fun i => y i - q i) := by
  let e := (Module.finBasis K V).equivFun
  let f : V →ₗ[K] (Fin n → K) :=
    { toFun := fun x i => e x (Fin.castLE hd i)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hs : Function.Surjective f := by
    intro v
    refine ⟨e.symm (fun j => if h : j.val < n then v ⟨j.val, h⟩ else 0), ?_⟩
    ext i
    simp [f]
  obtain ⟨Q, hQ, hD⟩ := shiftMat hn (Matrix.of fun i => f (y i))
  choose q hq using fun i => hs (Q i)
  refine ⟨q, ?_, ?_⟩
  · have h : LinearIndependent K (f ∘ q) := by
      rw [show f ∘ q = Q.row from funext hq]
      exact Matrix.linearIndependent_rows_of_isUnit hQ
    exact h.of_comp f
  · have h : LinearIndependent K (f ∘ fun i => y i - q i) := by
      rw [show (f ∘ fun i => y i - q i) = (Matrix.of (fun i => f (y i)) - Q).row from
        funext fun i => by simp [hq, Matrix.row]; rfl]
      exact Matrix.linearIndependent_rows_of_isUnit hD
    exact h.of_comp f

theorem exists_li_triple_shift_li {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hd : 3 ≤ finrank K V) (y : Fin 3 → V) :
    ∃ q : Fin 3 → V, LinearIndependent K q ∧ LinearIndependent K (fun i => y i - q i) :=
  shiftFamily (Or.inr rfl) hd y

private lemma rank1_transvection_unit {K : Type*} [Field K] {m : ℕ}
    (u v : Fin m → K) (hvu : dotProduct v u = 0) :
    ∃ T : Units (Matrix (Fin m) (Fin m) K),
      T.1 = 1 + Matrix.of (fun i j => u i * v j) ∧
      (T⁻¹).1 = 1 - Matrix.of (fun i j => u i * v j) := by
  let N : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => u i * v j
  have hN2 : N * N = 0 := by
    ext i j; simp only [N, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    calc ∑ l : Fin m, u i * v l * (u l * v j)
        = u i * dotProduct v u * v j := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hvu, mul_zero, zero_mul]
  let T : Units (Matrix (Fin m) (Fin m) K) :=
    { val := 1 + N, inv := 1 - N
      val_inv := by rw [mul_sub, add_mul, add_mul, mul_one, one_mul, mul_one, hN2, add_zero, add_sub_cancel_right]
      inv_val := by rw [sub_mul, mul_add, mul_add, mul_one, one_mul, mul_one, hN2, add_zero, add_sub_cancel_right] }
  exact ⟨T, rfl, rfl⟩

theorem trace_inv_add_trace_codim3_of_li_transvection (A B : Fin 3 → Sq K m)
    (P : Units (Sq K m)) (u : Fin m → K)
    (hli : LinearIndependent K (Fin.cons u (fun i => (B i * P.1 - (P⁻¹).1 * A i) *ᵥ u)))
    (c : Fin 3 → K) :
    ∃ Q : Units (Sq K m), ∀ i, (A i * (Q⁻¹).1 + B i * Q.1).trace = c i := by
  obtain ⟨v, hv⟩ := dot_surj_of_li _ hli
    (Fin.cons 0 (fun i => c i - (A i * (P⁻¹).1 + B i * P.1).trace))
  have hvu : dotProduct v u = 0 := by rw [dotProduct_comm]; simpa using hv 0
  obtain ⟨T, hT, hTinv⟩ := rank1_transvection_unit u v hvu
  let N : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => u i * v j
  have htr_N : ∀ X : Matrix (Fin m) (Fin m) K, (X * N).trace = dotProduct (X *ᵥ u) v := fun X => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, N, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have htr_shift : ∀ A B : Matrix (Fin m) (Fin m) K,
      (A * ((P * T)⁻¹).1 + B * (P * T).1).trace =
        (A * (P⁻¹).1 + B * P.1).trace + dotProduct ((B * P.1 - (P⁻¹).1 * A) *ᵥ u) v := fun A B => by
    have h1 : ((P * T)⁻¹).1 = (1 - N) * (P⁻¹).1 := by
      change (T⁻¹ * P⁻¹).1 = _; rw [Units.val_mul, hTinv]
    have h2 : (P * T).1 = P.1 * (1 + N) := by rw [Units.val_mul, hT]
    rw [h1, h2, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add]
    have hcyc : (A * (N * (P⁻¹).1)).trace = (((P⁻¹).1 * A) * N).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    rw [hcyc, ← Matrix.mul_assoc B P.1 N, htr_N, htr_N, Matrix.sub_mulVec, sub_dotProduct]; ring
  refine ⟨P * T, fun i => ?_⟩
  have h : dotProduct ((B i * P.1 - (P⁻¹).1 * A i) *ᵥ u) v =
      c i - (A i * (P⁻¹).1 + B i * P.1).trace := hv i.succ
  rw [htr_shift, h]; ring

private lemma cons_mod {V : Type*} [AddCommGroup V] [Module K V] {k : ℕ}
    {u : V} (hu : u ≠ 0) {H : Submodule K V} (hH : u ∈ H)
    {f : Fin k → V} (h : LinearIndependent K (H.mkQ ∘ f)) :
    LinearIndependent K (Fin.cons u f) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_succ, Fin.cons_zero] at hg
  simp only [Fin.cons_succ] at hg
  have he := congrArg H.mkQ hg
  have hu0 : H.mkQ u = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hH
  simp only [map_add, map_smul, hu0, smul_zero, zero_add, map_sum, map_zero] at he
  have hz := Fintype.linearIndependent_iff.mp h (fun i => g i.succ) he
  simp only [hz, zero_smul, Finset.sum_const_zero, add_zero] at hg
  exact Fin.cases ((smul_eq_zero.mp hg).resolve_right hu) hz

private lemma shifted_mod {n : ℕ} (hn : n = 2 ∨ n = 3)
    (H : Submodule K (Fin m → K)) (h : n + finrank K H ≤ m)
    (y : Fin n → (Fin m → K)) :
    ∃ z : Fin n → (Fin m → K), LinearIndependent K (H.mkQ ∘ z) ∧
      LinearIndependent K (H.mkQ ∘ fun i => y i - z i) := by
  have hd := H.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun] at hd
  obtain ⟨q, hq, hr⟩ := shiftFamily (K := K) hn
    (show n ≤ finrank K ((Fin m → K) ⧸ H) by omega) (H.mkQ ∘ y)
  choose z hz using fun i => H.mkQ_surjective (q i)
  exact ⟨z, by rwa [show H.mkQ ∘ z = q from funext hz], by
    simpa only [Function.comp_def, map_sub, hz] using hr⟩

section Pencils

variable {E : Type*} [AddCommGroup E] [Module K E]
    (A B : E →ₗ[K] Sq K m) (c : E →ₗ[K] K)

private def TraceHit (A B : E →ₗ[K] Sq K m) (c : E →ₗ[K] K) : Prop :=
  ∃ P : Units (Sq K m), ∀ x, (A x * (P⁻¹).1 + B x * P.1).trace = c x

private lemma trace_lift (hd : finrank K E = 3) (v : Fin 3 → E)
    (hv : LinearIndependent K v)
    (h : ∃ P : Units (Sq K m), ∀ i, (A (v i) * (P⁻¹).1 + B (v i) * P.1).trace = c (v i)) :
    TraceHit A B c := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun x => ?_⟩
  have hx : x ∈ span K (Set.range v) := by
    rw [hv.span_eq_top_of_card_eq_finrank (by simp [hd])]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hP i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, Matrix.add_mul, Matrix.add_mul, add_add_add_comm,
      Matrix.trace_add, hx, hy]
  | smul a x _ hx =>
    rw [map_smul, map_smul, map_smul, Matrix.smul_mul, Matrix.smul_mul, ← smul_add,
      Matrix.trace_smul, hx]

private lemma full_eval (hd : finrank K E = 3) (hm : 4 ≤ m)
    (v : Fin 3 → E) (u : Fin m → K)
    (he : LinearIndependent K (fun i => A (v i) *ᵥ u)) :
    TraceHit A B c := by
  have hu : u ≠ 0 := fun h => he.ne_zero 0 (by simp [h])
  apply trace_lift A B c hd v (he.of_comp ((evalMatRight u).comp A))
  let x := fun i => A (v i) *ᵥ u
  obtain ⟨w, hw⟩ : ∃ w, w ∉ span K (Set.range x) := by
    by_contra! h
    have hdim := finrank_span_eq_card he
    rw [Submodule.eq_top_iff'.mpr h, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hdim
    omega
  let H := span K ({u} : Set (Fin m → K))
  have huH : u ∈ H := Submodule.subset_span rfl
  obtain ⟨z, hz, hy⟩ := shifted_mod (Or.inr rfl) H
    (by have : finrank K H ≤ 1 := finrank_span_singleton_le1 u; omega)
    (fun i => B (v i) *ᵥ w)
  obtain ⟨Q, hQ⟩ := exists_unit_mapping_li hm (Fin.cons w x) (Fin.cons u z)
    (he.finCons hw) (cons_mod hu huH hz)
  have hw' : Q.1 *ᵥ w = u := hQ 0
  have hh : (Q⁻¹).1 *ᵥ u = w := by
    rw [← hw', Matrix.mulVec_mulVec, Q.inv_mul, Matrix.one_mulVec]
  apply trace_inv_add_trace_codim3_of_li_transvection (fun i => A (v i)) (fun i => B (v i)) Q⁻¹ u
    _ (fun i => c (v i))
  have hq : ∀ i, Q.1 *ᵥ (A (v i) *ᵥ u) = z i := fun i => hQ i.succ
  simp only [inv_inv, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hh, hq]
  exact cons_mod hu huH hy

private lemma cons_pair_mod {V : Type*} [AddCommGroup V] [Module K V]
    {u v : V} (huv : LinearIndependent K ![u, v]) {H : Submodule K V}
    (hu : u ∈ H) (hv : v ∈ H) {f : Fin 2 → V}
    (h : LinearIndependent K (H.mkQ ∘ f)) :
    LinearIndependent K (Fin.cons u (Fin.cons v f)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_succ, Fin.cons_zero] at hg
  simp only [Fin.cons_succ] at hg
  rw [Fin.sum_univ_succ, Fin.cons_zero] at hg
  simp only [Fin.cons_succ] at hg
  have he := congrArg H.mkQ hg
  have hu0 : H.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hu
  have hv0 : H.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
  simp only [map_add, map_smul, hu0, hv0, smul_zero, zero_add, map_sum, map_zero] at he
  have hz := Fintype.linearIndependent_iff.mp h (fun i => g i.succ.succ) he
  simp only [hz, zero_smul, Finset.sum_const_zero, add_zero] at hg
  have h0 := Fintype.linearIndependent_iff.mp huv ![g 0, g 1] (by simpa using hg)
  exact Fin.cases (h0 0) (Fin.cases (h0 1) hz)

private lemma two_eval (hd : finrank K E = 3) (hm : 4 ≤ m)
    (v : Fin 2 → E) (t : E) (u : Fin m → K)
    (he : LinearIndependent K (fun i => A (v i) *ᵥ u))
    (ht : A t *ᵥ u = 0)
    (hb : ∃ w, B t *ᵥ w ∉ span K ({u} : Set (Fin m → K))) :
    TraceHit A B c := by
  let x := fun i => A (v i) *ᵥ u
  have hu : u ≠ 0 := fun h => he.ne_zero 0 (by simp [h])
  let S := span K ({u} : Set (Fin m → K))
  obtain ⟨w, hw, hw'⟩ := not_mem_two_proper_subspaces (span K (Set.range x))
    (S.comap (B t).mulVecLin) (by
      intro h
      have he' : finrank K (span K (Set.range x)) = 2 := by rw [finrank_span_eq_card he, Fintype.card_fin]
      rw [h, finrank_top, Module.finrank_fin_fun] at he'; omega)
    (by intro h; obtain ⟨w, hw⟩ := hb; exact hw (show w ∈ S.comap (B t).mulVecLin by rw [h]; trivial))
  let b := B t *ᵥ w
  have hub : LinearIndependent K ![u, b] := li_two_of_not_smul hu fun a ha =>
    hw' (Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩)
  have ht0 : t ≠ 0 := fun h => hub.ne_zero 1 (by simp [b, h])
  have hvt : LinearIndependent K (Fin.cons t v) := by
    apply (show LinearIndependent K v from he.of_comp ((evalMatRight u).comp A)).finCons
    intro ht'
    obtain ⟨g, hg⟩ := (mem_span_range_iff_exists_fun K).mp ht'
    have hh := congrArg ((evalMatRight u).comp A) hg
    rw [map_sum] at hh
    simp only [map_smul, LinearMap.comp_apply] at hh
    have h0 := Fintype.linearIndependent_iff.mp he g (hh.trans ht)
    exact ht0 (by rw [← hg]; simp [h0])
  apply trace_lift A B c hd _ hvt
  let H := span K (Set.range ![u, b])
  have huH : u ∈ H := subset_span ⟨0, rfl⟩
  have hbH : b ∈ H := subset_span ⟨1, rfl⟩
  have hH : finrank K H = 2 := by rw [finrank_span_eq_card hub, Fintype.card_fin]
  obtain ⟨z, hz, hy⟩ := shifted_mod (Or.inl rfl) H (by omega) (fun i => B (v i) *ᵥ w)
  obtain ⟨Q, hQ⟩ := exists_unit_mapping_li (by omega : 3 ≤ m) (Fin.cons w x) (Fin.cons u z)
    (he.finCons hw) (cons_mod hu huH hz)
  have hw' : Q.1 *ᵥ w = u := hQ 0
  have hh : (Q⁻¹).1 *ᵥ u = w := by
    rw [← hw', Matrix.mulVec_mulVec, Q.inv_mul, Matrix.one_mulVec]
  refine trace_inv_add_trace_codim3_of_li_transvection (A ∘ Fin.cons t v) (B ∘ Fin.cons t v)
    Q⁻¹ u ?_ (c ∘ Fin.cons t v)
  have hq : ∀ i, Q.1 *ᵥ (A (v i) *ᵥ u) = z i := fun i => hQ i.succ
  simp only [inv_inv, Function.comp_apply, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hh]
  convert cons_pair_mod hub huH hbH hy using 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Fin.cons_succ]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [ht, b]
  · simp [hq]

end Pencils

private lemma dep_line {V : Type*} [AddCommGroup V] [Module K V] {u v : V} (hu : u ≠ 0)
    (h : ¬ LinearIndependent K ![u, v]) : v ∈ span K ({u} : Set V) := by
  by_contra hn
  exact h (li_two_of_not_smul hu fun c hc => hn (mem_span_singleton.mpr ⟨c, hc.symm⟩))

private lemma not_both_in_line {u v w : Fin m → K} (h : LinearIndependent K ![u,v])
    (hu : u ∈ span K ({w} : Set (Fin m → K)))
    (hv : v ∈ span K ({w} : Set (Fin m → K))) : False := by
  have hle : span K (Set.range ![u,v]) ≤ span K ({w} : Set (Fin m → K)) := by
    rw [span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact hu
    · exact hv
  have hh := (Submodule.finrank_mono hle).trans (finrank_span_singleton_le1 w)
  rw [finrank_span_eq_card h, Fintype.card_fin] at hh; omega

/-- The quadratic minor of a pair cannot be supported on a single line.
Use its third finite difference, which also vanishes in characteristic two. -/
private lemma pair_off_line (hm : 3 ≤ m) (A D : Sq K m) (b : Fin m → K) (hb : b ≠ 0)
    (h : ∃ u, LinearIndependent K ![A *ᵥ u, D *ᵥ u]) :
    ∃ u, LinearIndependent K ![A *ᵥ u, D *ᵥ u] ∧ b ∉ span K ({u} : Set (Fin m → K)) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨s, hs⟩ := dot_surj_of_li _ hu ![1,0]
  obtain ⟨t, ht⟩ := dot_surj_of_li _ hu ![0,1]
  let q := fun x => dotProduct (A *ᵥ x) s * dotProduct (D *ᵥ x) t -
    dotProduct (A *ᵥ x) t * dotProduct (D *ᵥ x) s
  have hq : q u = 1 := by
    have h0 : dotProduct (A *ᵥ u) s = 1 := hs 0
    have h1 : dotProduct (D *ᵥ u) t = 1 := ht 1
    have h2 : dotProduct (A *ᵥ u) t = 0 := ht 0
    simp [q, h0, h1, h2]
  let H := span K ({b} : Set (Fin m → K))
  by_contra! hbad
  have hz : ∀ x, x ∉ H → q x = 0 := by
    intro x hx
    by_cases ha : A *ᵥ x = 0
    · simp [q, ha]
    have hn : ¬ LinearIndependent K ![A *ᵥ x, D *ᵥ x] := by
      intro hl
      obtain ⟨c, hc⟩ := mem_span_singleton.mp (hbad x hl)
      have hc0 : c ≠ 0 := fun h0 => hb (by rw [← hc, h0, zero_smul])
      exact hx (mem_span_singleton.mpr ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩)
    obtain ⟨c, hc⟩ := mem_span_singleton.mp (dep_line ha hn)
    simp only [q, ← hc, smul_dotProduct, smul_eq_mul]
    ring
  have huH : u ∈ H := by by_contra hn; exact one_ne_zero (hq.symm.trans (hz u hn))
  have hdim : finrank K H ≤ 1 := finrank_span_singleton_le1 b
  obtain ⟨v, hv⟩ : ∃ v, v ∉ H := by
    by_contra! he; rw [eq_top_iff'.mpr he, finrank_top, Module.finrank_fin_fun] at hdim; omega
  let S := H ⊔ span K ({v} : Set (Fin m → K))
  obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
    by_contra! he
    have hh := Submodule.finrank_sup_add_finrank_inf_eq H (span K ({v} : Set (Fin m → K)))
    rw [show H ⊔ span K ({v} : Set (Fin m → K)) = ⊤ from eq_top_iff'.mpr he,
      finrank_top, Module.finrank_fin_fun] at hh
    have := finrank_span_singleton_le1 (K := K) v
    omega
  have hw' : w ∉ H := fun h => hw (mem_sup_left h)
  have hvw : v + w ∉ H := fun h =>
    hw (by simpa using (S.sub_mem (mem_sup_left h) (mem_sup_right (subset_span (show v ∈ ({v} : Set _) from rfl)))))
  have hplus : ∀ x, x ∉ H → u + x ∉ H := fun x hx h => hx (by simpa using H.sub_mem h huH)
  have hid : q u = q (u + (v + w)) - q (u + v) - q (u + w) - q (v + w) + q v + q w + 2 * q u := by
    simp only [q, Matrix.mulVec_add, add_dotProduct]
    ring
  rw [hz _ (hplus _ hvw), hz _ (hplus _ hv), hz _ (hplus _ hw'), hz _ hvw,
    hz _ hv, hz _ hw', hq] at hid
  exact one_ne_zero (by linear_combination -hid : (1 : K) = 0)

private lemma tr_pair (A D : Sq K m) (hli : LinearIndependent K ![A,D])
    (h : ¬ ∃ u, LinearIndependent K ![A *ᵥ u, D *ᵥ u]) :
    ∃ u, LinearIndependent K ![Aᵀ *ᵥ u, Dᵀ *ᵥ u] := by
  obtain ⟨a, w, z, ha, hwz, rfl, rfl⟩ := rank_one_rigidity_pair A D hli (not_exists.mp h)
  obtain ⟨u, hu⟩ := dot_surj_of_li ![a] (li_singleton ha) ![1]
  have h1 : dotProduct a u = 1 := hu 0
  have he (y : Fin m → K) : (Matrix.of fun i j => a i * y j)ᵀ *ᵥ u = y := by
    ext j
    change (∑ i, a i * y j * u i) = y j
    calc
      _ = y j * dotProduct a u := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [h1, mul_one]
  exact ⟨u, by rw [he, he]; exact hwz⟩

section Selection

variable {E : Type*} [AddCommGroup E] [Module K E]
    (A B : E →ₗ[K] Sq K m) (c : E →ₗ[K] K)

def Good (A : E →ₗ[K] Sq K m) (u : Fin m → K) : Prop :=
  ∃ x y, LinearIndependent K ![A x *ᵥ u, A y *ᵥ u]

private lemma good_translate {u : Fin m → K} (hu : Good A u) {t : E} (ht : A t *ᵥ u = 0)
    (v : Fin m → K) (hv : A t *ᵥ v ≠ 0) : Good A v ∨ Good A (u + v) := by
  by_contra! h
  obtain ⟨x, y, hxy⟩ := hu
  have hh (z : E) : A z *ᵥ u ∈ span K ({A t *ᵥ v} : Set (Fin m → K)) := by
    have h1 := dep_line hv (show ¬ LinearIndependent K ![A t *ᵥ v, A z *ᵥ v] from
      fun h' => h.1 ⟨_, _, h'⟩)
    have h2 : ¬ LinearIndependent K ![A t *ᵥ (u + v), A z *ᵥ (u + v)] :=
      fun h' => h.2 ⟨_, _, h'⟩
    rw [Matrix.mulVec_add, ht, zero_add] at h2
    simpa only [Matrix.mulVec_add, add_sub_cancel_right] using
      Submodule.sub_mem _ (dep_line hv h2) h1
  exact not_both_in_line hxy (hh x) (hh y)

theorem no_constant_kernel_rank2_triple (hg : ∃ u, Good A u) (t : E) (ht : A t ≠ 0) :
    ∃ v, Good A v ∧ A t *ᵥ v ≠ 0 := by
  obtain ⟨u, hu⟩ := hg
  by_cases h : A t *ᵥ u = 0
  · obtain ⟨v, hv⟩ := exists_mulVec_ne_zero ht
    rcases good_translate A hu h v hv with h' | h'
    · exact ⟨v, h', hv⟩
    · exact ⟨_, h', by rwa [Matrix.mulVec_add, h, zero_add]⟩
  exact ⟨u, hu, h⟩

theorem rank2_triple_good_span_top (hg : ∃ u, Good A u)
    (hk : ∀ u, Good A u → ∃ t, A t ≠ 0 ∧ A t *ᵥ u = 0) :
    span K {u | Good A u} = ⊤ := by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨t, ht, he⟩ := hk u hu
  let H := span K {u | Good A u}
  by_contra hn
  obtain ⟨v, hv, hv'⟩ := not_mem_two_proper_subspaces H (LinearMap.ker (A t).mulVecLin)
    hn (by
      intro h
      obtain ⟨w, hw⟩ := exists_mulVec_ne_zero ht
      exact hw (show w ∈ LinearMap.ker (A t).mulVecLin by rw [h]; trivial))
  rcases good_translate A hu he v hv' with h | h
  · exact hv (subset_span h)
  · exact hv (by simpa using H.sub_mem (subset_span h) (subset_span hu))

private def trMap (A : E →ₗ[K] Sq K m) : E →ₗ[K] Sq K m :=
  (Matrix.transposeLinearEquiv _ _ K K).toLinearMap.comp A

private lemma hit_transpose (h : TraceHit (trMap A) (trMap B) c) : TraceHit A B c := by
  obtain ⟨P, hP⟩ := h
  let Q : Units (Sq K m) := ⟨P.1ᵀ, (P⁻¹).1ᵀ,
    by rw [← Matrix.transpose_mul, P.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one]⟩
  refine ⟨Q, fun x => ?_⟩
  have he (X Y : Sq K m) : (X * Yᵀ).trace = (Xᵀ * Y).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]
  change (A x * (P⁻¹).1ᵀ + B x * P.1ᵀ).trace = _
  rw [Matrix.trace_add, he, he, ← Matrix.trace_add]
  exact hP x

private lemma hit_swap (h : TraceHit B A c) : TraceHit A B c := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P⁻¹, fun x => by rw [inv_inv, add_comm]; exact hP x⟩

private lemma hit_pure (hd : finrank K E = 3) [FiniteDimensional K E] (hm : 4 ≤ m)
    (ha : A = 0) (hb : Function.Injective B) : TraceHit A B c := by
  let v := Module.finBasisOfFinrankEq K E hd
  have hli : LinearIndependent K (fun i => (B (v i))ᵀ) :=
    (v.linearIndependent.map' B (LinearMap.ker_eq_bot.mpr hb)).map'
      (Matrix.transposeLinearEquiv _ _ K K).toLinearMap (LinearEquiv.ker _)
  obtain ⟨P, hP⟩ := glm_hits_codim_lt_m m hm _ hli (fun i => c (v i))
  apply trace_lift A B c hd _ v.linearIndependent
  refine ⟨P, fun i => ?_⟩
  rw [ha, LinearMap.zero_apply, Matrix.zero_mul, zero_add, ← hP]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matDot, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma eval_or_kernel (hd : finrank K E = 3) (hm : 4 ≤ m)
    (hn : ¬ TraceHit A B c) {u : Fin m → K}
    (v : Fin 2 → E) (hv : LinearIndependent K (fun i => A (v i) *ᵥ u))
    {t : E} (ht : t ∉ span K (Set.range v)) :
    ∃ t', t' ≠ 0 ∧ A t' *ᵥ u = 0 ∧ (∀ w, B t' *ᵥ w ∈ span K ({u} : Set (Fin m → K))) ∧
      ∃ y ∈ span K (Set.range v), t' = t - y := by
  have hm' : A t *ᵥ u ∈ span K (Set.range fun i => A (v i) *ᵥ u) := by
    by_contra h
    apply hn
    apply full_eval A B c hd hm (Fin.cons t v) u
    convert hv.finCons h using 1
    funext i; refine Fin.cases rfl (fun j => ?_) i; simp
  obtain ⟨g, hg⟩ := (mem_span_range_iff_exists_fun K).mp hm'
  let y := ∑ i, g i • v i
  have hy : y ∈ span K (Set.range v) := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hz : A (t - y) *ᵥ u = 0 := by
    rw [map_sub, Matrix.sub_mulVec, sub_eq_zero]
    simpa only [y, map_sum, map_smul, Matrix.sum_mulVec, Matrix.smul_mulVec] using hg.symm
  refine ⟨t - y, sub_ne_zero.mpr (fun h => ht (h.symm ▸ hy)), hz, ?_, y, hy, rfl⟩
  intro w
  by_contra h
  exact hn (two_eval A B c hd hm v _ u hv hz ⟨w, h⟩)

private lemma eval_pair (x y : E) (u : Fin m → K)
    (h : LinearIndependent K ![A x *ᵥ u, A y *ᵥ u]) :
    LinearIndependent K (fun i => A (![x,y] i) *ᵥ u) := by
  convert h using 1; funext i; fin_cases i <;> rfl

private lemma pair_hit_aux (hd : finrank K E = 3) (hm : 4 ≤ m) (x y t : E)
    (hb : B t ≠ 0) (hp : A t = 0 ∨ (B x = 0 ∧ B y = 0))
    (h : ∃ u, LinearIndependent K ![A x *ᵥ u, A y *ᵥ u]) :
    TraceHit A B c := by
  obtain ⟨w, hw⟩ := exists_mulVec_ne_zero hb
  obtain ⟨u, hu, hu'⟩ := pair_off_line (by omega) _ _ _ hw h
  have hv := eval_pair A x y u hu
  rcases hp with ht | ⟨hx, hy⟩
  · exact two_eval A B c hd hm _ t u hv (by rw [ht, Matrix.zero_mulVec]) ⟨w, hu'⟩
  by_contra hn
  have hle : span K (Set.range ![x,y]) ≤ LinearMap.ker B := by
    rw [span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact hx
    · exact hy
  obtain ⟨t', _, _, h', a, ha, rfl⟩ :=
    eval_or_kernel A B c hd hm hn _ hv (t := t) (fun h => hb (hle h))
  have h0 : B a = 0 := hle ha
  apply hu'
  simpa only [map_sub, h0, sub_zero] using h' w

private lemma pair_hit (hd : finrank K E = 3) (hm : 4 ≤ m) (x y t : E)
    (hb : B t ≠ 0) (hp : A t = 0 ∨ (B x = 0 ∧ B y = 0))
    (hli : LinearIndependent K ![A x, A y]) : TraceHit A B c := by
  by_cases h : ∃ u, LinearIndependent K ![A x *ᵥ u, A y *ᵥ u]
  · exact pair_hit_aux A B c hd hm x y t hb hp h
  apply hit_transpose
  apply pair_hit_aux (trMap A) (trMap B) c hd hm x y t
  · change (B t)ᵀ ≠ 0
    simpa using hb
  · change (A t)ᵀ = 0 ∨ ((B x)ᵀ = 0 ∧ (B y)ᵀ = 0)
    simpa using hp
  · exact tr_pair _ _ hli h

private lemma pair_in_range [FiniteDimensional K E] (ha : 2 ≤ finrank K (LinearMap.range A)) :
    ∃ x y, LinearIndependent K ![A x, A y] := by
  let b := Module.finBasis K (LinearMap.range A)
  let e : Fin 2 → Fin (finrank K (LinearMap.range A)) := Fin.castLE ha
  have hl := (b.linearIndependent.comp e (Fin.castLE_injective ha)).map'
    (LinearMap.range A).subtype (Submodule.ker_subtype _)
  obtain ⟨x, hx⟩ := (b (e 0)).2
  obtain ⟨y, hy⟩ := (b (e 1)).2
  refine ⟨x, y, ?_⟩
  rw [hx, hy]
  convert hl using 1
  funext i; fin_cases i <;> rfl

private lemma noninj_hit [FiniteDimensional K E] (hd : finrank K E = 3) (hm : 4 ≤ m)
    (hi : ∀ t, A t = 0 → B t = 0 → t = 0)
    (hn : ¬ Function.Injective A) : TraceHit A B c := by
  by_cases ha : A = 0
  · exact hit_pure A B c hd hm ha ((injective_iff_map_eq_zero _).mpr fun t ht =>
      hi t (by simp [ha]) ht)
  by_cases h : 2 ≤ finrank K (LinearMap.range A)
  · obtain ⟨x, y, hxy⟩ := pair_in_range A h
    rw [injective_iff_map_eq_zero] at hn
    push Not at hn
    obtain ⟨t, ht, hne⟩ := hn
    exact pair_hit A B c hd hm x y t (fun he => hne (hi t ht he)) (Or.inl ht) hxy
  let D := B.comp (LinearMap.ker A).subtype
  have hinj : Function.Injective D := (injective_iff_map_eq_zero _).mpr fun t ht =>
    Subtype.ext (hi t t.2 ht)
  have hr := LinearMap.finrank_range_add_finrank_ker D
  rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot] at hr
  have := LinearMap.finrank_range_add_finrank_ker A
  obtain ⟨x, y, hxy⟩ := pair_in_range D (by omega)
  obtain ⟨t, ht⟩ : ∃ t, A t ≠ 0 := by
    by_contra! h0; exact ha (LinearMap.ext h0)
  exact hit_swap A B c (pair_hit B A c hd hm x y t ht (Or.inr ⟨x.2,y.2⟩) hxy)

private lemma inj_hit_aux [FiniteDimensional K E] (hd : finrank K E = 3) (hm : 4 ≤ m)
    (ha : Function.Injective A) (hb : Function.Injective B)
    (hg : ∃ u, Good A u) : TraceHit A B c := by
  by_contra hn
  have hk : ∀ u, Good A u → ∃ t, t ≠ 0 ∧ A t *ᵥ u = 0 ∧
      ∀ w, B t *ᵥ w ∈ span K ({u} : Set (Fin m → K)) := by
    intro u hu
    obtain ⟨x, y, hxy⟩ := hu
    have hv := eval_pair A x y u hxy
    have hli : LinearIndependent K ![x,y] := hv.of_comp ((evalMatRight u).comp A)
    obtain ⟨t, ht⟩ : ∃ t, t ∉ span K (Set.range ![x,y]) := by
      by_contra! hh
      have hr := finrank_span_eq_card hli
      rw [eq_top_iff'.mpr hh, finrank_top, hd, Fintype.card_fin] at hr
      omega
    obtain ⟨a, hne, he, hw, _⟩ := eval_or_kernel A B c hd hm hn _ hv ht
    exact ⟨a, hne, he, hw⟩
  have htop := rank2_triple_good_span_top A hg fun u hu => by
    obtain ⟨t, ht, he, _⟩ := hk u hu
    exact ⟨t, fun h => ht (ha (h.trans (map_zero _).symm)), he⟩
  obtain ⟨H, hH, hh⟩ := row_filtration_hitting_subspace (LinearMap.range (trMap B))
  have hle : span K {u | Good A u} ≤ H := by
    rw [span_le]
    intro u hu
    obtain ⟨t, ht, _, hw⟩ := hk u hu
    have ht' : B t ≠ 0 := fun he => ht (hb (he.trans (map_zero _).symm))
    obtain ⟨j, hj, hj'⟩ := hh (B t)ᵀ ⟨t, rfl⟩ (by simpa using ht')
    have hmem : (B t)ᵀ j ∈ span K ({u} : Set (Fin m → K)) := by
      have := hw (Pi.single j 1)
      rw [Matrix.mulVec_single_one] at this
      exact this
    obtain ⟨a, ha'⟩ := mem_span_singleton.mp hmem
    have ha0 : a ≠ 0 := fun he => hj (by rw [← ha', he, zero_smul])
    change u ∈ H
    simpa only [← ha', inv_smul_smul₀ ha0] using H.smul_mem a⁻¹ hj'
  rw [htop, top_le_iff] at hle
  rw [hle, finrank_top, Module.finrank_fin_fun] at hH
  exact (show ¬m ≤ 3 by omega) (hH.trans ((LinearMap.finrank_range_le (trMap B)).trans hd.le))

private lemma trace_all [FiniteDimensional K E] (hd : finrank K E = 3) (hm : 4 ≤ m)
    (hi : ∀ t, A t = 0 → B t = 0 → t = 0) : TraceHit A B c := by
  by_cases ha : Function.Injective A
  · by_cases hb : Function.Injective B
    · have hr := LinearMap.finrank_range_add_finrank_ker A
      rw [LinearMap.ker_eq_bot.mpr ha, finrank_bot] at hr
      obtain ⟨x, y, hxy⟩ := pair_in_range A (by omega)
      by_cases h : ∃ u, LinearIndependent K ![A x *ᵥ u, A y *ᵥ u]
      · obtain ⟨u, hu⟩ := h
        exact inj_hit_aux A B c hd hm ha hb ⟨u, x, y, hu⟩
      obtain ⟨u, hu⟩ := tr_pair _ _ hxy h
      have hiT : ∀ D : E →ₗ[K] Sq K m, Function.Injective D → Function.Injective (trMap D) :=
        fun _ h => Matrix.transpose_injective.comp h
      exact hit_transpose A B c (inj_hit_aux _ _ c hd hm (hiT A ha) (hiT B hb) ⟨u,x,y,hu⟩)
    exact hit_swap A B c (noninj_hit B A c hd hm (fun t h g => hi t g h) hb)
  exact noninj_hit A B c hd hm hi ha

end Selection

private def combine {V : Type*} [AddCommGroup V] [Module K V] (v : Fin 3 → V) :
    (Fin 3 → K) →ₗ[K] V :=
  { toFun := fun x => ∑ i, x i • v i
    map_add' := fun _ _ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_smul, Finset.smul_sum,
      smul_eq_mul, RingHom.id_apply] }

private lemma joint (A B : Fin 3 → Sq K m) (hli : LinearIndependent K (fun i => (A i,B i)))
    (x : Fin 3 → K) (hx : combine A x = 0) (hy : combine B x = 0) : x = 0 :=
  funext (Fintype.linearIndependent_iff.mp hli x (Prod.ext
    (by simpa only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, combine, LinearMap.coe_mk, AddHom.coe_mk] using hx)
    (by simpa only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero, combine, LinearMap.coe_mk, AddHom.coe_mk] using hy)))

private lemma combine_single {V : Type*} [AddCommGroup V] [Module K V] (v : Fin 3 → V)
    (i : Fin 3) : combine v (Pi.single i (1 : K)) = v i := by
  change ∑ j, (Pi.single i (1 : K) : Fin 3 → K) j • v j = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- Simultaneous inverse and forward traces over an arbitrary field.
Transposing the pencil handles common-image and two-pure rank-one cases. -/
theorem trace_inv_add_trace_codim3_surjective_glm (hm : 4 ≤ m)
    (A B : Fin 3 → Sq K m) (hli : LinearIndependent K (fun i => (A i, B i)))
    (c : Fin 3 → K) :
    ∃ P : Units (Sq K m), ∀ i, (A i * (P⁻¹).1 + B i * P.1).trace = c i := by
  obtain ⟨P, hP⟩ := trace_all (combine A) (combine B) (combine c) (by simp) hm (joint A B hli)
  exact ⟨P, fun i => by simpa only [combine_single] using hP (Pi.single i 1)⟩

private lemma choice_left (hm : 4 ≤ m)
    (A B : Fin 3 → Sq K m) (T : Sq K m)
    (hli : LinearIndependent K (fun i => (T * B i, (A i)ᵀ))) (c : Fin 3 → K) :
    ∃ X Y : Sq K m, X * Yᵀ = T ∧ ∀ i, matDot (A i) X + matDot (B i) Y = c i := by
  obtain ⟨P, hp⟩ := trace_inv_add_trace_codim3_surjective_glm hm
    (fun i => T * B i) (fun i => (A i)ᵀ) hli c
  have htr (M X : Sq K m) : (M * X).trace = matDot Mᵀ X := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matDot, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  refine ⟨P.1, ((P⁻¹).1 * T)ᵀ, ?_, fun i => ?_⟩
  · rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul]
  · rw [← hp i, Matrix.trace_add, htr, htr, Matrix.transpose_transpose,
      matDot_transpose (B i), matDot_mul_right, Matrix.transpose_mul, add_comm]

private lemma bad_choice (A B : Fin 3 → Sq K m) (T : Sq K m)
    (h : ¬ LinearIndependent K (fun i => (T * B i, (A i)ᵀ))) :
    ∃ x : Fin 3 → K, x ≠ 0 ∧ combine A x = 0 ∧ T * combine B x = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨x, hx, i, hi⟩ := h
  refine ⟨x, fun h0 => hi (congrFun h0 i), ?_, ?_⟩
  · have hh := congrArg (fun p => p.2ᵀ) hx
    simpa only [combine, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sum, Prod.smul_snd, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.transpose_transpose, Prod.snd_zero, Matrix.transpose_zero] using hh
  · change T * (∑ i, x i • B i) = 0
    simpa only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Finset.mul_sum, Matrix.mul_smul]
      using congrArg Prod.fst hx

theorem matmul_mm_codim3_surjective_of_isUnit (hm : 4 ≤ m)
    (A B : Fin 3 → Sq K m) (T : Units (Sq K m))
    (hli : LinearIndependent K (fun i => (A i, B i))) (c : Fin 3 → K) :
    ∃ X Y : Sq K m, X * Yᵀ = T.1 ∧ ∀ i, matDot (A i) X + matDot (B i) Y = c i := by
  apply choice_left hm A B T.1 _ c
  by_contra h
  obtain ⟨x, hx, hA, hB⟩ := bad_choice A B T.1 h
  exact hx (joint A B hli x hA (by
    have hh := congrArg ((T⁻¹).1 * ·) hB
    rwa [← Matrix.mul_assoc, T.inv_mul, Matrix.one_mul, Matrix.mul_zero] at hh))

/-! ## Singular targets

We keep a factorization in the column spaces of the target and its
transpose. The two free directions then act on every row, including
the rows used to realize the target.
-/

private def padRows {r : ℕ} (X : Matrix (Fin r) (Fin m) K) : Sq K m :=
  Matrix.of fun i j => if h : i.val < r then X ⟨i.val,h⟩ j else 0

private lemma pad_zero {r : ℕ} (X : Matrix (Fin r) (Fin m) K) (z : Fin m → K)
    (h : ∀ i, dotProduct (X i) z = 0) : padRows X *ᵥ z = 0 := by
  ext i
  by_cases hi : i.val < r
  · simpa only [padRows, Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ↓reduceDIte,
      Pi.zero_apply] using h ⟨i.val,hi⟩
  · simp [padRows, Matrix.mulVec, dotProduct, hi]

private lemma pad_product {r : ℕ} (X Y : Matrix (Fin r) (Fin m) K) (h : X * Yᵀ = 1) :
    padRows X * (padRows Y)ᵀ = Matrix.of (fun i j => if i = j ∧ i.val < r then 1 else 0) := by
  ext i j
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · have he := congrFun (congrFun h ⟨i.val,hi⟩) ⟨j.val,hj⟩
      simpa [Matrix.mul_apply, Matrix.one_apply, padRows, hi, hj, Fin.ext_iff] using he
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [Matrix.mul_apply, padRows, hj, hij]
  · simp [Matrix.mul_apply, padRows, hi]

private lemma pad_fixed {r : ℕ} (X : Matrix (Fin r) (Fin m) K) :
    (Matrix.of (fun i j : Fin m => if i = j ∧ i.val < r then (1 : K) else 0)) * padRows X =
      padRows X := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · by_cases hi : i.val < r <;> simp [padRows, hi]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

private lemma base_pair (T : Sq K m) (hr : finrank K (LinearMap.range T.mulVecLin) + 2 ≤ m)
    (v z : Fin m → K) :
    ∃ X Y : Sq K m, X * Yᵀ = T ∧ X *ᵥ z = 0 ∧ Y *ᵥ v = 0 ∧
      (∀ M : Sq K m, Tᵀ * M = 0 → matDot M X = 0) ∧
      (∀ M : Sq K m, T * M = 0 → matDot M Y = 0) := by
  obtain ⟨L, R, he⟩ := exists_diag_normal_form T
  obtain ⟨X, Y, hXY, hX, hY⟩ := exists_dual_orth_block hr v z
  have hx := pad_fixed X
  have hy := pad_fixed Y
  rw [← he, Matrix.mul_assoc, Matrix.mul_assoc] at hx
  have he' : R.1 * Tᵀ * L.1ᵀ = L.1 * T * R.1ᵀ := by
    rw [show R.1 * Tᵀ * L.1ᵀ = (L.1 * T * R.1ᵀ)ᵀ by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.mul_assoc], he]
    ext i j; by_cases h : i = j
    · subst j; rfl
    simp [h, Ne.symm h]
  rw [← he, ← he', Matrix.mul_assoc, Matrix.mul_assoc] at hy
  refine ⟨(L⁻¹).1 * padRows X, (R⁻¹).1 * padRows Y, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padRows X),
      pad_product X Y hXY, ← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      L.inv_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, R.inv_mul,
      Matrix.transpose_one, Matrix.mul_one]
  · rw [← Matrix.mulVec_mulVec, pad_zero X z hX, Matrix.mulVec_zero]
  · rw [← Matrix.mulVec_mulVec, pad_zero Y v hY, Matrix.mulVec_zero]
  · intro M hM
    rw [← hx, ← Matrix.mul_assoc, L.inv_mul, Matrix.one_mul, matDot_mul_left, hM, matDot_zero_left]
  · intro M hM
    rw [← hy, ← Matrix.mul_assoc, R.inv_mul, Matrix.one_mul, matDot_mul_left,
      Matrix.transpose_transpose, hM, matDot_zero_left]

private def outer (a v : Fin m → K) : Sq K m := Matrix.of fun i j => a i * v j

private lemma outer_dot (M : Sq K m) (a v : Fin m → K) :
    matDot M (outer a v) = dotProduct (M *ᵥ v) a := by
  rw [dotProduct_comm]
  simp only [outer, matDot, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma add_outer (X Y : Sq K m) (v z a b : Fin m → K) (hx : X *ᵥ z = 0)
    (hy : Y *ᵥ v = 0) (hv : dotProduct v z = 0) :
    (X + outer a v) * (Y + outer b z)ᵀ = X * Yᵀ := by
  ext i j
  have hh : ∀ (M N : Sq K m), (M * Nᵀ) i j = dotProduct (M i) (N j) := fun _ _ => rfl
  rw [hh, hh, show (X + outer a v) i = X i + a i • v from rfl,
    show (Y + outer b z) j = Y j + b j • z from rfl, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, hv, dotProduct_comm v (Y j), show dotProduct (X i) z = 0 from congrFun hx i,
    show dotProduct (Y j) v = 0 from congrFun hy j]
  simp

private lemma killed_together (T A C : Sq K m) (ha : A ≠ 0) (ht : T * A = 0)
    (hn : ¬ ∃ u, LinearIndependent K ![A *ᵥ u, C *ᵥ u]) : T * C = 0 := by
  obtain ⟨x, hx⟩ := exists_mulVec_ne_zero ha
  have h (u : Fin m → K) (hu : A *ᵥ u ≠ 0) : T *ᵥ (C *ᵥ u) = 0 := by
    obtain ⟨a, he⟩ := mem_span_singleton.mp (dep_line hu (not_exists.mp hn u))
    rw [← he, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ht, Matrix.zero_mulVec, smul_zero]
  apply Matrix.mulVec_injective
  funext u
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  by_cases hu : A *ᵥ u = 0
  · have hh := h (x + u) (by rwa [Matrix.mulVec_add, hu, add_zero])
    rwa [Matrix.mulVec_add, Matrix.mulVec_add, h x hx, zero_add] at hh
  exact h u hu

private lemma dot_outside (w : Fin m → K) (hw : w ≠ 0) (b : K)
    (S : Submodule K (Fin m → K)) (hd : finrank K S < m - 1) :
    ∃ z, dotProduct w z = b ∧ z ∉ S := by
  obtain ⟨z, hz⟩ := dot_surj_of_li ![w] (li_singleton hw) ![b]
  by_cases he : z ∈ S
  · obtain ⟨u, hu, hu'⟩ : ∃ u ∈ LinearMap.ker (dotLin ![w]), u ∉ S := by
      by_contra! h
      have hle : LinearMap.ker (dotLin ![w]) ≤ S := fun x hx => h x hx
      exact (not_le.mpr hd) ((dotLin_ker_finrank_ge ![w]).trans (Submodule.finrank_mono hle))
    refine ⟨z + u, ?_, fun h => hu' (by simpa using S.sub_mem h he)⟩
    rw [dotProduct_add, show dotProduct w u = 0 from congrFun hu 0, add_zero]
    exact hz 0
  exact ⟨z, hz 0, he⟩

private def MixedHit (T A B C D : Sq K m) (a b c : K) : Prop :=
  ∃ X Y : Sq K m, X * Yᵀ = T ∧ matDot A X = a ∧ matDot B Y = b ∧
    matDot C X + matDot D Y = c

private lemma mixed_swap {T A B C D : Sq K m} {a b c : K}
    (h : MixedHit Tᵀ B A D C b a c) : MixedHit T A B C D a b c := by
  obtain ⟨Y,X,hxy,hb,ha,hc⟩ := h
  exact ⟨X,Y,by simpa using congrArg Matrix.transpose hxy,ha,hb,by rw [add_comm,hc]⟩

private lemma mixed_free (hm : 5 ≤ m) (T A B C D : Sq K m) (a b c : K)
    (hr : finrank K (LinearMap.range T.mulVecLin) + 2 ≤ m)
    (hb : B ≠ 0) (he : ∃ u, LinearIndependent K ![A *ᵥ u, C *ᵥ u]) :
    MixedHit T A B C D a b c := by
  obtain ⟨j, hj⟩ : ∃ j, B j ≠ 0 := by
    by_contra! h; exact hb (Matrix.ext fun i j => congrFun (h i) j)
  obtain ⟨v, hv, hn⟩ := pair_off_line (by omega) _ _ _ hj he
  have hv0 : v ≠ 0 := fun h => hv.ne_zero 0 (by simp [h])
  have hli : LinearIndependent K ![v, B j] := li_two_of_not_smul hv0 fun d hd =>
    hn (mem_span_singleton.mpr ⟨d, hd.symm⟩)
  obtain ⟨z, hz⟩ := dot_surj_of_li _ hli ![0,1]
  have hBz : B *ᵥ z ≠ 0 := fun h =>
    one_ne_zero ((show (B *ᵥ z) j = 1 from hz 1).symm.trans (congrFun h j))
  obtain ⟨X,Y,hxy,hx,hy,_⟩ := base_pair T hr v z
  obtain ⟨q, hq⟩ := dot_surj_of_li ![B *ᵥ z] (li_singleton hBz) ![b - matDot B Y]
  obtain ⟨p, hp⟩ := dot_surj_of_li _ hv
    ![a - matDot A X, c - matDot C X - matDot D Y - dotProduct (D *ᵥ z) q]
  refine ⟨X + outer p v, Y + outer q z, (add_outer X Y v z p q hx hy (hz 0)).trans hxy, ?_, ?_, ?_⟩
  · rw [matDot_add_right, outer_dot, show dotProduct (A *ᵥ v) p = a - matDot A X from hp 0]
    ring
  · rw [matDot_add_right, outer_dot, show dotProduct (B *ᵥ z) q = b - matDot B Y from hq 0]
    ring
  · have hh : dotProduct (C *ᵥ v) p = c - matDot C X - matDot D Y - dotProduct (D *ᵥ z) q := hp 1
    rw [matDot_add_right, matDot_add_right, outer_dot, outer_dot, hh]
    ring

private lemma mixed_fixed (hm : 5 ≤ m) (T A B C D : Sq K m) (a b c : K)
    (hr : finrank K (LinearMap.range T.mulVecLin) + 2 ≤ m)
    (ha : Tᵀ * A = 0) (hb : T * B = 0) (hc : Tᵀ * C = 0) (hd : T * D = 0)
    (hne : B ≠ 0) (he : ∃ p, LinearIndependent K ![Aᵀ *ᵥ p, Cᵀ *ᵥ p]) :
    MixedHit T A B C D a b c := by
  obtain ⟨p, hp⟩ := he
  obtain ⟨q,hq⟩ := exists_mulVec_ne_zero (show Bᵀ ≠ 0 by simpa using hne)
  let S := span K (Set.range ![Aᵀ *ᵥ p, Cᵀ *ᵥ p])
  have hs : finrank K S = 2 := by rw [finrank_span_eq_card hp, Fintype.card_fin]
  obtain ⟨z, hz, hz'⟩ := dot_outside _ hq b S (by omega)
  obtain ⟨v, hv⟩ := dot_surj_of_li _ (hp.finCons hz') ![0, a, c - dotProduct (D *ᵥ z) q]
  obtain ⟨X,Y,hxy,hx,hy,h1,h2⟩ := base_pair T hr v z
  have hvz : dotProduct v z = 0 := by rw [dotProduct_comm]; exact hv 0
  have heq (M : Sq K m) (s t : Fin m → K) :
      dotProduct (M *ᵥ s) t = dotProduct (Mᵀ *ᵥ t) s := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h0 : dotProduct (Aᵀ *ᵥ p) v = a := hv 1
  have h3 : dotProduct (Cᵀ *ᵥ p) v = c - dotProduct (D *ᵥ z) q := hv 2
  refine ⟨X + outer p v, Y + outer q z, (add_outer X Y v z p q hx hy hvz).trans hxy, ?_, ?_, ?_⟩
  · rw [matDot_add_right, h1 _ ha, zero_add, outer_dot, heq, h0]
  · rw [matDot_add_right, h2 _ hb, zero_add, outer_dot, heq, hz]
  · rw [matDot_add_right, matDot_add_right, h1 _ hc, h2 _ hd, outer_dot, outer_dot, heq C, h3]
    ring

private lemma mixed_all (hm : 5 ≤ m) (T A B C D : Sq K m) (a b c : K)
    (hker : finrank K (LinearMap.ker T.mulVecLin) ≠ 1)
    (ha : Tᵀ * A = 0) (hb : T * B = 0) (hna : A ≠ 0) (hnb : B ≠ 0)
    (hli : LinearIndependent K ![A,C] ∨ LinearIndependent K ![B,D]) :
    MixedHit T A B C D a b c := by
  have hr : finrank K (LinearMap.range T.mulVecLin) + 2 ≤ m := by
    have h := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
    rw [Module.finrank_fin_fun] at h
    by_contra! hh
    have hk : LinearMap.ker T.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    obtain ⟨v,hv⟩ := exists_mulVec_ne_zero hnb
    exact hv (show B *ᵥ v ∈ (⊥ : Submodule K (Fin m → K)) by
      rw [← hk, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hb, Matrix.zero_mulVec])
  have hr' : finrank K (LinearMap.range Tᵀ.mulVecLin) + 2 ≤ m := by
    rw [show finrank K (LinearMap.range Tᵀ.mulVecLin) = finrank K (LinearMap.range T.mulVecLin)
      from Matrix.rank_transpose T]
    exact hr
  by_cases h : ∃ u, LinearIndependent K ![A *ᵥ u, C *ᵥ u]
  · exact mixed_free hm T A B C D a b c hr hnb h
  by_cases h' : ∃ u, LinearIndependent K ![B *ᵥ u, D *ᵥ u]
  · exact mixed_swap (mixed_free hm Tᵀ B A D C b a c hr' hna h')
  have hc := killed_together Tᵀ A C hna ha h
  have hd := killed_together T B D hnb hb h'
  rcases hli with hli | hli
  · exact mixed_fixed hm T A B C D a b c hr ha hb hc hd hnb (tr_pair _ _ hli h)
  · exact mixed_swap (mixed_fixed hm Tᵀ B A D C b a c hr' (by simpa using hb) ha
      (by simpa using hd) hc hna (tr_pair _ _ hli h'))

private lemma solve_reduced (hm : 5 ≤ m)
    (A B : (Fin 3 → K) →ₗ[K] Sq K m) (T : Sq K m)
    (hker : finrank K (LinearMap.ker T.mulVecLin) ≠ 1)
    (hi : ∀ x, A x = 0 → B x = 0 → x = 0)
    (x y : Fin 3 → K) (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : Tᵀ * A x = 0) (hb : T * B y = 0) (hx0 : B x = 0) (hy0 : A y = 0)
    (c : (Fin 3 → K) →ₗ[K] K) :
    ∃ X Y : Sq K m, X * Yᵀ = T ∧ ∀ t, matDot (A t) X + matDot (B t) Y = c t := by
  have hna : A x ≠ 0 := fun h => hx (hi x h hx0)
  have hnb : B y ≠ 0 := fun h => hy (hi y hy0 h)
  have hxy : LinearIndependent K ![x,y] := li_two_of_not_smul hx fun d hd =>
    hnb (by rw [hd, map_smul, hx0, smul_zero])
  let H := span K (Set.range ![x,y])
  obtain ⟨t, ht⟩ : ∃ t, t ∉ H := by
    by_contra! he
    have hh : finrank K H = 2 := by rw [finrank_span_eq_card hxy, Fintype.card_fin]
    rw [eq_top_iff'.mpr he, finrank_top, Module.finrank_fin_fun] at hh
    omega
  have hli : LinearIndependent K ![A x,A t] ∨ LinearIndependent K ![B y,B t] := by
    by_contra! h
    obtain ⟨p,hp⟩ := mem_span_singleton.mp (dep_line hna h.1)
    obtain ⟨q,hq⟩ := mem_span_singleton.mp (dep_line hnb h.2)
    have hz : t - (p • x + q • y) = 0 := hi _
      (by rw [map_sub, map_add, map_smul, map_smul, hy0, smul_zero, add_zero, hp, sub_self])
      (by rw [map_sub, map_add, map_smul, map_smul, hx0, smul_zero, zero_add, hq, sub_self])
    apply ht
    rw [sub_eq_zero.mp hz]
    exact H.add_mem (H.smul_mem p (subset_span ⟨0,rfl⟩)) (H.smul_mem q (subset_span ⟨1,rfl⟩))
  obtain ⟨X,Y,hXY,hX,hY,hc⟩ := mixed_all hm T (A x) (B y) (A t) (B t)
    (c x) (c y) (c t) hker ha hb hna hnb hli
  refine ⟨X,Y,hXY,fun u => ?_⟩
  have hu : u ∈ span K (Set.range (Fin.cons t ![x,y])) := by
    rw [(hxy.finCons ht).span_eq_top_of_card_eq_finrank (by simp)]; trivial
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    fin_cases i
    · exact hc
    · change matDot (A x) X + matDot (B x) Y = _
      rw [hx0, matDot_zero_left, add_zero]; exact hX
    · change matDot (A y) X + matDot (B y) Y = _
      rw [hy0, matDot_zero_left, zero_add]; exact hY
  | zero => simp [matDot_zero_left]
  | add v w _ _ hv hw =>
    rw [map_add, map_add, map_add, matDot_add_left, matDot_add_left, add_add_add_comm, hv, hw]
  | smul a v _ hv =>
    rw [map_smul, map_smul, map_smul, matDot_smul_left, matDot_smul_left, ← mul_add, hv, smul_eq_mul]

/-- The only exceptional square rank left by this reduction is corank one. -/
theorem matmul_mm_codim3_surjective_unless_rank_m_sub_1 (hm : 5 ≤ m)
    (A B : Fin 3 → Sq K m) (T : Sq K m)
    (hker : finrank K (LinearMap.ker T.mulVecLin) ≠ 1)
    (hli : LinearIndependent K (fun i => (A i, B i))) (c : Fin 3 → K) :
    ∃ X Y : Sq K m, X * Yᵀ = T ∧ ∀ i, matDot (A i) X + matDot (B i) Y = c i := by
  by_cases h : LinearIndependent K (fun i => (T * B i, (A i)ᵀ))
  · exact choice_left (by omega) A B T h c
  by_cases h' : LinearIndependent K (fun i => (Tᵀ * A i, (B i)ᵀ))
  · obtain ⟨Y,X,hxy,hc⟩ := choice_left (by omega) B A Tᵀ h' c
    exact ⟨X,Y,by simpa using congrArg Matrix.transpose hxy,fun i => by rw [add_comm,hc]⟩
  obtain ⟨x,hx,hx0,ha⟩ := bad_choice B A Tᵀ h'
  obtain ⟨y,hy,hy0,hb⟩ := bad_choice A B T h
  obtain ⟨X,Y,hxy,hc⟩ := solve_reduced hm (combine A) (combine B) T hker (joint A B hli)
    x y hx hy ha hb hx0 hy0 (combine c)
  exact ⟨X,Y,hxy,fun i => by simpa only [combine_single] using hc (Pi.single i 1)⟩

/-! The common-image specializations also follow directly from the general pencil theorem. -/

theorem trace_inv_add_trace_codim3_case_r1 (hm : 4 ≤ m) (a b : Fin m → K)
    (ha : a ≠ 0) (hb : b ≠ 0) (w z : Fin 3 → Fin m → K)
    (hli : LinearIndependent K (fun i => (w i,z i))) (c : Fin 3 → K) :
    ∃ P : Units (Sq K m), ∀ i, ((Matrix.of fun j k => a j * w i k) * (P⁻¹).1 +
      (Matrix.of fun j k => b j * z i k) * P.1).trace = c i := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hb
  let f : (Sq K m × Sq K m) →ₗ[K] ((Fin m → K) × (Fin m → K)) :=
    { toFun := fun p => ((a j)⁻¹ • p.1 j, (b k)⁻¹ • p.2 k)
      map_add' := fun p q => by ext l <;> simp [mul_add]
      map_smul' := fun t p => by
        ext l <;> simp [mul_left_comm] }
  apply trace_inv_add_trace_codim3_surjective_glm hm
    (fun i => Matrix.of fun r s => a r * w i s) (fun i => Matrix.of fun r s => b r * z i s) _ c
  apply LinearIndependent.of_comp f
  have he (i : Fin 3) : f (Matrix.of (fun r s => a r * w i s),
      Matrix.of (fun r s => b r * z i s)) = (w i,z i) := by
    change a j ≠ 0 at hj
    change b k ≠ 0 at hk
    ext l <;> simp [f,hj,hk]
  simpa only [Function.comp_def,he] using hli

theorem trace_inv_add_trace_codim3_case_2pure_rk1 (hm : 4 ≤ m)
    (a u v : Fin m → K) (C D : Sq K m)
    (hli : LinearIndependent K ![((Matrix.of fun j k => a j * u k), (0 : Sq K m)),
      ((Matrix.of fun j k => a j * v k),0),(C,D)]) (c : Fin 3 → K) :
    ∃ P : Units (Sq K m),
      ((Matrix.of fun j k => a j * u k) * (P⁻¹).1).trace = c 0 ∧
      ((Matrix.of fun j k => a j * v k) * (P⁻¹).1).trace = c 1 ∧
      (C * (P⁻¹).1 + D * P.1).trace = c 2 := by
  let A := ![Matrix.of (fun j k => a j * u k),Matrix.of (fun j k => a j * v k),C]
  let B := ![0,0,D]
  have hl : LinearIndependent K (fun i => (A i,B i)) := by
    convert hli using 1
    funext i; fin_cases i <;> rfl
  obtain ⟨P,h⟩ := trace_inv_add_trace_codim3_surjective_glm hm A B hl c
  exact ⟨P,by simpa [A,B] using h 0,by simpa [A,B] using h 1,h 2⟩

end RhoFloor.Frontier.Track46
