module

public import RhoFloor.Frontier.Track58Jacobian

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

open Matrix Filter Topology
open scoped Matrix

section Rank
variable {K I J : Type} [Field K] [Fintype I] [Fintype J]

omit [Fintype I] in
theorem image_basis (M : Matrix I J K) :
    ∃ B : Matrix J (Fin M.rank) K, (M*B).mulVecLin.range = M.mulVecLin.range ∧
      LinearIndependent K (M*B).col := by
  let W := M.mulVecLin.range
  let b := Module.finBasis K W
  choose v hv using fun i => (b i).property
  let B : Matrix J (Fin M.rank) K := of fun j i => v i j
  have he : (M*B).col = W.subtype ∘ b := funext fun i => hv i
  refine ⟨B,?_,he.symm ▸ b.linearIndependent.map' W.subtype (Submodule.ker_subtype _)⟩
  rw [Matrix.range_mulVecLin,he]
  change span K (Set.range (W.subtype ∘ b)) = W
  rw [Set.range_comp, ← Submodule.map_span,b.span_eq,Submodule.map_top,range_subtype]

theorem skew_rank_even [CharZero K] (M : Matrix I I K) (hs : Mᵀ = -M) :
    Even M.rank := by
  obtain ⟨B,hB,_⟩ := image_basis M
  let A := Bᵀ * (M * B)
  have he : A.rank = Fintype.card (Fin M.rank) := by
    have hr : A.mulVecLin.range = (Bᵀ*M).mulVecLin.range := by
      unfold A
      rw [mulVecLin_mul,LinearMap.range_comp,hB,← LinearMap.range_comp,← mulVecLin_mul]
    rw [Matrix.rank,hr,← Matrix.rank,← rank_transpose,transpose_mul,transpose_transpose,hs,
      Matrix.neg_mul,Fintype.card_fin]
    have he' : -(M*B) = (-1:K) • (M*B) := by simp
    rw [he',rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by simp))]
    exact congrArg (fun U : Submodule K (I → K) => finrank K U) hB
  have hunit := Matrix.mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr he)
  have hn := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hsk : Aᵀ = -A := by
    simp [A,transpose_mul,hs,Matrix.mul_assoc]
  have hd := congrArg Matrix.det hsk
  rw [Matrix.det_transpose, Matrix.det_neg,Fintype.card_fin] at hd
  by_contra h
  rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, neg_one_mul] at hd
  exact hn.ne_zero ((mul_eq_zero.mp (show (2:K) * A.det = 0 by linear_combination hd)).resolve_left (by norm_num))

end Rank

theorem matrix_rank_closed {K I J : Type} [RCLike K] [Fintype I] [Fintype J] (r : ℕ) :
    IsClosed {M : Matrix I J K | M.rank ≤ r} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro M hM
  obtain ⟨B,_,hb⟩ := image_basis M
  have hc : Continuous (fun A : Matrix I J K => (A*B).col) := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    change Continuous (fun A : Matrix I J K => (A*B) i j)
    simp only [Matrix.mul_apply]
    fun_prop
  have he := (hc.tendsto M).eventually (isOpen_setOfPred_linearIndependent.eventually_mem hb)
  filter_upwards [he] with A hA
  change LinearIndependent K (A*B).col at hA
  have h := (A.rank_mul_le_left B)
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hA, Fintype.card_fin] at h
  exact fun hn => hM (h.trans hn)

abbrev Mat₃ (K : Type) := Matrix (Fin 3) (Fin 3) K
abbrev Cell := Fin 3 × Fin 3
abbrev Place := Fin 3 × Cell

variable {R : Type} [CommRing R]

def tri (f : Mat₃ R → R) (a b c : Mat₃ R) :=
  f (a+b+c) - f (a+b) - f (a+c) - f (b+c) + f a + f b + f c

def unitCell (i : Cell) : Mat₃ R := Matrix.single i.1 i.2 1

def skewBlock (H : Fin 3 → Cell → Cell → R) : Matrix Place Place R :=
  Matrix.of fun i j =>
    !![0, H 2 i.2 j.2, -H 1 i.2 j.2;
      -H 2 i.2 j.2, 0, H 0 i.2 j.2;
      H 1 i.2 j.2, -H 0 i.2 j.2, 0] i.1 j.1

def symK1 (f : Mat₃ R → R) (P : Fin 3 → Mat₃ R) :=
  skewBlock fun r i j => tri f (P r) (unitCell j) (unitCell i)

theorem symK1_skew (f : Mat₃ R → R) (P : Fin 3 → Mat₃ R) :
    (symK1 f P)ᵀ = -symK1 f P := by
  have h (x y z : Mat₃ R) : tri f x y z = tri f x z y := by
    unfold tri; rw [add_right_comm x y z, add_comm y z]; ring
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;>
    simp [symK1,skewBlock,fun x => h x (unitCell a) (unitCell b)]

def adj (A B : Mat₃ R) :=
  A*B + B*A - A.trace • B - B.trace • A +
    (A.trace * B.trace - (A*B).trace) • (1 : Mat₃ R)

theorem adj_symm (A B : Mat₃ R) : adj A B = adj B A := by
  unfold adj
  rw [trace_mul_comm A B,mul_comm A.trace]
  abel

theorem tri_det (A B C : Mat₃ R) :
    tri Matrix.det A B C = (adj A B * C).trace := by
  simp only [tri, Matrix.det_fin_three, Matrix.add_apply, adj, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_three,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply, ite_true]
  norm_num
  ring


def correction (A C : Mat₃ R) := A.trace • C - (A*C + C*A)

theorem correction_trace (A C : Mat₃ R) (hc : C.trace = 0) (ha : (A*C).trace = 0) :
    (correction A C).trace = 0 := by
  simp [correction,trace_mul_comm C A,hc,ha]

theorem adj_one (A C : Mat₃ R) (hc : C.trace = 0) (ha : (A*C).trace = 0) :
    adj 1 (correction A C) = adj A C := by
  have ht : (1 : Mat₃ R).trace = 3 := by simp
  simp only [adj,one_mul,mul_one,ht,correction_trace A C hc ha,hc,ha,mul_zero,sub_zero,
    zero_smul,add_zero]
  unfold correction
  module

theorem commutation (A B C : Mat₃ R) (hc : C.trace = 0)
    (ha : (A*C).trace = 0) (hb : (B*C).trace = 0)
    (h : (A*B-B*A)*C = C*(A*B-B*A)) :
    adj A (correction B C) = adj B (correction A C) := by
  have hh : (A * correction B C).trace = (B * correction A C).trace := by
    simp only [correction,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,trace_sub,trace_add,
      trace_smul,ha,hb,smul_zero,← Matrix.mul_assoc]
    rw [trace_mul_cycle A C B,trace_mul_cycle B C A,add_comm]
  simp only [adj,correction_trace A C hc ha,correction_trace B C hc hb,hh,mul_zero,zero_smul,
    sub_zero]
  congr 1
  simp only [correction,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc] at h
  linear_combination (norm := module) -h

theorem commutator_kernel (A B : Mat₃ R) :
    let C := A*B-B*A
    adj 1 (correction A C) = adj A C ∧ adj 1 (correction B C) = adj B C ∧
    adj A (correction B C) = adj B (correction A C) := by
  have hc : (A*B-B*A).trace = 0 := by rw [trace_sub, trace_mul_comm, sub_self]
  have ha : (A*(A*B-B*A)).trace = 0 := by
    rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_cycle A B A, sub_self]
  have hb : (B*(A*B-B*A)).trace = 0 := by
    rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_mul_cycle B A B, sub_self]
  exact ⟨adj_one _ _ hc ha,adj_one _ _ hc hb,commutation _ _ _ hc ha hb rfl⟩

variable {K : Type} [Field K]

theorem dim_mat : finrank K (Mat₃ K) = 9 := by
  change finrank K (Fin 3 → Fin 3 → K) = 9
  simp [Module.finrank_pi_fintype]

theorem extra_kernel (A B : Mat₃ K) :
    ∃ C : Mat₃ K, C ≠ 0 ∧ C.trace = 0 ∧
      adj 1 (correction A C) = adj A C ∧ adj 1 (correction B C) = adj B C ∧
      adj A (correction B C) = adj B (correction A C) := by
  by_cases he : A*B-B*A = 0
  · let L : Mat₃ K →ₗ[K] K × K × K := {
      toFun := fun C => (C.trace,(A*C).trace,(B*C).trace)
      map_add' := by intros; simp [Matrix.mul_add]
      map_smul' := by intros; simp }
    have hn : L.ker ≠ ⊥ := by
      intro h
      have hi := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
      rw [dim_mat] at hi
      simp at hi
    obtain ⟨C,hm,hc⟩ := exists_mem_ne_zero_of_ne_bot hn
    have hc' : C.trace = 0 := congrArg Prod.fst (show L C = 0 from hm)
    have ha : (A*C).trace = 0 := congrArg Prod.fst (congrArg Prod.snd (show L C = 0 from hm))
    have hb : (B*C).trace = 0 := congrArg Prod.snd (congrArg Prod.snd (show L C = 0 from hm))
    exact ⟨C,hc,hc',adj_one _ _ hc' ha,adj_one _ _ hc' hb,
      commutation _ _ _ hc' ha hb (by simp [he])⟩
  exact ⟨_,he,by rw [trace_sub,trace_mul_comm,sub_self],commutator_kernel A B⟩


theorem adj_add (A B C : Mat₃ R) : adj A (B+C) = adj A B + adj A C := by
  simp only [adj,Matrix.add_mul,trace_add,mul_add]
  module

theorem adj_smul (A B : Mat₃ R) (c : R) : adj A (c • B) = c • adj A B := by
  simp only [adj,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  module

abbrev Triple (R : Type) := Fin 3 → Mat₃ R

def action (P : Triple K) : Triple K →ₗ[K] Triple K where
  toFun X := ![adj (P 2) (X 1) - adj (P 1) (X 2), adj (P 0) (X 2) - adj (P 2) (X 0),
    adj (P 1) (X 0) - adj (P 0) (X 1)]
  map_add' X Y := by ext i : 1; fin_cases i <;> simp [adj_add] <;> abel
  map_smul' c X := by ext i : 1; fin_cases i <;> simp [adj_smul,smul_sub]

theorem kernel_eqs {P X : Triple K} (h₀ : adj (P 0) (X 1) = adj (P 1) (X 0))
    (h₁ : adj (P 0) (X 2) = adj (P 2) (X 0)) (h₂ : adj (P 1) (X 2) = adj (P 2) (X 1)) :
    X ∈ (action P).ker := by
  rw [LinearMap.mem_ker]
  funext i
  fin_cases i <;> simp [action,h₀,h₁,h₂]

theorem action_rank [CharZero K] (P : Triple K) (hp : P 0 = 1) :
    finrank K (action P).range ≤ 25 := by
  have hP : P ≠ 0 := fun h => one_ne_zero (hp.symm.trans (congrFun h 0))
  have hle : K ∙ P ≤ (action P).ker := (span_singleton_le_iff_mem _ _).mpr
    (kernel_eqs (adj_symm _ _) (adj_symm _ _) (adj_symm _ _))
  obtain ⟨C,hC,htr,h₀,h₁,h₂⟩ := extra_kernel (P 1) (P 2)
  let X : Triple K := ![C,correction (P 1) C,correction (P 2) C]
  have hx : X ∈ (action P).ker := kernel_eqs (by rw [hp]; exact h₀) (by rw [hp]; exact h₁) h₂
  have hs : K ∙ P < (action P).ker := by
    refine lt_of_le_not_ge hle fun h => ?_
    obtain ⟨c,he⟩ := mem_span_singleton.mp (h hx)
    have he₀ : c • (1 : Mat₃ K) = C := by simpa [hp,X] using congrFun he 0
    rw [← he₀,trace_smul,trace_one,smul_eq_mul,Fintype.card_fin] at htr
    have hc := (mul_eq_zero.mp htr).resolve_right (by norm_num)
    exact hC (by rw [← he₀,hc,zero_smul])
  have h := finrank_lt_finrank_of_lt hs
  rw [finrank_span_singleton hP] at h
  have hdim := (action P).finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at hdim
  simp only [dim_mat,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hdim
  omega

def probe (W : Cell → Mat₃ K) (a : K) : Triple K →ₗ[K] (Place → K) where
  toFun X i := a * (X i.1 * W i.2).trace
  map_add' _ _ := by funext i; simp [Matrix.add_mul,mul_add]
  map_smul' _ _ := by funext i; simp [mul_left_comm]

def detBlock (P : Triple K) (W : Cell → Mat₃ K) :=
  skewBlock fun r i j => tri Matrix.det (P r) (W j) (W i)

theorem normalized_cost [CharZero K] (P : Triple K) (hp : P 0 = 1) (W : Cell → Mat₃ K)
    (a : K) : (a • detBlock P W).rank ≤ 25 := by
  let L := (probe W a).comp (action P)
  have hl : finrank K L.range ≤ finrank K (action P).range := by
    unfold L
    rw [LinearMap.range_comp, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_le _
  rw [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (finrank_mono ?_) (hl.trans (action_rank P hp))
  apply span_le.mpr
  rintro _ ⟨⟨j,b⟩,rfl⟩
  refine ⟨Pi.single j (W b),?_⟩
  funext i
  obtain ⟨r,t⟩ := i
  have h0 (X : Mat₃ K) : adj X 0 = 0 := by simp [adj]
  fin_cases j <;> fin_cases r <;>
    simp [L,probe,action,detBlock,skewBlock,Matrix.col,tri_det,h0]


theorem detBlock_change (P : Triple K) (W : Cell → Mat₃ K) (A : Mat₃ K) :
    detBlock (fun i => A * P i) (fun j => A * W j) = A.det • detBlock P W := by
  have h (X Y Z : Mat₃ K) : tri Matrix.det (A*X) (A*Y) (A*Z) = A.det * tri Matrix.det X Y Z := by
    simp only [tri,← Matrix.mul_add,det_mul]; ring
  ext ⟨i,u⟩ ⟨j,v⟩
  fin_cases i <;> fin_cases j <;> simp [detBlock,skewBlock,h]

theorem detBlock_unit_cost [CharZero K] (P : Triple K) (W : Cell → Mat₃ K)
    (h : (P 0).det ≠ 0) : (detBlock P W).rank ≤ 25 := by
  let A := P 0
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr h
  have he : A⁻¹ * P 0 = 1 := Matrix.nonsing_inv_mul _ hu
  have hc := normalized_cost (fun i => A⁻¹ * P i) he (fun j => A⁻¹ * W j) A.det
  rw [← detBlock_change] at hc
  simpa only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul] using hc

section Closed
variable {F : Type} [RCLike F]

theorem detBlock_cost (P : Triple F) (W : Cell → Mat₃ F) : (detBlock P W).rank ≤ 25 := by
  let Q := fun (t : F) i => Matrix.scalar (Fin 3) t + P i
  have he : ∀ᶠ t in 𝓝[≠] (0:F), (Q t 0).det ≠ 0 := by
    have ha := ((-P 0).charpoly.roots.toFinset.finite_toSet.eventually_cofinite_notMem).filter_mono
      (nhdsNE_le_cofinite (0:F))
    filter_upwards [ha] with t ht
    simpa [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot,
      Matrix.eval_charpoly,Q] using ht
  have hc : Continuous (fun t => detBlock (Q t) W) := by
    apply continuous_matrix
    rintro ⟨i,a⟩ ⟨j,b⟩
    fin_cases i <;> fin_cases j <;> simp [detBlock,skewBlock,tri,Q] <;> fun_prop
  have h := (matrix_rank_closed (K := F) (I := Place) (J := Place) 25).mem_of_tendsto
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (he.mono fun t ht => detBlock_unit_cost (Q t) W ht)
  simpa [Q] using h

theorem symK1_det3_rank_le_24 (L : Mat₃ F →ₗ[F] Mat₃ F) (P : Triple F) :
    (symK1 (fun x => (L x).det) P).rank ≤ 24 := by
  have he : symK1 (fun x => (L x).det) P = detBlock (L ∘ P) (L ∘ unitCell) := by
    simp [symK1,detBlock,tri]
  have h : (symK1 (fun x => (L x).det) P).rank ≤ 25 := he.symm ▸ detBlock_cost _ _
  obtain ⟨m,hm⟩ := skew_rank_even _ (symK1_skew (fun x => (L x).det) P)
  omega

def detOrbit (K : Type) [Field K] : Set (Mat₃ K → K) :=
  {f | ∃ L : Mat₃ K →ₗ[K] Mat₃ K, f = fun x => (L x).det}

theorem symK1_det3_closure (P : Triple F) {f : Mat₃ F → F} (hf : f ∈ closure (detOrbit F)) :
    (symK1 f P).rank ≤ 24 := by
  have hc : Continuous (fun g : Mat₃ F → F => symK1 g P) := by
    apply continuous_matrix
    rintro ⟨i,a⟩ ⟨j,b⟩
    fin_cases i <;> fin_cases j <;> simp [symK1,skewBlock,tri] <;> fun_prop
  refine closure_minimal ?_ ((matrix_rank_closed 24).preimage hc) hf
  rintro _ ⟨L,rfl⟩
  exact symK1_det3_rank_le_24 L P

theorem jacobian_closure_bound (S : Set (Five F → F))
    (hs : ∀ g ∈ S, finrank F (Jac₄ g) ≤ 64)
    (x : Fin 65 → Five F) (t : Fin 65 → Fin 5 × Fin 5 × Fin 5)
    {f : Five F → F} (hf : f ∈ closure S) :
    (Matrix.of fun i j => jacGenerator f (t j) (x i)).rank ≤ 64 := by
  have hc : Continuous (fun g : Five F → F => Matrix.of fun i j => jacGenerator g (t j) (x i)) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.of_apply,jacGenerator,polar₂]
    fun_prop
  exact closure_minimal (fun g h => (jac_eval_le g x t).trans (hs g h))
    ((matrix_rank_closed 64).preimage hc) hf

end Closed

end
end RhoFloor.Track58
