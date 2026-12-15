import RhoFloor.Frontier.Track75Specialize

/-! Common row and column spaces for a family of cubic arcs. -/
noncomputable section
namespace RhoFloor.Track75
open Module LinearMap

variable {K E F J : Type} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
  [FiniteDimensional K E] [FiniteDimensional K F]

omit [FiniteDimensional K E] [FiniteDimensional K F] in
theorem maximum_rank [Nonempty J] (M : J → E →ₗ[K] F) {s : ℕ}
    (hs : ∀ j, finrank K (range (M j)) ≤ s) :
    ∃ a, ∀ j, finrank K (range (M j)) ≤ finrank K (range (M a)) := by
  classical
  let P := fun n => ∃ j, finrank K (range (M j)) = n
  obtain ⟨a,h⟩ := Nat.findGreatest_spec (P := P) (hs (Classical.arbitrary J)) ⟨_,rfl⟩
  exact ⟨a, fun j => h.symm ▸ Nat.le_findGreatest (P := P) (hs j) ⟨j,rfl⟩⟩

omit [FiniteDimensional K F] in
private theorem compress_rank {Y : Type} [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K Y] (p : E →ₗ[K] Y) (u : Y →ₗ[K] F) (M : E →ₗ[K] F)
    (h : ∀ x, p x = 0 → M x ∈ range u) :
    finrank K (range M) ≤ 2 * finrank K Y := by
  let g := M.comp (ker p).subtype
  have hr : range g ≤ range u := by
    rintro _ ⟨x,rfl⟩
    exact h x x.property
  have h1 := (Submodule.finrank_mono hr).trans u.finrank_range_le
  let f : ker g →ₗ[K] ker M :=
    ((ker p).subtype.comp (ker g).subtype).codRestrict (ker M) fun x => x.property
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun a : ker M => (a : E)) e))
  have h2 := LinearMap.finrank_le_finrank_of_injective hf
  have h3 := M.finrank_range_add_finrank_ker
  have h4 := g.finrank_range_add_finrank_ker
  have h5 := p.finrank_range_add_finrank_ker
  have h6 := (range p).finrank_le
  omega

theorem cubic_compression (A : E →ₗ[K] F) (size : ArcSize K (finrank K (range A)))
    (T : Submodule K (E →ₗ[K] F)) (ha : A ∈ T)
    (ht : ∀ B ∈ T, ∀ x, A x = 0 → B x ∈ range A)
    (M : J → E →ₗ[K] F)
    (hm : ∀ j, ∃ B ∈ T, ∃ C, ∀ t,
      finrank K (range (arc A B C (M j) t)) ≤ finrank K (range A))
    {N : E →ₗ[K] F} (hn : N ∈ Submodule.span K (Set.range M)) :
    finrank K (range N) ≤ 2 * finrank K T * finrank K (range A) := by
  classical
  obtain ⟨π,hπ⟩ := (range A).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨l,hl⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr A.surjective_rangeRestrict)
  let I := Fin (finrank K T)
  let e := finBasis K T
  let b (i : I) : E →ₗ[K] F := e i
  let p := LinearMap.pi fun i : I => π.comp (b i)
  let u : (I → range A) →ₗ[K] F := ∑ i : I, (b i).comp (l.comp (LinearMap.proj i))
  have card : finrank K (I → range A) = finrank K T * finrank K (range A) := by
    simp [finrank_pi_fintype, I]
  rw [mul_assoc, ← card]
  apply compress_rank p u
  intro x hx
  have hp (B : E →ₗ[K] F) (hB : B ∈ T) : π (B x) = 0 := by
    change π ((T.subtype (⟨B,hB⟩ : T)) x) = 0
    rw [← e.sum_repr (⟨B,hB⟩ : T), map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, LinearMap.smul_apply, map_smul]
      exact smul_eq_zero_of_right _ (congrFun hx i)
  have hz (v : F) (hv : v ∈ range A) (h : π v = 0) : v = 0 := by
    have eq := LinearMap.congr_fun hπ (⟨v,hv⟩ : range A)
    change π v = ⟨v,hv⟩ at eq
    exact congrArg Subtype.val (eq.symm.trans h)
  have ax := hz (A x) ⟨x,rfl⟩ (hp A ha)
  have hu (B : E →ₗ[K] F) (hB : B ∈ T) (v : range A) : B (l v) ∈ range u := by
    change T.subtype (⟨B,hB⟩ : T) (l v) ∈ range u
    rw [← e.sum_repr (⟨B,hB⟩ : T), map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    apply Submodule.smul_mem
    refine ⟨Pi.single i v, ?_⟩
    unfold u
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp [b]
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have ra : range A ≤ range u := by
    intro v hv
    have h : A (l ⟨v,hv⟩) = v := congrArg Subtype.val (LinearMap.congr_fun hl ⟨v,hv⟩)
    exact h ▸ hu A ha ⟨v,hv⟩
  have rb (B : E →ₗ[K] F) (hB : B ∈ T) : range B ≤ range u := by
    rintro _ ⟨y,rfl⟩
    have h : A (l (A.rangeRestrict y)) = A y :=
      congrArg Subtype.val (LinearMap.congr_fun hl (A.rangeRestrict y))
    have d := ra (ht B hB (y - l (A.rangeRestrict y)) (by rw [map_sub,h,sub_self]))
    rw [map_sub] at d
    exact (sub_add_cancel (B y) _ ▸ (range u).add_mem d (hu B hB (A.rangeRestrict y)))
  induction hn using Submodule.span_induction with
  | mem D h =>
    obtain ⟨j,rfl⟩ := h
    obtain ⟨B,hB,C,hr⟩ := hm j
    exact (sup_le ra (rb B hB)) (cubic_range size hr ax (hz _ (ht B hB x ax) (hp B hB)))
  | zero => exact (range u).zero_mem
  | add _ _ _ _ h k => exact (range u).add_mem h k
  | smul a _ _ h => exact (range u).smul_mem a h

end RhoFloor.Track75
