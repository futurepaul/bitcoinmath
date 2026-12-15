import RhoFloor.Frontier.Track75Compression

/-! Tangent dimensions for the Segre and Veronese parameterizations. -/
noncomputable section
namespace RhoFloor.Track75
open Module LinearMap

variable {K V E F : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

abbrev Tri (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] := V →ₗ[K] V →ₗ[K] V →ₗ[K] W

private theorem expand_three (L : Tri K V (E →ₗ[K] F)) (a b c u v w : V) (t : K) :
    arc (L a b c) (L u b c + L a v c + L a b w)
      (L u v c + L u b w + L a v w) (L u v w) t =
    L (a + t • u) (b + t • v) (c + t • w) := by
  simp only [arc, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

private theorem overlap {W : Type} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (S T : Submodule K W) {a : W}
    (ha : a ≠ 0) (hs : a ∈ S) (ht : a ∈ T) :
    finrank K ↥(S ⊔ T) + 1 ≤ finrank K S + finrank K T := by
  rw [← S.finrank_sup_add_finrank_inf_eq T]
  apply Nat.add_le_add_left
  by_contra! h
  have e : S ⊓ T = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact ha (Submodule.mem_bot K |>.mp (e ▸ (show a ∈ S ⊓ T from ⟨hs,ht⟩)))

variable [FiniteDimensional K V] [FiniteDimensional K E] [FiniteDimensional K F]

theorem segre_bound (L : Tri K V (E →ₗ[K] F)) {s : ℕ} (size : ArcSize K s)
    (hs : ∀ a b c, finrank K (range (L a b c)) ≤ s)
    {N : E →ₗ[K] F} (hn : N ∈ Submodule.span K
      (Set.range (fun p : V × V × V => L p.1 p.2.1 p.2.2))) :
    finrank K (range N) ≤ (6 * finrank K V - 4) * s := by
  let M := fun p : V × V × V => L p.1 p.2.1 p.2.2
  obtain ⟨⟨a,b,c⟩,hm⟩ := maximum_rank M (s := s) (fun _ => hs _ _ _)
  let A := L a b c
  have hK := smaller_size size (hs a b c)
  let P : V →ₗ[K] E →ₗ[K] F := (L.flip b).flip c
  let Q := (L a).flip c
  let R := L a b
  let T := range P ⊔ range Q ⊔ range R
  have ha : A ∈ range P := ⟨a,rfl⟩
  have hb : A ∈ range Q := ⟨b,rfl⟩
  have hc : A ∈ range R := ⟨c,rfl⟩
  have ha' : A ∈ range P ⊔ range Q := Submodule.mem_sup_left ha
  have hm' (u v w : V) (t : K) :
      finrank K (range (arc A (P u + Q v + R w)
        (L u v c + L u b w + L a v w) (L u v w) t)) ≤ finrank K (range A) := by
    change finrank K (range (arc (L a b c) (L u b c + L a v c + L a b w)
      (L u v c + L u b w + L a v w) (L u v w) t)) ≤ _
    rw [expand_three]
    exact hm (a + t • u,b + t • v,c + t • w)
  have gen (B : E →ₗ[K] F) (hB : B ∈ T) : ∃ u v w, P u + Q v + R w = B := by
    obtain ⟨z,hz,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hB
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨u,v,w,rfl⟩
  have bound : finrank K (range N) ≤ 2 * finrank K T * finrank K (range A) := by
    apply cubic_compression A hK T (Submodule.mem_sup_left ha') _ M _ hn
    · intro B hB x hx
      obtain ⟨u,v,w,rfl⟩ := gen B hB
      exact tangent_range hK (hm' u v w) hx
    · rintro ⟨u,v,w⟩
      exact ⟨_, Submodule.add_mem_sup
        (Submodule.add_mem_sup (show P u ∈ range P from ⟨u,rfl⟩)
          (show Q v ∈ range Q from ⟨v,rfl⟩)) (show R w ∈ range R from ⟨w,rfl⟩),_,hm' u v w⟩
  by_cases h : A = 0
  · rw [h, LinearMap.range_zero, finrank_bot, mul_zero] at bound
    exact bound.trans (Nat.zero_le _)
  have h1 := overlap _ _ h ha hb
  have h2 := overlap _ _ h ha' hc
  have h3 := P.finrank_range_le
  have h4 := Q.finrank_range_le
  have h5 := R.finrank_range_le
  exact bound.trans (Nat.mul_le_mul (by unfold T; omega) (hs a b c))

theorem veronese_bound (L : Tri K V (E →ₗ[K] F)) {s : ℕ} (size : ArcSize K s)
    (hs : ∀ a, finrank K (range (L a a a)) ≤ s)
    {N : E →ₗ[K] F} (hn : N ∈ Submodule.span K (Set.range fun u => L u u u)) :
    finrank K (range N) ≤ 2 * finrank K V * s := by
  obtain ⟨a,hm⟩ := maximum_rank (fun u => L u u u) hs
  let A := L a a a
  have hK := smaller_size size (hs a)
  let P : V →ₗ[K] E →ₗ[K] F := (L.flip a).flip a + (L a).flip a + L a a
  let T := range P ⊔ Submodule.span K {A}
  have ha : A ∈ T := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton A))
  have dim : finrank K T ≤ finrank K V := by
    by_cases he : A ∈ range P
    · have e : T = range P := sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he))
      rw [e]
      exact P.finrank_range_le
    have h3 : (3 : K) = 0 := by
      by_contra nz
      apply he
      refine ⟨(3 : K)⁻¹ • a,?_⟩
      rw [map_smul, show P a = (3 : K) • A by change A + A + A = _; module]
      exact inv_smul_smul₀ nz A
    have nz : a ≠ 0 := by
      rintro rfl
      exact he (by simp [A])
    have hk : a ∈ ker P := by
      rw [mem_ker,show P a = (3 : K) • A by change A + A + A = _; module,h3,zero_smul]
    have ke : finrank K (ker P) ≠ 0 := by
      intro z
      rw [Submodule.finrank_eq_zero.mp z] at hk
      exact nz hk
    unfold T
    rw [Submodule.finrank_sup_span_singleton he]
    have := P.finrank_range_add_finrank_ker
    omega
  have ht (u : V) (t : K) :
      finrank K (range (arc A (P u) (L u u a + L u a u + L a u u) (L u u u) t))
      ≤ finrank K (range A) := by
    change finrank K (range (arc (L a a a) (L u a a + L a u a + L a a u) _ _ t)) ≤ _
    rw [expand_three]
    exact hm _
  refine (cubic_compression A hK T ha ?_ (fun u => L u u u) ?_ hn).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 dim) (hs a))
  · intro B hB x hx
    obtain ⟨_,⟨u,rfl⟩,C,hC,rfl⟩ := Submodule.mem_sup.mp hB
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hC
    rw [LinearMap.add_apply, LinearMap.smul_apply,hx,smul_zero, add_zero]
    exact tangent_range hK (ht u) hx
  · exact fun u => ⟨P u,Submodule.mem_sup_left (show P u ∈ range P from ⟨u,rfl⟩),_,ht u⟩

end RhoFloor.Track75
