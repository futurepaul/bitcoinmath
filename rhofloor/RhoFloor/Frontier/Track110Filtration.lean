module
public import RhoFloor.Frontier.Track110Base

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module Bit V]
open Submodule

/-- K stores explicit tests, W also contains forced zero coordinates.
Known reads leave the state unchanged. -/
inductive Revealed : Submodule Bit V → Submodule Bit V → ℕ → ℕ → ℕ → Prop where
  | start : Revealed ⊥ ⊥ 0 0 0
  | fresh {K W f b u} (past : Revealed K W f b u) (r : V) (new : r ∉ W) :
      Revealed (K ⊔ span Bit {r}) (W ⊔ span Bit {r}) (f+1) b u
  | dependent {K W f b u} (past : Revealed K W f b u) (r : V) (new : r ∉ K) (old : r ∈ W) :
      Revealed (K ⊔ span Bit {r}) W f (b+1) u
  | inactive {K W f b u} (past : Revealed K W f b u) (e : V) (next : e ∉ W) :
      Revealed K (W ⊔ span Bit {e}) f b (u+1)

theorem ranks [FiniteDimensional Bit V] {K W : Submodule Bit V} {f b u : ℕ}
    (history : Revealed K W f b u) :
    K ≤ W ∧ finrank Bit K = f+b ∧ finrank Bit W = f+u := by
  induction history with
  | start => simp
  | fresh _ _ new ih =>
    obtain ⟨le,hk,hw⟩ := ih
    rw [finrank_sup_span_singleton (fun h => new (le h)),finrank_sup_span_singleton new]
    exact ⟨sup_le_sup_right le _,by omega,by omega⟩
  | dependent _ _ new old ih =>
    rw [finrank_sup_span_singleton new]
    exact ⟨sup_le ih.1 (span_le.mpr (Set.singleton_subset_iff.mpr old)),by omega,ih.2.2⟩
  | inactive _ _ next ih =>
    rw [finrank_sup_span_singleton next]
    exact ⟨ih.1.trans le_sup_left,ih.2.1,by omega⟩

theorem dependent_limit [FiniteDimensional Bit V] {K W : Submodule Bit V} {f b u : ℕ}
    (history : Revealed K W f b u) : b ≤ u := by
  obtain ⟨le,hk,hw⟩ := ranks history
  have := finrank_mono le
  omega

theorem later_unit {s : ℕ} (W : Submodule Bit (Cube s)) (i : Fin s)
    (past : ∀ r ∈ W, r i = 0) : (Pi.single i 1 : Cube s) ∉ W := by
  intro h
  simpa using past _ h

/-- Uniform mass restricts to uniform mass at each answer. The chosen row
can depend on the entire transcript represented by S. -/
theorem condition_uniform {X : Type} (S : Finset X) (mass : X → ℝ) (w : ℝ)
    (uniform : ∀ x ∈ S, mass x = w) (r : X → Bit) (a : Bit) :
    ∀ x ∈ S.filter (fun y => r y = a), mass x = w := by
  exact fun x hx => uniform x (mem_filter.mp hx).1

theorem append_uniform {X : Type} (S : Finset X) (mass : X → ℝ) (w : ℝ)
    (uniform : ∀ x ∈ S, mass x = w) (idle : Bool) :
    let T := if idle then ({0} : Finset Bit) else univ
    (∀ z ∈ S ×ˢ T, mass z.1 / T.card = if idle then w else w/2) ∧
    (∑ z ∈ S ×ˢ T, mass z.1 / T.card) = ∑ x ∈ S, mass x := by
  intro T
  have h : T.card = if idle then 1 else 2 := by cases idle <;> simp [T,Bit,ZMod.card]
  constructor
  · intro z hz
    rw [uniform _ (mem_product.mp hz).1,h]
    cases idle <;> simp
  rw [sum_product]
  apply sum_congr rfl
  intro x _
  simp only [sum_const,nsmul_eq_mul,h]
  cases idle <;> norm_num; ring

theorem fair_row [FiniteDimensional Bit V] [Fintype V] (W : Submodule Bit (Dual Bit V))
    (r : Dual Bit V) (fresh : r ∉ W) (x : V) (a : Bit) :
    #{y | y-x ∈ W.dualCoannihilator ∧ r y = a} =
    #{y | y-x ∈ W.dualCoannihilator ∧ r y ≠ a} := by
  have miss : r ∉ W.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [mem_dualAnnihilator] at miss
  push Not at miss
  obtain ⟨v,hv,ne⟩ := miss
  have flip : ∀ t b c : Bit, c ≠ 0 → (t = b ↔ t+c ≠ b) := by unfold Bit; decide
  apply card_equiv (Equiv.addRight v)
  intro y
  simp only [mem_filter,mem_univ,true_and,Equiv.coe_addRight,map_add,add_sub_right_comm,
    ← flip _ _ _ ne]
  apply and_congr_left'
  exact ⟨fun h => add_mem h hv,fun h => by simpa using sub_mem h hv⟩

theorem omit_checks {q : ℕ} (K : Fin q → Dual Bit V) (R : Finset (Fin q))
    (I : Set (Dual Bit V)) (d d' : V)
    (inactive : ∀ r ∈ I, r d = r d')
    (fresh : ∀ j ∈ R, K j d = K j d')
    (dependent : ∀ i ∉ R, K i ∈ span Bit (I ∪ K '' {j | j < i})) :
    ∀ i, K i d = K i d' := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i ∈ R
    · exact fresh i hi
    let L : Dual Bit V →ₗ[Bit] Bit := LinearMap.applyₗ (R := Bit) (d-d')
    have h : span Bit (I ∪ K '' {j | j < i}) ≤ L.ker := by
      apply span_le.mpr
      intro r hr
      change r (d-d') = 0
      rw [map_sub,sub_eq_zero]
      rcases hr with hr|⟨j,hj,rfl⟩
      · exact inactive r hr
      exact ih _ hj
    have eq : K i (d-d') = 0 := h (dependent i hi)
    rwa [map_sub,sub_eq_zero] at eq

end
end RhoFloor.Track110
