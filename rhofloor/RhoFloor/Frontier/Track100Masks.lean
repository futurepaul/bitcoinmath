module

public import RhoFloor.Frontier.Track100TwoPoint
public import RhoFloor.Frontier.Track67Cleanup
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

variable {m n j k : ℕ}

/-- A section fixes the guard, leaves the scalar inputs free and freezes
the target if necessary. Every coordinate of the section is affine. -/
def sections (P : Cube n → Cube n) (f : Word (Cube m)) : Prop :=
  ∀ i : Fin n, ∃ e : Cube m → Cube n, aff (coords e) ≤ aff (coords id) ∧
    ∀ x, P (e x) = e x + Pi.single i (f x)

private theorem restrict_history {S : Space (Cube n)} (e : Cube m → Cube n)
    (he : aff (coords e) ≤ aff (coords id)) (hist : Program (aff (coords id)) j S) :
    ∃ W, Program (aff (coords id)) j W ∧ ∀ a ∈ S, a ∘ e ∈ W := by
  induction hist with
  | start =>
    refine ⟨_,.start,?_⟩
    have eq : (aff (coords (id : Cube n → Cube n))).map (LinearMap.funLeft B B e) =
        aff (coords e) := by
      rw [aff,lin,Submodule.map_sup,one_eq_span,map_span,map_span,Set.image_singleton,
        ← Set.range_comp,aff,one_eq_span]
      rfl
    intro a ha
    apply he
    rw [← eq]
    exact ⟨a,ha,rfl⟩
  | @gate j S a b _ ha hb ih =>
    obtain ⟨W,hW,r⟩ := ih
    refine ⟨_,.gate hW (r _ ha) (r _ hb),?_⟩
    intro x hx
    rcases cases_plus hx with h|⟨y,hy,rfl⟩
    · exact mem_sup_left (r _ h)
    exact add_mem (mem_sup_left (r _ hy)) (new_mem _ _)

theorem scalar_from_mask {P : Cube n → Cube n} {f : Word (Cube m)} (sec : sections P f)
    {g : Word (Cube n)} (hg : g ∈ lin (coords P)) (nz : g ≠ 0)
    (cost : Cheap (aff (coords id)) j g) : Cheap (aff (coords id)) j f := by
  classical
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun B).mp hg
  have some_c : ∃ i, c i ≠ 0 := by
    by_contra! hn
    apply nz
    rw [← hc]
    simp [hn]
  obtain ⟨i,hi⟩ := some_c
  have one := (bit _).resolve_left hi
  obtain ⟨e,he,flip⟩ := sec i
  obtain ⟨t,tj,W,hW,hgW⟩ := cost
  obtain ⟨T,hT,inc⟩ := restrict_history e he hW
  have correction : ∑ l, c l • coords e l ∈ T :=
    sum_mem fun l _ => T.smul_mem _ (hT.le (he (aff_mem _ _)))
  refine ⟨t,tj,T,hT,?_⟩
  have eq : g ∘ e + ∑ l, c l • coords e l = f := by
    ext x
    simp only [← hc,Function.comp_apply,Finset.sum_apply,coords,Pi.add_apply,Pi.smul_apply,
      flip,Pi.single_apply,smul_add,Finset.sum_add_distrib]
    rw [add_right_comm,twice,zero_add]
    simp [one]
  rw [← eq]
  exact T.add_mem (inc _ hgW) correction

theorem kill_last {P : Equiv.Perm (Cube n)} {W : Space (Cube n)} (hn : 0 < n)
    (hist : Program (aff (coords id)) j W) (out : lin (coords P) ≤ W) :
    ∃ g ∈ lin (coords P), g ≠ 0 ∧ Cheap (aff (coords id)) (j-(n-1)) g := by
  obtain ⟨T,ht,tail⟩ := split_history hist (j-(n-1))
  have dimP : dim (lin (coords P)) = n :=
    (finrank_span_eq_card (coord_indep P.surjective)).trans (Fintype.card_fin _)
  have sub : T ⊔ lin (coords P) ≤ W := sup_le tail.le out
  have ub : dim (T ⊔ lin (coords P)) ≤ dim T + (j-(j-(n-1))) :=
    (finrank_mono sub).trans tail.cost
  have good : T ⊓ lin (coords P) ≠ ⊥ := by
    intro h
    have eq := finrank_sup_add_finrank_inf_eq T (lin (coords P))
    rw [h,finrank_bot] at eq
    unfold dim at *
    rw [dimP,add_zero] at eq
    rw [eq] at ub
    have limit := Nat.le_of_add_le_add_left ub
    omega
  obtain ⟨g,⟨a,b⟩,c⟩ := (Submodule.ne_bot_iff _).mp good
  exact ⟨g,b,c,_,min_le_right ..,T,ht,a⟩

def vectorCost (P : Cube n → Cube n) (j : ℕ) : Prop :=
  ∃ W, Program (aff (coords id)) j W ∧ lin (coords P) ≤ W

theorem clean_to_vector (C : CleanToffoliCircuit n) (P : Cube n → Cube n)
    (comp : C.computes P) : ∃ j ≤ C.toffolis, vectorCost P j := by
  obtain ⟨j,hj,h⟩ := C.trace.program
  rw [clean_span] at h
  have last := C.trace.right
  rw [comp,clean_span] at last
  exact ⟨j,hj,_,h,le_sup_right.trans last⟩

theorem vector_bound (P : Equiv.Perm (Cube n)) (f : Word (Cube m))
    (hn : 0 < n) (hm : 0 < m) (hk : k ≤ m)
    (hard : directional k f) (sec : sections P f) (cost : vectorCost P j) :
    n-1 + (m-k+(m+1)/2) ≤ j := by
  obtain ⟨W,hW,out⟩ := cost
  obtain ⟨g,hg,nz,c⟩ := kill_last hn hW out
  have := two_point_bound f hard hk (scalar_from_mask sec hg nz c)
  omega

theorem clean_bound (P : Equiv.Perm (Cube n)) (f : Word (Cube m))
    (hn : 0 < n) (hm : 0 < m) (hk : k ≤ m)
    (hard : directional k f) (sec : sections P f)
    (C : CleanToffoliCircuit n) (comp : C.computes P) :
    n-1 + (m-k+(m+1)/2) ≤ C.toffolis := by
  obtain ⟨j,hj,c⟩ := clean_to_vector C P comp
  exact (vector_bound P f hn hm hk hard sec c).trans hj

end RhoFloor.Track100
