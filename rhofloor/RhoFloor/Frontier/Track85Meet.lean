module

public import RhoFloor.Frontier.Track85And

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Boolean
open Finset

/-- A Boolean vector represented by its support. -/
abbrev Cube (d : ℕ) := Finset (Fin d)
variable {d : ℕ} (f : Cube d → Cube d)

def preserves := ∀ x y, f (x ∩ y) = f x ∩ f y

/-- Without linearity each bit is constantly false or an arbitrary
conjunction, including the empty conjunction. -/
theorem conjunctions : preserves f ↔ ∀ j, (∀ x, j ∉ f x) ∨
    ∃ s : Cube d, ∀ x, j ∈ f x ↔ s ⊆ x := by
  constructor
  · intro h j
    by_cases z : ∀ x, j ∉ f x
    · exact Or.inl z
    right
    push Not at z
    obtain ⟨x,hx⟩ := z
    let u := univ.filter fun y => j ∈ f y
    obtain ⟨s,hs,minimal⟩ := exists_min_image u card ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    have hj := (mem_filter.mp hs).2
    refine ⟨s,fun y => ⟨fun hy => ?_,fun hy => ?_⟩⟩
    · have hm : s ∩ y ∈ u :=
        mem_filter.mpr ⟨mem_univ _,by rw [h]; exact mem_inter.mpr ⟨hj,hy⟩⟩
      have he : s ∩ y = s := eq_of_subset_of_card_le inter_subset_left (minimal _ hm)
      exact he ▸ (inter_subset_right (s₁ := s) (s₂ := y))
    have e := h s y
    rw [inter_eq_left.mpr hy] at e
    exact (mem_inter.mp (show j ∈ f s ∩ f y from e ▸ hj)).2
  intro h x y
  ext j
  rcases h j with z|⟨s,hs⟩
  · simp [z]
  simp [hs,subset_inter_iff]

def relabel (p : Equiv.Perm (Fin d)) (x : Cube d) := x.map p.toEmbedding

theorem all_permutations :
    preserves f ∧ Function.Bijective f ↔ ∃ p, f = relabel p := by
  constructor
  · rintro ⟨h,b⟩
    obtain ⟨z,hz⟩ := b.2 ∅
    have zero : f ∅ = ∅ := by simpa [hz] using h ∅ z
    have exists_bit (i : Fin d) : (f {i}).Nonempty :=
      nonempty_iff_ne_empty.mpr (fun e => singleton_ne_empty i (b.1 (e.trans zero.symm)))
    choose p hp using exists_bit
    have inj : Function.Injective p := by
      intro i k e
      have a := mem_inter.mpr (show p i ∈ f {i} ∧ p i ∈ f {k} from ⟨hp i,e.symm ▸ hp k⟩)
      rw [← h] at a
      by_contra ne
      simp [ne,zero] at a
    let σ := Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩
    refine ⟨σ,?_⟩
    funext x
    ext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    have bit : σ i ∈ f {i} := hp i
    rw [relabel,mem_map]
    constructor
    · intro hi
      refine ⟨i,?_,rfl⟩
      have a := mem_inter.mpr (And.intro bit hi)
      rw [← h] at a
      by_contra ne
      simp [ne,zero] at a
    rintro ⟨k,hk,e⟩
    have a : k = i := σ.injective e
    subst k
    have e' := h {i} x
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr hk)] at e'
    exact (mem_inter.mp (show σ i ∈ f {i} ∩ f x from e' ▸ bit)).2
  rintro ⟨p,rfl⟩
  refine ⟨fun x y => ?_,Finite.injective_iff_bijective.mp ?_⟩
  · exact map_inter _ _
  exact map_injective _

theorem unrestricted_count (n : ℕ) :
    Nat.card {g : Cube n → Cube n // preserves g ∧ Function.Bijective g} = n.factorial := by
  let b : Equiv.Perm (Fin n) → {g : Cube n → Cube n // preserves g ∧ Function.Bijective g} :=
    fun p => ⟨relabel p,(all_permutations _).mpr ⟨p,rfl⟩⟩
  have hb : Function.Bijective b := by
    constructor
    · intro p q h
      apply Equiv.ext
      intro i
      have he : relabel p {i} = relabel q {i} := congrFun (congrArg Subtype.val h) _
      simpa [relabel] using he
    intro g
    obtain ⟨p,hp⟩ := (all_permutations _).mp g.property
    exact ⟨p,Subtype.ext hp.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective b hb)]
  simp [Nat.card_eq_fintype_card,Fintype.card_perm]

end RhoFloor.Track85.Boolean
