module
public import RhoFloor.Frontier.Track112Diagonal

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

-- Edges have identities. The endpoint set may have just one member.
variable {I V : Type} [DecidableEq V] (p : I → Finset V)
def ends (s : Finset I) := s.biUnion p
def touches (s : Finset I) (b : Finset V) := s.filter fun i => ∃ v ∈ p i, v ∈ b

theorem ends_mono {s t : Finset I} (h : s ⊆ t) : ends p s ⊆ ends p t :=
  biUnion_subset_biUnion_of_subset_left p h

theorem ends_union (s t : Finset I) :
    ends p (s ∪ t) = ends p s ∪ ends p t := by ext; simp [ends]; grind

theorem ends_size (two : ∀ i, #(p i) ≤ 2) (s : Finset I) : #(ends p s) ≤ 2*#s :=
  card_biUnion_le.trans ((sum_le_sum fun i _ => two i).trans (by simp [mul_comm]))

-- A tree certificate keeps short connecting paths simultaneously for every
-- subset of the ball. No orientation or choice of simple graph is needed.
def TreeBall (s : Finset I) (r : ℕ) (b : Finset V) (t : Finset I) :=
  t ⊆ s ∧ #t < #b ∧ ∀ a ⊆ b, ∃ u ⊆ t, #u ≤ r*#a ∧ #(a ∪ ends p u) ≤ #u+1

theorem tree_step (two : ∀ i, #(p i) ≤ 2) {s t : Finset I} {b : Finset V} {r : ℕ}
    (h : TreeBall p s r b t) :
    ∃ u, TreeBall p s (r+1) (b ∪ ends p (touches p s b)) u := by
  let c := b ∪ ends p (touches p s b)
  have pick (v) (hv : v ∈ c \ b) : ∃ i ∈ s, ∃ w ∈ b, v ∈ p i ∧ w ∈ p i := by
    obtain ⟨m,n⟩ := mem_sdiff.mp hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp ((mem_union.mp m).resolve_left n)
    obtain ⟨iS,w,wi,wb⟩ := mem_filter.mp hi
    exact ⟨i,iS,w,wb,vi,wi⟩
  by_cases empty : (c \ b) = ∅
  · have : c = b := Subset.antisymm (sdiff_eq_empty_iff_subset.mp empty) (subset_union_left)
    change ∃ u, TreeBall p s (r+1) c u
    rw [this]
    refine ⟨t,h.1,h.2.1,fun a ha => ?_⟩
    obtain ⟨u,hu,l,k⟩ := h.2.2 a ha
    exact ⟨u,hu,l.trans (Nat.mul_le_mul_right _ (Nat.le_succ r)),k⟩
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨i,_,_⟩ := pick v hv
  let _ : Nonempty I := ⟨i⟩
  let _ : Nonempty V := ⟨v⟩
  choose! f hf g hg hvf hgf using pick
  let z := c \ b
  have new (x) (hx : x ∈ z) : x ∈ p (f x) := hvf x hx
  have step (x) (hx : x ∈ z) : p (f x) ⊆ {x,g x} := by
    have ne : x ≠ g x := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ hg x hx)
    have eq : ({x,g x} : Finset V) = p (f x) :=
      eq_of_subset_of_card_le (by intro y hy; simp at hy; rcases hy with rfl|rfl; exact new _ hx; exact hgf _ hx) (by simpa [ne] using two (f x))
    exact eq.ge
  have count (a : Finset V) (ha : a ⊆ z) : #(a.image f) = #a := by
    apply card_image_of_injOn
    intro x hx y hy e
    have m := new x (ha hx)
    rw [e] at m
    rcases mem_insert.mp (step y (ha hy) m) with l|l
    · exact l
    exact ((mem_sdiff.mp (ha hx)).2 ((mem_singleton.mp l).symm ▸ hg y (ha hy))).elim
  refine ⟨t ∪ z.image f,union_subset h.1 (image_subset_iff.mpr hf),?_,fun a ha => ?_⟩
  · have le := card_union_le t (z.image f)
    rw [count z Subset.rfl] at le
    have e : #z + #b = #c := card_sdiff_add_card_eq_card subset_union_left
    change _ < #c
    exact le.trans_lt (by have := h.2.1; omega)
  let d := a \ b
  have dz : d ⊆ z := sdiff_subset_sdiff ha Subset.rfl
  let a' := a ∩ b ∪ d.image g
  have sub : a' ⊆ b := union_subset inter_subset_right (image_subset_iff.mpr fun x hx => hg x (dz hx))
  have bound : #a' ≤ #a := (card_union_le ..).trans
    ((Nat.add_le_add_left card_image_le _).trans (by
      have : #d + #(a ∩ b) = #a := card_sdiff_add_card_inter a b
      omega))
  obtain ⟨u,ut,sz,tree⟩ := h.2.2 a' sub
  let e := d.image f
  let w := e \ u
  have eu : u ∪ w = u ∪ e := by ext; simp [w]
  have size : #(u ∪ e) = #u + #w := by
    rw [← eu,card_union_of_disjoint (by exact disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h)]
  refine ⟨u ∪ e,union_subset_union ut (image_mono f dz),?_,?_⟩
  · rw [size,add_mul,one_mul]
    exact Nat.add_le_add (sz.trans (Nat.mul_le_mul_left _ bound))
      ((card_le_card sdiff_subset).trans (card_image_le.trans (card_le_card sdiff_subset)))
  let fresh := d.filter fun x => f x ∉ u
  have fw : fresh.image f = w := by ext; simp [fresh,w,e]; grind
  have fc : #fresh = #w := fw ▸ (count fresh ((filter_subset ..).trans dz)).symm
  have cover : a ∪ ends p (u ∪ e) ⊆ (a' ∪ ends p u) ∪ fresh := by
    have covered (x) (hx : x ∈ d) : x ∈ (a' ∪ ends p u) ∪ fresh := by
      by_cases present : f x ∈ u
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨_,present,new x (dz hx)⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hx,present⟩)
    rw [ends_union]
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · by_cases xb : x ∈ b
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,xb⟩)))
      exact covered x (mem_sdiff.mpr ⟨hx,xb⟩)
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ (mem_union_right _ hx)
    obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rcases mem_insert.mp (step y (dz hy) xj) with rfl|l
    · exact covered _ hy
    rw [mem_singleton.mp l]
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hy)))
  rw [size]
  exact (card_le_card cover).trans ((card_union_le ..).trans (by omega))

theorem tree_ball (two : ∀ i, #(p i) ≤ 2) (s : Finset I) (v : V) (r : ℕ) :
    ∃ b t, b ⊆ insert v (ends p s) ∧ TreeBall p s r b t := by
  induction r with
  | zero =>
    refine ⟨{v},∅,by simp,empty_subset _,by simp,fun a ha => ⟨∅,empty_subset _,by simp,?_⟩⟩
    simpa [ends] using card_le_card ha
  | succ r ih =>
    obtain ⟨b,t,sub,h⟩ := ih
    obtain ⟨u,hu⟩ := tree_step p two h
    exact ⟨_,u,union_subset sub ((ends_mono p (filter_subset ..)).trans (subset_insert ..)),hu⟩

end RhoFloor.Track116
