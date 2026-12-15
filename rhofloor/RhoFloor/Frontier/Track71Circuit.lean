module

public import RhoFloor.Frontier.Track71Flow
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace RhoFloor.Track71
open Finset

abbrev Wire (n ctrl s : ℕ) := (Fin n ⊕ Fin ctrl) ⊕ Fin s

variable {n ctrl s : ℕ}

def level : Wire n ctrl s → ℕ
  | .inl _ => 0
  | .inr g => g.val + 1

/-- A topological numbering. Repeated inputs, arbitrary binary truth tables
and arbitrarily many uses of any wire are allowed. -/
structure BoolCircuit (n ctrl : ℕ) where
  size : ℕ
  arg : Fin size → Bool → Wire n ctrl size
  early : ∀ g b, level (arg g b) < g.val + 1
  gate : Fin size → Bool → Bool → Bool
  outWire : Fin n → Wire n ctrl size

namespace BoolCircuit
variable (C : BoolCircuit n ctrl)

abbrev W := Wire n ctrl C.size
abbrev Slot := Fin C.size × Bool
abbrev Node := C.W ⊕ C.Slot

def eval (x : Fin n → Bool) (y : Fin ctrl → Bool) : C.W → Bool
  | .inl (.inl i) => x i
  | .inl (.inr j) => y j
  | .inr g => C.gate g (eval x y (C.arg g false)) (eval x y (C.arg g true))
termination_by w => level w
decreasing_by all_goals exact C.early _ _

def ComputesShift (enc : Fin n → Fin ctrl → Bool) :=
  ∀ (x : Fin n → Bool) (k j : Fin n), C.eval x (enc k) (C.outWire j) = x (j + k)

theorem computesShift_outWire_injective {enc : Fin n → Fin ctrl → Bool}
    (hc : C.ComputesShift enc) : Function.Injective C.outWire := by
  intro i j e
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  let x := fun t => decide (i = t)
  have h := hc x 0 i
  rw [e, hc, add_zero, add_zero] at h
  simpa [x] using h

def source (a : C.Slot) := C.arg a.1 a.2
def target (a : C.Slot) : C.Node := .inl (.inr a.1)

/-- The order of uses within a comb can be chosen independently of the DAG. -/
noncomputable def index (a : C.Slot) : ℕ := (Fintype.equivFin C.Slot a).val + 1

noncomputable def prior (a : C.Slot) :=
  univ.filter fun b => C.source b = C.source a ∧ C.index b < C.index a

noncomputable def parent (a : C.Slot) : C.Node :=
  if h : (C.prior a).Nonempty then
    .inr (C.prior a |>.exists_max_image C.index h).choose
  else .inl (C.source a)

def origin : C.Node → C.W
  | .inl w => w
  | .inr a => C.source a

noncomputable def place : C.Node → ℕ
  | .inl _ => 0
  | .inr a => C.index a

theorem parent_spec (a : C.Slot) :
    C.origin (C.parent a) = C.source a ∧ C.place (C.parent a) < C.index a ∧
    ∀ b ∈ C.prior a, C.index b ≤ C.place (C.parent a) := by
  unfold parent
  split
  · rename_i h
    obtain ⟨hm,hmax⟩ := (exists_max_image (C.prior a) C.index h).choose_spec
    obtain ⟨_,he,hl⟩ := mem_filter.mp hm
    exact ⟨he,hl,hmax⟩
  · rename_i h
    exact ⟨rfl, Nat.succ_pos _, fun b hb => (h ⟨b,hb⟩).elim⟩

theorem parent_injective : Function.Injective C.parent := by
  have mono (a b : C.Slot) (e : C.parent a = C.parent b) : C.index b ≤ C.index a := by
    by_contra! h
    have hs := (C.parent_spec a).1.symm.trans
      ((congrArg C.origin e).trans (C.parent_spec b).1)
    have ht := (C.parent_spec b).2.2 a (mem_filter.mpr ⟨mem_univ _,hs,h⟩)
    rw [← e] at ht
    exact (C.parent_spec a).2.1.not_ge ht
  intro a b e
  apply (Fintype.equivFin C.Slot).injective
  exact Fin.ext (Nat.succ.inj (le_antisymm (mono _ _ e.symm) (mono _ _ e)))

/-- The first coordinate is the source gate level, the second counts uses. -/
noncomputable def time (z : C.Node) : ℕ :=
  level (C.origin z) * (Fintype.card C.Slot + 1) + C.place z

theorem parent_time (a : C.Slot) : C.time (C.parent a) < C.time (.inr a) := by
  unfold time
  rw [(C.parent_spec a).1]
  exact Nat.add_lt_add_left (C.parent_spec a).2.1 _

theorem target_time (a : C.Slot) : C.time (.inr a) < C.time (C.target a) := by
  have h := Nat.mul_le_mul_right (Fintype.card C.Slot + 1) (C.early a.1 a.2)
  rw [Nat.succ_mul] at h
  have hi := (Fintype.equivFin C.Slot a).isLt
  change level (C.arg a.1 a.2) * _ + ((Fintype.equivFin C.Slot a).val + 1) <
    (a.1.val + 1) * (Fintype.card C.Slot + 1) + 0
  omega

def link (x y : C.Node) :=
  (∃ a, x = C.parent a ∧ y = .inr a) ∨ (∃ a, x = .inr a ∧ y = C.target a)

theorem link_time {x y : C.Node} (h : C.link x y) : C.time x < C.time y := by
  rcases h with ⟨a,rfl,rfl⟩ | ⟨a,rfl,rfl⟩
  · exact C.parent_time a
  · exact C.target_time a

noncomputable def balancedGraph : UGraph C.Node where
  adj x y := C.link x y ∨ C.link y x
  symm h := h.symm
  loopless x h := lt_irrefl (C.time x) (C.link_time (h.elim id id))
  dec := Classical.decRel _

theorem balanced_edges : #(edgeSet C.balancedGraph) ≤ 4 * C.size := by
  let first := univ.image fun a => s(C.parent a, Sum.inr a)
  let last := univ.image fun a => s(Sum.inr a, C.target a)
  have inc {x y} (h : C.link x y) : s(x,y) ∈ first ∪ last := by
    rcases h with ⟨a,rfl,rfl⟩ | ⟨a,rfl,rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ a))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ a))
  have sub : edgeSet C.balancedGraph ⊆ first ∪ last := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edges]
      rintro (h | h)
      · exact inc h
      · rw [Sym2.eq_swap]
        exact inc h
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  refine (Nat.add_le_add (card_image_le (s := @univ C.Slot _))
    (card_image_le (s := @univ C.Slot _))).trans ?_
  simp [Slot,Fintype.card_prod]
  omega

theorem out_unique {x y z : C.Node} (hy : C.link x y) (hz : C.link x z)
    (hw : ∃ w, x = .inl w) : y = z := by
  obtain ⟨w,rfl⟩ := hw
  rcases hy with ⟨a,ha,rfl⟩ | ⟨_,h,_⟩
  · rcases hz with ⟨b,hb,rfl⟩ | ⟨_,h,_⟩
    · rw [C.parent_injective (ha.symm.trans hb)]
    · contradiction
  · contradiction

theorem balanced_degree : MaxDeg C.balancedGraph 3 := by
  intro x
  classical
  let incoming := univ.filter fun y => C.link y x
  let outgoing := univ.filter fun y => C.link x y
  have sub : neighbors C.balancedGraph x ⊆ incoming ∪ outgoing := by
    intro y hy
    rcases (mem_neighbors _).mp hy with h|h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  cases x with
  | inl w =>
    have hi : #incoming ≤ 2 := by
      have h : Set.InjOn (fun z : C.Node => z.elim (fun _ => false) Prod.snd) ↑incoming := by
        intro y hy z hz he
        rcases (mem_filter.mp hy).2 with ⟨_,_,h⟩|⟨a,rfl,ha⟩
        · contradiction
        rcases (mem_filter.mp hz).2 with ⟨_,_,h⟩|⟨b,rfl,hb⟩
        · contradiction
        exact congrArg Sum.inr (Prod.ext (Sum.inr.inj (Sum.inl.inj (ha.symm.trans hb))) he)
      simpa using card_le_card_of_injOn _ (fun _ _ => mem_univ _) h
    have ho : #outgoing ≤ 1 := card_le_one.mpr fun _ hy _ hz =>
      C.out_unique (mem_filter.mp hy).2 (mem_filter.mp hz).2 ⟨w,rfl⟩
    omega
  | inr a =>
    have ho : outgoing ⊆ insert (C.target a) (univ.filter fun y =>
        ∃ b, (Sum.inr a : C.Node) = C.parent b ∧ y = .inr b) := by
      intro y hy
      rcases (mem_filter.mp hy).2 with h | ⟨b,e,rfl⟩
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)
      · cases e
        exact mem_insert_self _ _
    have hb : #(univ.filter fun y : C.Node => ∃ b, (Sum.inr a : C.Node) = C.parent b ∧
        y = .inr b) ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      obtain ⟨b,eb,rfl⟩ := (mem_filter.mp hy).2
      obtain ⟨c,ec,rfl⟩ := (mem_filter.mp hz).2
      rw [C.parent_injective (eb.symm.trans ec)]
    have h1 : #incoming ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      rcases (mem_filter.mp hy).2 with ⟨b,rfl,hb⟩|⟨b,_,hb⟩
      · rcases (mem_filter.mp hz).2 with ⟨c,rfl,hc⟩|⟨c,_,hc⟩
        · cases hb
          cases hc
          rfl
        · cases hc
      · cases hb
    have h2 := (card_le_card ho).trans (card_insert_le _ _)
    omega

end BoolCircuit
end RhoFloor.Track71
