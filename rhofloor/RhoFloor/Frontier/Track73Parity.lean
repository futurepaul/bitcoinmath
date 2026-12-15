module

public import RhoFloor.Frontier.Track73Locality
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace RhoFloor.Track73.Oracle
open Finset
noncomputable section

abbrev Wire := TT → Bool

def depends (f : Wire) : Finset (Fin 16) :=
  univ.filter fun i => f (1#16 <<< i.val) ≠ f 0

/-- A straight-line binary circuit, retaining all earlier wires for arbitrary fanout. -/
inductive Binary : ℕ → Finset Wire → Prop where
  | inputs (s : Finset Wire) (h : ∀ f ∈ s, (depends f).card ≤ 1) : Binary 0 s
  | gate {n : ℕ} {s : Finset Wire} (h : Binary n s) (f g : Wire) (hf : f ∈ s) (hg : g ∈ s)
      (op : Bool → Bool → Bool) [DecidableEq Wire] :
      Binary (n+1) (insert (fun x => op (f x) (g x)) s)

theorem binary_support {n : ℕ} {s : Finset Wire} (h : Binary n s)
    (t : Finset Wire) (ht : t ⊆ s) : (t.biUnion depends).card ≤ n+t.card := by
  classical
  induction h generalizing t with
  | inputs s h =>
    apply card_biUnion_le.trans
    have e := sum_le_sum (s := t) (fun i hi => h i (ht hi))
    simpa using e
  | @gate n s h f g hf hg op inst ih =>
    let a : Wire := fun x => op (f x) (g x)
    by_cases ha : a ∈ t
    · let u := insert f (insert g (t.erase a))
      have sub : u ⊆ s := by
        refine insert_subset hf (insert_subset hg ?_)
        intro x hx
        exact (mem_insert.mp (ht (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      have inc : t.biUnion depends ⊆ u.biUnion depends := by
        intro j hj
        obtain ⟨w,hw,hj⟩ := mem_biUnion.mp hj
        by_cases he : w = a
        · subst w
          have he := (mem_filter.mp hj).2
          by_cases h₁ : f (1#16 <<< j.val) = f 0
          · have h₂ : g (1#16 <<< j.val) ≠ g 0 := by
              intro h₂; apply he; unfold a; rw [h₁,h₂]
            exact mem_biUnion.mpr ⟨g,by simp [u],mem_filter.mpr ⟨mem_univ _,h₂⟩⟩
          exact mem_biUnion.mpr ⟨f,by simp [u],mem_filter.mpr ⟨mem_univ _,h₁⟩⟩
        exact mem_biUnion.mpr ⟨w,mem_insert_of_mem (mem_insert_of_mem
          (mem_erase.mpr ⟨he,hw⟩)),hj⟩
      apply (card_le_card inc).trans ((ih u sub).trans ?_)
      have hu : u.card ≤ (t.erase a).card + 2 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
      rw [card_erase_of_mem ha] at hu
      have := card_pos.mpr (show t.Nonempty from ⟨_,ha⟩)
      omega
    have sub : t ⊆ s := fun x hx =>
      (mem_insert.mp (ht hx)).resolve_left (fun e => ha ((show x = a from e) ▸ hx))
    exact (ih t sub).trans (by omega)

theorem binary_floor {n : ℕ} {s : Finset Wire} (h : Binary n s)
    (hout : fifteenXors ∈ s) : 15 ≤ n := by
  classical
  have hp := binary_support h {fifteenXors} (singleton_subset_iff.mpr hout)
  have hd : depends fifteenXors = univ := by
    ext i
    have hx : ∀ j : Fin 16, fifteenXors (1#16 <<< j.val) ≠ fifteenXors 0 := by decide +kernel
    exact iff_of_true (mem_filter.mpr ⟨mem_univ _,hx i⟩) (mem_univ _)
  simp [hd] at hp
  omega
