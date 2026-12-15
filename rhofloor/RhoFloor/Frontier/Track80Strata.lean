module

public import RhoFloor.Frontier.Track80Walls

/-! Turning locally chosen tests into a dictionary of global polynomials. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Strata
open RhoFloor.Track67 Finset Submodule
open scoped Classical

variable {n k s : ℕ} {V S P : Bank n} {f a : Signal n} {I : Type}

def holds (D : Finset (Signal n)) (x : Cube n) := ∀ p ∈ D, p x = 1

/-- A leaf is a conjunction of literals. Empty leaves do no harm. -/
def Cells (V : Bank n) (D : I → Finset (Signal n)) :=
  (∀ x, ∃! i, holds (D i) x) ∧
  ∀ i x y, holds (D i) x → holds (D i) y → Same V x y

def Cover (V S : Bank n) (k : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (D : I → Finset (Signal n)) (C : Finset (Signal n)),
    Fintype.card I = 2^k ∧ Cells V D ∧ (∀ i, D i ⊆ C) ∧ (∀ p ∈ C, p ∈ S) ∧
    C.card ≤ 2*(2^k-1)

theorem initial (S : Bank n) : Cover 1 S 0 := by
  refine ⟨Unit,inferInstance,fun _ => ∅,∅,by simp,⟨?_,fun _ x y _ _ => same_one x y⟩,
    fun _ => le_rfl,by simp,by simp⟩
  exact fun _ => ⟨(),by simp [holds],fun _ _ => rfl⟩

theorem representative {D : I → Finset (Signal n)} (h : Cells V D) (hf : f ∈ flat V S) :
    ∃ p : I → Signal n, (∀ i, p i ∈ S) ∧ ∀ i x, holds (D i) x → f x = p i x := by
  have get (i : I) : ∃ q ∈ S, ∀ x, holds (D i) x → f x = q x := by
    by_cases e : ∃ x, holds (D i) x
    · obtain ⟨x,hx⟩ := e
      obtain ⟨q,hq,eq⟩ := hf x
      exact ⟨_,hq,fun y hy => eq y (h.2 i x y hx hy)⟩
    exact ⟨0,zero_mem _,fun x hx => (e ⟨x,hx⟩).elim⟩
  choose p hp ep using get
  exact ⟨p,hp,ep⟩

theorem refine_cover (h : Cover V S k) (ho : 1 ≤ S) (ha : a ∈ flat V S) :
    Cover (plus V a) S (k+1) := by
  obtain ⟨I,fin,D,C,hi,hc,hd,hC,hs⟩ := h
  obtain ⟨p,hp,e⟩ := representative hc ha
  let lit (i : I × B) : Signal n := p i.1 + (fun _ => i.2+1)
  let T (i : I × B) := insert (lit i) (D i.1)
  have hl (i : I × B) (x : Cube n) :
      holds (T i) x ↔ holds (D i.1) x ∧ a x = i.2 := by
    have test : ∀ b c : B, b+(c+1) = 1 ↔ b = c := by decide
    change (∀ q ∈ insert (lit i) (D i.1), q x = 1) ↔ _
    rw [forall_mem_insert,and_comm]
    apply and_congr_right
    intro hx
    rw [e _ _ hx]; exact test _ _
  have hi' : Fintype.card (I × B) = 2^(k+1) := by
    rw [Fintype.card_prod,hi,show Fintype.card B = 2 from ZMod.card _,pow_succ]
  refine ⟨I × B,inferInstance,T,C ∪ univ.image lit,hi',⟨?_,?_⟩,?_,?_,?_⟩
  · intro x
    obtain ⟨i,hh,eq⟩ := hc.1 x
    exact ⟨(i,a x),(hl _ _).mpr ⟨hh,rfl⟩,fun j hj => Prod.ext
      (eq _ ((hl j x).mp hj).1) ((hl j x).mp hj).2.symm⟩
  · intro i x y hx hy
    rw [hl] at hx hy
    exact same_plus.mpr ⟨hc.2 _ _ _ hx.1 hy.1,hx.2.trans hy.2.symm⟩
  · intro i q hq
    rcases mem_insert.mp hq with rfl|hm
    · exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    exact mem_union_left _ (hd _ hm)
  · intro q hq
    rcases mem_union.mp hq with hm|hm
    · exact hC _ hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact add_mem (hp _) (const_mem _ ho)
  · have h1 := card_union_le C (univ.image lit)
    have h2 := card_image_le (s := univ) (f := lit)
    rw [card_univ,hi'] at h2
    rw [pow_succ] at *
    have := Nat.two_pow_pos k
    omega

theorem tri_cover (h : Tests .tri k V) : Cover V (Q n) k := by
  induction h with
  | start => exact initial _
  | step _ ha ih => exact refine_cover ih (unitA.trans aq) ha

/-- On each old cell, freezing just the first operand makes the new wire affine. -/
theorem affine_cover (h : Program (A n) s P) :
    ∃ V, Cover V (A n) s ∧ P ≤ flat V (A n) := by
  induction h with
  | start => exact ⟨_,initial _,global_flat⟩
  | @gate j P a b _ ha hb ih =>
    obtain ⟨V,hV,hS⟩ := ih
    exact ⟨_,refine_cover hV unitA (hS ha),plus_le (hS.trans (refine_flat le_sup_left))
      (flat_scale (frozen (new_mem _ _)) (refine_flat le_sup_left (hS hb)))⟩

theorem affine_partition (h : MCle f (s+1)) :
    ∃ (I : Type) (_ : Fintype I) (D : I → Finset (Signal n)) (p : I → Signal n),
      Fintype.card I = 2^s ∧ (∀ x, ∃! i, holds (D i) x) ∧
      (∀ i a, a ∈ D i → a ∈ A n) ∧ (∀ i, p i ∈ Q n) ∧
      ∀ i x, holds (D i) x → f x = p i x := by
  obtain ⟨P,hp,hf⟩ := budget h
  cases hp with | gate hp ha hb =>
    obtain ⟨V,⟨I,fin,D,C,hi,hc,hd,hC,_⟩,hS⟩ := affine_cover hp
    obtain ⟨p,hq,e⟩ := representative hc (finish_gate hS ha hb hf)
    exact ⟨I,fin,D,p,hi,hc.1,fun i a h => hC a (hd i h),hq,e⟩

end RhoFloor.Track80.Strata
