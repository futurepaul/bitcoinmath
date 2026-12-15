module

public import RhoFloor.Frontier.Track76Frontier
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace RhoFloor.Track76
open Finset Fintype

variable {V I P F E : Type} {g B T : ℕ} [Field F] {G : Geometry V I g}

/-- Parity of the distance from a source determines its side. -/
def OneSide (G : Geometry V I g) : Prop :=
  ∀ i i' v, G.dist i v % 2 = G.dist i' v % 2

namespace Code
variable [Fintype V] [Fintype I] [Fintype P] (C : Code G P F B T)

def active (s j : ℕ) (p : P) : Prop :=
  j ≤ C.time p ∧ C.time p ≤ j+s ∧ (∃ i, front G j (C.tail p) (C.head p) i) ∧
    ∃ x, C.send p (mask (front G j (C.tail p) (C.head p)) x) ≠ 0

/-- A single transmission never has nonzero projections on two
consecutive useful hop layers. -/
def Separate (s : ℕ) : Prop :=
  ∀ p j k, C.active s j p → C.active s k p → j % 2 = k % 2

theorem hops {d j s : ℕ} (hj : 0 < j) (hjd : j ≤ d)
    (len : ∀ i, G.dist i (G.dst i) = d) (stop : T ≤ d + s)
    (hg : (s ≤ 1 ∧ 2*d ≤ g) ∨ 2*d + s < g) [DecidablePred (C.active s j)] :
    card I * B ≤ (univ.filter (C.active s j)).card := by
  classical
  let L : (I × Fin B → F) →ₗ[F] ({p // C.active s j p} → F) :=
    LinearMap.pi fun p => (C.send p.val).comp (mask (front G j (C.tail p.val) (C.head p.val)))
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply C.direct_sum hj hjd len stop hg
    intro p ht
    by_cases hp : C.active s j p
    · exact congrFun hx ⟨p,hp⟩
    by_contra hn
    have hh := C.mask_agree p x (front G j (C.tail p) (C.head p)) (fun _ => False)
      (by
        intro i hi
        exact iff_false_intro fun h => hp ⟨by have := h.1; omega, ht, ⟨i,h⟩,x,hn⟩)
    apply hn
    rw [hh, show mask (fun _ => False) x = 0 by ext; simp [mask], map_zero]
  have := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_pi, Fintype.card_subtype] using this

omit [Fintype V] [Fintype I] [Fintype P] in
theorem separate (s : ℕ) (side : s = 0 ∨ OneSide G) : C.Separate s := by
  rintro p j k ⟨h1,h2,⟨a,_,ha⟩,_⟩ ⟨h3,h4,⟨b,_,hb⟩,_⟩
  rcases side with h | h
  · omega
  have := h a b (C.head p)
  omega

omit [Fintype V] [Fintype I] [Fintype P] in
theorem overlap {d s : ℕ} (p : P) (side : C.Separate s)
    [DecidablePred (fun j => C.active s (j+1) p)] :
    ((range d).filter fun j => C.active s (j+1) p).card ≤ s / 2 + 1 := by
  let f := fun j => (C.time p - (j+1)) / 2
  rw [← card_range (s/2 + 1)]
  apply card_le_card_of_injOn f
  · intro j hj
    obtain ⟨_,h1,h2,_⟩ := mem_filter.mp hj
    simp only [mem_coe,mem_range,f]
    omega
  intro i hi j hj he
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  have := side p _ _ a b
  obtain ⟨h1,h2,_⟩ := a
  obtain ⟨h3,h4,_⟩ := b
  dsimp [f] at he
  omega

private theorem count {α : Type} (s : Finset α) (f : α → Prop) [DecidablePred f] :
    (s.filter f).card = ∑ a ∈ s, if f a then 1 else 0 := by simp

theorem congestion {d s : ℕ} (len : ∀ i, G.dist i (G.dst i) = d)
    (stop : T ≤ d + s) (side : C.Separate s)
    (hg : (s ≤ 1 ∧ 2*d ≤ g) ∨ 2*d + s < g) :
    B * (d * card I) ≤ (s / 2 + 1) * card P := by
  classical
  calc
    _ = ∑ _j ∈ range d, card I * B := by simp; ac_rfl
    _ ≤ ∑ j ∈ range d, (univ.filter (C.active s (j+1))).card :=
      sum_le_sum fun j hj => C.hops (Nat.succ_pos _) (mem_range.mp hj) len stop hg
    _ = ∑ p : P, ((range d).filter fun j => C.active s (j+1) p).card := by
      simp only [count]
      rw [sum_comm]
    _ ≤ ∑ _p : P, (s / 2 + 1) := sum_le_sum fun p _ => C.overlap p side
    _ = _ := by simp [Nat.mul_comm]

/-- The shared budget counts both directions across the whole execution. -/
structure Budget [Fintype E] (c : E → ℕ) (M : ℕ) where
  left : E → V
  right : E → V
  wire : P → E
  ends : ∀ p, (C.tail p = left (wire p) ∧ C.head p = right (wire p)) ∨
    (C.tail p = right (wire p) ∧ C.head p = left (wire p))
  limit : ∀ e, ∀ [DecidableEq E], (univ.filter fun p => wire p = e).card ≤ M * c e

variable [Fintype E] {c : E → ℕ} {M : ℕ}

omit [Fintype V] [Fintype I] in
theorem Budget.total (H : C.Budget c M) : card P ≤ M * ∑ e, c e := by
  classical
  rw [mul_sum]
  calc
    _ = ∑ e, (univ.filter fun p => H.wire p = e).card := by
      simp only [count]
      rw [sum_comm]
      simp
    _ ≤ _ := sum_le_sum fun e _ => H.limit e

theorem shortest_path (H : C.Budget c M) {d : ℕ} (_hd : 2 ≤ d) (hg : 2*d ≤ g)
    (len : ∀ i, G.dist i (G.dst i) = d) (stop : T ≤ d) :
    B * (d * card I) ≤ M * ∑ e, c e := by
  have h := C.congestion (s := 0) len stop (C.separate _ (.inl rfl)) (.inl ⟨by omega,hg⟩)
  simpa using h.trans (Nat.mul_le_mul_left _ (H.total C))

theorem parity_protected (H : C.Budget c M) {d : ℕ} (_hd : 2 ≤ d) (hg : 2*d ≤ g)
    (len : ∀ i, G.dist i (G.dst i) = d) (stop : T ≤ d+1) (side : OneSide G) :
    B * (d * card I) ≤ M * ∑ e, c e := by
  have h := C.congestion len stop (C.separate _ (.inr side)) (.inl ⟨by omega,hg⟩)
  simpa using h.trans (Nat.mul_le_mul_left _ (H.total C))

theorem sub_wraparound (H : C.Budget c M) {d : ℕ} (_hd : 2 ≤ d) (ht : d ≤ T)
    (hg : 2*d + 2*((T-d)/2) + 2 ≤ g)
    (len : ∀ i, G.dist i (G.dst i) = d) (side : OneSide G) :
    B * (d * card I) ≤ ((T-d)/2 + 1) * (M * ∑ e, c e) := by
  exact (C.congestion (s := T-d) len (by omega) (C.separate _ (.inr side)) (.inr (by omega))).trans
    (Nat.mul_le_mul_left _ (H.total C))

end Code
end RhoFloor.Track76
