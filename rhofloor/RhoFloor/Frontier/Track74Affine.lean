module

public import RhoFloor.Frontier.Track74Degree

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

variable {n : ℕ} {V : Finset (Cube n)} {u v : Cube n} {q l : Cube n → F}

def Flat (V : Finset (Cube n)) := ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x+y+z ∈ V

def Stable (V : Finset (Cube n)) (u : Cube n) := ∀ x ∈ V, x+u ∈ V

def cut (V : Finset (Cube n)) (l : Cube n → F) (b : F) := V.filter fun x => l x = b

@[simp] theorem mem_cut (x : Cube n) (b : F) : x ∈ cut V l b ↔ x ∈ V ∧ l x = b :=
  mem_filter

@[simp] theorem undo (x u : Cube n) : x+u+u = x := by
  funext i; exact cancel _ _

theorem Flat.direction (h : Flat V) {x y} (hx : x ∈ V) (hy : y ∈ V) : Stable V (x+y) :=
  fun z hz => by rw [← add_assoc]; exact h z hz x hx y hy

theorem Flat.cut (h : Flat V) (hl : Deg 1 l) (b : F) : Flat (Track74.cut V l b) := by
  intro x hx y hy z hz
  simp only [mem_cut] at *
  refine ⟨h _ hx.1 _ hy.1 _ hz.1, ?_⟩
  have hh := hl (y+z) x y
  simp only [diff, ← add_assoc, hx.2, hy.2] at hh
  have yz : y+y+z = z := by rw [add_assoc, add_comm y (y+z), add_comm y z, undo]
  rw [yz, hz.2] at hh
  exact add_right_cancel hh

theorem toggle_of_ne (hl : Deg 1 l) {x y} (hne : l x ≠ l y) :
    ∀ z, diff l (x+y) z = 1 := by
  intro z
  rw [hl (x+y) z y]
  unfold diff
  rw [← add_assoc, add_comm y x, undo]
  revert hne
  generalize l x = a; generalize l y = b
  revert a b; decide

theorem toggle_eq (ht : ∀ z, diff l u z = 1) (x : Cube n) : l (x+u) = 1 + l x := by
  rw [← ht x, diff, cancel]

theorem bisect (hs : Stable V u) (ht : ∀ z, diff l u z = 1) :
    (cut V l 0).card = (cut V l 1).card := by
  refine card_bij' (fun x _ => x+u) (fun x _ => x+u) ?_ ?_ (fun _ _ => undo ..)
    (fun _ _ => undo ..)
  · intro x hx
    obtain ⟨hx, he⟩ := (mem_cut ..).mp hx
    simp [hs x hx, toggle_eq ht, he]
  · intro x hx
    obtain ⟨hx, he⟩ := (mem_cut ..).mp hx
    simp [hs x hx, toggle_eq ht, he]

theorem cut_partition (V : Finset (Cube n)) (l : Cube n → F) :
    Disjoint (cut V l 0) (cut V l 1) ∧ cut V l 0 ∪ cut V l 1 = V := by
  constructor
  · rw [disjoint_left]
    intro x hx hy
    exact zero_ne_one (((mem_cut ..).mp hx).2.symm.trans ((mem_cut ..).mp hy).2)
  · ext x
    simp only [mem_union, mem_cut, ← and_or_left, bit, and_true]

theorem half_card (hs : Stable V u) (ht : ∀ z, diff l u z = 1) :
    V.card = 2 * (cut V l 0).card := by
  have hp := cut_partition V l
  have h := card_union_of_disjoint hp.1
  rw [hp.2, ← bisect hs ht] at h
  omega

theorem sum_split (hs : Stable V u) (ht : ∀ z, diff l u z = 1) (f : Cube n → ℝ) :
    ∑ x ∈ V, f x = ∑ x ∈ cut V l 0, (f x + f (x+u)) := by
  have hp := cut_partition V l
  have h := sum_union (f := f) hp.1
  rw [hp.2] at h
  rw [h, sum_add_distrib]
  congr 1
  refine sum_bij' (fun x _ => x+u) (fun x _ => x+u) ?_ ?_ (fun _ _ => undo ..)
    (fun _ _ => undo ..) (fun _ _ => by simp)
  · intro x hx
    obtain ⟨hx, he⟩ := (mem_cut ..).mp hx
    simp [hs x hx, toggle_eq ht, he]
  · intro x hx
    obtain ⟨hx, he⟩ := (mem_cut ..).mp hx
    simp [hs x hx, toggle_eq ht, he]

def bias (V : Finset (Cube n)) (q : Cube n → F) : ℝ := ∑ x ∈ V, sign (q x)

def sat (V : Finset (Cube n)) (q : Cube n → F) := (cut V q 1).card

theorem exact_sat (V : Finset (Cube n)) (q : Cube n → F) :
    (sat V q : ℝ) = (V.card - bias V q) / 2 := by
  have hp := cut_partition V q
  have h := card_union_of_disjoint hp.1
  rw [hp.2] at h
  have hs := sum_union (f := fun x => sign (q x)) hp.1
  rw [hp.2] at hs
  have hc (b : F) : ∑ x ∈ cut V q b, sign (q x) = (cut V q b).card * sign b := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => congrArg sign ((mem_cut ..).mp hx).2
  unfold sat bias
  rw [hs, hc, hc, h, Nat.cast_add, sign_zero, sign_one]
  ring

end RhoFloor.Track74
