module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset
variable {n c : ℕ}

/-- An explicit 3-CNF interface. Each signed literal has a variable
index and the bit on which that literal is true. -/
def clauseSat (sign : Cube 3) (u : Cube 3) := ∃ j, u j = sign j

def satisfies (idx : Fin c → Fin 3 → Fin n) (sign : Fin c → Cube 3) (x : Cube n) :=
  ∀ i, clauseSat (sign i) (x ∘ idx i)

/-- Odd parity forces a nonempty support. Counting all blocks forces
exactly one selected local assignment, including the variable blocks. -/
theorem one_hot {I X : Type} [Fintype I] (s : I → Finset X) (par : ∀ i, Odd (s i).card)
    (wt : ∑ i, (s i).card ≤ Fintype.card I) : ∀ i, ∃ x, s i = {x} := by
  have lo (i) (_ : i ∈ univ) : 1 ≤ (s i).card := by obtain ⟨k,h⟩ := par i; omega
  have hi : ∑ i : I, 1 = ∑ i, (s i).card :=
    le_antisymm (sum_le_sum lo) (by simpa using wt)
  exact fun i => card_eq_one.mp (((sum_eq_sum_iff_of_le lo).mp hi i (mem_univ _)).symm)

def coded (idx : Fin c → Fin 3 → Fin n) (sign : Fin c → Cube 3)
    (x : Cube n) (S : Fin c → Finset (Cube 3)) :=
  (∀ i, Odd (S i).card) ∧ (∑ i, (S i).card ≤ c) ∧
    (∀ i, ∀ y ∈ S i, clauseSat (sign i) y) ∧
    (∀ i j, ∑ y ∈ S i, y j = x (idx i j))

/-- x gives the value-one coordinates of the two-bit variable blocks.
The other coordinates are 1+x. No variable is dropped when it is free. -/
theorem parsimonious (idx : Fin c → Fin 3 → Fin n) (sign : Fin c → Cube 3) (x : Cube n) :
    satisfies idx sign x ↔ ∃! S, coded idx sign x S := by
  have forced (S : Fin c → Finset (Cube 3)) (h : coded idx sign x S) :
      S = fun i => {x ∘ idx i} := by
    ext i : 1
    obtain ⟨y,e⟩ := one_hot S h.1 (by simpa using h.2.1) i
    have eq : y = x ∘ idx i := by
      ext j
      simpa [e] using h.2.2.2 i j
    rw [e,eq]
  constructor
  · intro h
    refine ⟨_,?_,forced⟩
    exact ⟨by simp,by simp,by simpa [satisfies] using h,by simp⟩
  rintro ⟨S,h,_⟩
  exact fun i => h.2.2.1 i _ (by rw [forced _ h]; simp)

theorem padding_fit (M a c w d b e : ℕ) (cw : c ≤ w) (be : b+e ≤ d)
    (room : a+w+d ≤ M) :
    a+(w-c)+(d-b-e) ≤ M ∧ e+(d-b-e)+b = d ∧
    ∀ lo free : ℕ, c ≤ lo → (lo+(w-c)+free ≤ w ↔ lo = c ∧ free = 0) := by
  refine ⟨by omega,by omega,?_⟩
  intros; omega

theorem padding_slope (ρ overhead : ℝ) (slope : 2*ρ < 1) (small : overhead ≤ (1-2*ρ)/2) :
    ρ+ρ+overhead < 1 := by linarith

theorem label_unique {b : ℕ} (l f : Cube b) : ∃! y, y+f = l := by
  exact ⟨l+f,by simp [add_assoc],fun y e => by rw [← e,add_assoc,double,add_zero]⟩

theorem padding_examples :
    (∃ x : Cube 4, satisfies (fun _ : Fin 1 => Fin.castLE (by decide : 3 ≤ 4))
      (fun _ => 0) x) ∧
    (3:ℕ) ≤ 10 ∧ (2:ℕ)+1 ≤ 12 ∧ (6:ℕ)+10+12 ≤ 40 ∧
    2*(228/1000:ℝ) < 1 ∧ (1:ℝ)/10 ≤ (1-2*(228/1000))/2 := by
  refine ⟨⟨0,fun _ => ⟨0,rfl⟩⟩,?_⟩
  norm_num

end RhoFloor.Track100
