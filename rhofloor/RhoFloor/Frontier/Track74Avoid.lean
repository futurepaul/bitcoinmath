module

public import RhoFloor.Frontier.Track74Generator

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

/-- A symmetric table-valued referee on polynomial-in-table-length messages.
The time predicate below is where a machine model supplies uniformity. -/
structure Referee where
  bits : ℕ → ℕ
  degree : ℕ
  length : ∀ n, bits n ≤ (2^n + 1)^degree
  output : ∀ n, Cube (bits n) → Cube (bits n) → Table n

def SingleValued (R : Referee) (L : Language) :=
  ∀ n, (∃ a, ∀ b, R.output n a b = L n) ∧ (∃ b, ∀ a, R.output n a b = L n)

theorem unique_output {R : Referee} {A B : Language}
    (ha : SingleValued R A) (hb : SingleValued R B) : A = B := by
  funext n
  obtain ⟨a,h⟩ := (ha n).1
  obtain ⟨b,h'⟩ := (hb n).2
  exact (h b).symm.trans (h' a)

abbrev BitGame (k : ℕ → ℕ) := ∀ n, Cube n → Cube (k n) → Cube (k n) → F

def Referee.bit (R : Referee) : BitGame R.bits := fun n x a b => R.output n a b x

/-- The two resource predicates concern evaluation on the explicit generator
family and on its indexed output bit, respectively. -/
structure Resources where
  polyTable : Referee → Prop
  expBit : ∀ k, BitGame k → Prop
  indexing : ∀ R, polyTable R → expBit R.bits R.bit

def S2E (cost : Resources) : Set Language :=
  {L | ∃ (k : ℕ → ℕ) (c : ℕ) (f : BitGame k), (∀ n, k n ≤ (2^n + 1)^c) ∧
    cost.expBit k f ∧ ∀ n x,
      (L n x = 1 → ∃ a, ∀ b, f n x a b = 1) ∧
      (L n x = 0 → ∃ b, ∀ a, f n x a b = 0)}

def FS2pAvoid (cost : Resources) :=
  ∃ (R : Referee) (L : Language), cost.polyTable R ∧ SingleValued R L ∧
    ∀ n, mGen n (budget n) < 2^n → ∀ w, generator n (budget n) w ≠ L n

def infinitelyOftenMC : Set Language :=
  {L | ∀ N, ∃ n ≥ N, MC (budget n) (L n)}

theorem index_output {cost : Resources} {R : Referee} {L : Language}
    (h : cost.polyTable R) (hl : SingleValued R L) : L ∈ S2E cost := by
  refine ⟨R.bits,R.degree,R.bit,R.length,cost.indexing R h,?_⟩
  intro n x
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hl n
  exact ⟨fun h1 => ⟨a,fun j => (congrFun (ha j) x).trans h1⟩,
    fun h0 => ⟨b,fun i => (congrFun (hb i) x).trans h0⟩⟩

theorem s2e_avoid {cost : Resources} (h : FS2pAvoid cost) :
    ∃ L ∈ S2E cost, ∀ n ≥ 2, ¬ MC (budget n) (L n) := by
  obtain ⟨R,L,hr,hl,avoid⟩ := h
  refine ⟨L,index_output hr hl,?_⟩
  intro n hn hm
  obtain ⟨w,he⟩ := (range_generator _).mpr hm
  exact avoid n (stretch hn le_rfl) w he

theorem shannon_bridge {cost : Resources} (h : FS2pAvoid cost) :
    ¬ S2E cost ⊆ infinitelyOftenMC := by
  obtain ⟨L,hl,ha⟩ := s2e_avoid h
  intro hsub
  obtain ⟨n,hn,hm⟩ := hsub hl 2
  exact ha n hn hm

/-- A consistency check on the game semantics with time restrictions removed. -/
def unmetered : Resources where
  polyTable := fun _ => True
  expBit := fun _ _ => True
  indexing := fun _ _ => trivial

theorem games_realizable : FS2pAvoid unmetered := by
  obtain ⟨L,hl⟩ := unrestricted_avoid
  let R : Referee := ⟨fun _ => 0, 0, fun _ => Nat.zero_le _, fun n _ _ => L n⟩
  refine ⟨R,L,trivial,fun n => ⟨⟨0,fun _ => rfl⟩,⟨0,fun _ => rfl⟩⟩,?_⟩
  intro n hs w hw
  have hn : 2 ≤ n := by
    by_contra! h
    have he : n = 0 ∨ n = 1 := by omega
    rcases he with rfl|rfl <;> revert hs <;> decide
  exact hl n hn ((range_generator _).mp ⟨w,hw⟩)

end RhoFloor.Track74
