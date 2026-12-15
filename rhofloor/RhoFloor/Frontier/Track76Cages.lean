module

public import RhoFloor.Frontier.Track76Finite
public import RhoFloor.Frontier.Track76Latency
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace RhoFloor.Track76.Cages
open Fintype

abbrev Table := List (List ℕ)

def heawood : Table :=
  [[7,11,13],[7,8,12],[8,9,13],[7,9,10],[8,10,11],[9,11,12],[10,12,13],
   [0,1,3],[1,2,4],[2,3,5],[3,4,6],[4,5,0],[5,6,1],[6,0,2]]

def tutte : Table :=
  [[15,16,17],[18,19,20],[21,22,23],[24,25,26],[27,28,29],[21,24,27],
   [18,25,28],[19,22,29],[20,23,26],[15,26,29],[16,23,28],[17,22,25],
   [17,20,27],[16,19,24],[15,18,21],[0,9,14],[0,10,13],[0,11,12],
   [1,6,14],[1,7,13],[1,8,12],[2,5,14],[2,7,11],[2,8,10],[3,5,13],
   [3,6,11],[3,8,9],[4,5,12],[4,6,10],[4,7,9]]

def cubic (N : Table) (n : ℕ) :=
  N.length == 2*n && (List.range (2*n)).all fun i =>
    N[i]!.length == 3 && N[i]!.eraseDups.length == 3 &&
    N[i]!.all fun j => (decide (j < 2*n) && (decide (i < n) != decide (j < n)) &&
      N[j]!.contains i)

def step (N : Table) (prev cur : ℕ) : ℕ → Table
  | 0 => [[cur]]
  | n+1 => (N[cur]!.erase prev).flatMap fun j => (step N cur j n).map (cur :: ·)

def ends (N : Table) (d i : ℕ) := (step N i i d).map (fun p => p.getLastD 0)

def spheres (N : Table) (d i : ℕ) : Bool :=
  let near := (List.range d).flatMap fun j => ends N j i
  let far := ends N d i
  near.length == near.eraseDups.length && near.length == 3*2^(d-1)-2 &&
    far.length == 3*2^(d-1) && far.eraseDups.length == 2^(d-1) &&
    far.eraseDups.all fun j => !(near.contains j) && far.count j == 3

/-- Each row enumerates all nonbacktracking walks, including the
three geodesics to every opposite vertex. -/
theorem heawood_geometry : cubic heawood 7 = true ∧
    ∀ i : Fin 14, spheres heawood 3 i = true := by decide +kernel

theorem tutte_geometry : cubic tutte 15 = true ∧
    ∀ i : Fin 30, spheres tutte 4 i = true := by decide +kernel

def cubeRow (N : Table) (n i : ℕ) :=
  let row := N[i]!.flatMap fun j => N[j]!.flatMap fun k => N[k]!
  (List.range (2*n)).all fun j => row.count j ==
    4 * (N[i]!.count j) + (if decide (i < n) != decide (j < n) then 1 else 0)

theorem tutte_cube : ∀ i : Fin 30, cubeRow tutte 15 i = true := by decide +kernel

/-- The opposite-pair Laplacian row is 6I + A² - J on each side. -/
def oppositeRow (i : ℕ) :=
  let row := tutte[i]!.flatMap fun j => tutte[j]!
  let far := (ends tutte 4 i).eraseDups
  (List.range 30).all fun j =>
    (if i == j then 8 else 0) + (if (i/15 == j/15) then 1 else 0) ==
      (if i == j then 6 else 0) + row.count j + (if far.contains j then 1 else 0)

theorem tutte_demand : ∀ i : Fin 30, oppositeRow i = true := by decide +kernel

def eigen : List ℤ := [3,-3,0,0,0,0,-1,-1,-1,1,1,1,0,0,0,2,2,2,-2,-2,-2,0,0,0,0,0,0,0,0,0]

theorem tutte_extremizer : eigen[0]! ≠ 0 ∧ (eigen.take 15).sum = 0 ∧
    (eigen.drop 15).sum = 0 ∧ ∀ i : Fin 30,
    (tutte[i.val]!.map fun j => eigen[j]!).sum = 2*eigen[i.val]! := by decide +kernel

/-- Packed counts in base 128. The edge address is the pair of
opposite-side labels. Every path is counted in both orientations. -/
def weight (n : ℕ) (e : Arc) := 128 ^ (min e.1 e.2 * n + max e.1 e.2 - n)

def audit (N : Table) (n d k : ℕ) :=
  let paths := (List.range (2*n)).flatMap fun i => step N i i d
  let used := (paths.map fun p => ((Finite.pairs p).map (weight n)).sum).sum
  let once := ((List.range n).map fun i => (N[i]!.map fun j => weight n (i,j)).sum).sum
  used == k*once

theorem heawood_load : audit heawood 7 3 24 = true := by decide +kernel
theorem tutte_load : audit tutte 15 4 64 = true := by decide +kernel

theorem cage_rates :
    (6:ℚ)/24 = 21/(3*28) ∧ (6:ℚ)/64 = 45/(4*120) ∧
    (1:ℚ)/4 < 1/3 ∧ (3:ℚ)/32 < 1/10 := by norm_num

variable {V I E P F : Type} [Fintype V] [Fintype I] [Fintype E] [Fintype P]
  [Field F] {B T M : ℕ} {c : E → ℕ}

theorem heawood_latency {G : Geometry V I 6} (C : Code G P F B T) (H : C.Budget c M)
    (size : card I = 28) (unit : ∑ e, c e = 21)
    (len : ∀ i, G.dist i (G.dst i) = 3) (side : OneSide G) (time : T ≤ 4) :
    4 * B ≤ M := by
  have h := C.parity_protected H (by decide) (by decide) len time side
  rw [size,unit] at h
  omega

theorem tutte_latency {G : Geometry V I 8} (C : Code G P F B T) (H : C.Budget c M)
    (size : card I = 120) (unit : ∑ e, c e = 45)
    (len : ∀ i, G.dist i (G.dst i) = 4) (time : T ≤ 4 ∨ T ≤ 5 ∧ C.Separate 1) :
    32 * B ≤ 3 * M := by
  have h : B * (4 * card I) ≤ M * ∑ e, c e := by
    rcases time with h | ⟨h,s⟩
    · exact C.shortest_path H (by decide) (by decide) len h
    have hc := C.congestion len h s (.inl ⟨by decide,by decide⟩)
    simpa using hc.trans (Nat.mul_le_mul_left _ (H.total C))
  rw [size,unit] at h
  omega

theorem tutte_one_part {G : Geometry V I 8} (C : Code G P F B T) (H : C.Budget c M)
    (size : card I = 60) (unit : ∑ e, c e = 45)
    (len : ∀ i, G.dist i (G.dst i) = 4) (side : OneSide G) (time : T ≤ 5) :
    16 * B ≤ 3 * M := by
  have h := C.parity_protected H (by decide) (by decide) len time side
  rw [size,unit] at h
  omega

end RhoFloor.Track76.Cages
