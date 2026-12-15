module
public import RhoFloor.Frontier.Track92Incidence

@[expose] public section
noncomputable section
namespace RhoFloor.Track92
open Module Submodule

def detour : List ℕ := [2,21,14,15,9,26,8,20,12,17,11,25,6]
def hops : List ℕ := [18,20,2,1,35,34,16,17,8,7,32,31]

def visible (i e : ℕ) := (getCut i).y.testBit e

def slotOverlap (i j : ℕ) := hops.filter fun e => visible i e && visible j e

def anchors (i : ℕ) := (getCut i).f.testBit (45+17)

theorem route_geometry : tutte.pairs[17]? = some (2,6) ∧ hops.length = 12 ∧
    hops.Nodup ∧ detour.Nodup ∧ detour.head? = some 2 ∧ detour.getLast? = some 6 ∧
    ((detour.zip detour.tail).map fun p => (min p.1 p.2,max p.1 p.2)) =
      hops.map (fun e => tutte.edges[e]?.getD (0,0)) ∧
    ((List.range 10).filter (fun i => !anchors i)) = [0,1,2,3] ∧
    slotOverlap 0 1 = [1] ∧ slotOverlap 1 2 = [8] ∧ slotOverlap 2 3 = [2] ∧
    slotOverlap 3 0 = [7] ∧ slotOverlap 0 2 = [] ∧ slotOverlap 1 3 = [] := by decide +kernel

def sign (t : Bool) : ZMod 3 := if t then -1 else 1

def gain (t : Bool) (i e : ℕ) : ZMod 3 :=
  if i = 0 ∧ e = 1 then sign t else 1

def phase (t : Bool) (s : List ℕ) (i : ℕ) : ZMod 3 :=
  if s.contains 0 && (i == 1 || (i == 2 && s.contains 1)) then sign t else 1

def scale (t : Bool) (s : List ℕ) (e : ℕ) : ZMod 3 :=
  if s.contains 0 && (e == 1 || (s.contains 1 &&
    (e == 8 || (s.contains 2 && [2,31,34].contains e)))) then sign t else 1

def localLift (t : Bool) (s : List ℕ) :=
  s.all fun i => phase t s i != 0 && (!anchors i || phase t s i == 1) &&
    hops.all fun e => !visible i e || gain t i e * phase t s i == scale t s e

def chartPairs := (List.range 10).flatMap fun i =>
  ((List.range 10).filter (i < ·)).map fun j => [i,j]

def chartTriples := chartPairs.flatMap fun p =>
  ((List.range 10).filter (p[1]?.getD 10 < ·)).map fun j => p ++ [j]

theorem local_lifts : chartPairs.length = 45 ∧ chartTriples.length = 120 ∧
    (∀ t : Bool, (chartPairs ++ chartTriples).all (localLift t)) ∧
    localLift false (List.range 10) := by decide +kernel

theorem rescale_hop (t : Bool) (s : List ℕ) (u v : ℕ) (x : ZMod 3) :
    scale t s u ≠ 0 ∧
    scale t s v / scale t s u * (scale t s u * x) = scale t s v * x := by
  have nz : scale t s u ≠ 0 := by unfold scale; split; cases t <;> decide; decide
  exact ⟨nz,by rw [← mul_assoc,div_mul_cancel₀ _ nz]⟩

def routeCoefficient (t : Bool) (s : List ℕ) (i : Fin 13) : ZMod 3 :=
  if i.val = 0 then 1 else scale t s (hops[i.val-1]?.getD 0)

theorem scalar_profile (t : Bool) (s : List ℕ) (a : Finset (Fin 13)) :
    finrank (ZMod 3) ↥(span (ZMod 3) (routeCoefficient t s '' (a : Set (Fin 13)))) =
      if a.Nonempty then 1 else 0 := by
  split
  · rename_i ha
    obtain ⟨i,hi⟩ := ha
    have nz : routeCoefficient t s i ≠ 0 := by
      unfold routeCoefficient; split
      · exact one_ne_zero
      exact (rescale_hop _ _ _ 0 0).1
    have full : span (ZMod 3) (routeCoefficient t s '' (a : Set (Fin 13))) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      have hx := (span (ZMod 3) (routeCoefficient t s '' (a : Set (Fin 13)))).smul_mem
        (x / routeCoefficient t s i) (subset_span (Set.mem_image_of_mem _ hi))
      simpa only [smul_eq_mul,div_mul_cancel₀ _ nz] using hx
    rw [full,finrank_top,finrank_self]
  rename_i h
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  simp

theorem no_return (p : ℕ → ZMod 3) (z : ℕ → ZMod 3)
    (h : ∀ i ∈ List.range 4, ∀ e ∈ hops, visible i e → gain true i e * p i = z e) :
    p 0 = -p 0 ∧ p 0 = 0 := by
  have e : -1 * p 0 = 1 * p 1 := (h 0 (by decide) 1 (by decide +kernel) (by decide +kernel)).trans
    (h 1 (by decide) 1 (by decide +kernel) (by decide +kernel)).symm
  have f : 1 * p 1 = 1 * p 2 := (h 1 (by decide) 8 (by decide +kernel) (by decide +kernel)).trans
    (h 2 (by decide) 8 (by decide +kernel) (by decide +kernel)).symm
  have g : 1 * p 2 = 1 * p 3 := (h 2 (by decide) 2 (by decide +kernel) (by decide +kernel)).trans
    (h 3 (by decide) 2 (by decide +kernel) (by decide +kernel)).symm
  have j : 1 * p 3 = 1 * p 0 := (h 3 (by decide) 7 (by decide +kernel) (by decide +kernel)).trans
    (h 0 (by decide) 7 (by decide +kernel) (by decide +kernel)).symm
  have t : p 0 = -p 0 := by simpa using (e.trans (f.trans (g.trans j))).symm
  exact ⟨t,(show ∀ a : ZMod 3, a = -a → a = 0 by decide) _ t⟩

theorem order_cycle : (∀ s : Fin 8, (∃ a b c : Fin 3,
    (s.val.testBit 0 → a < b) ∧ (s.val.testBit 1 → b < c) ∧ (s.val.testBit 2 → c < a))
      ↔ s.val ≠ 7) ∧ (¬ ∃ a b c : ℕ, a < b ∧ b < c ∧ c < a) := by
  exact ⟨by decide +kernel,by rintro ⟨_,_,_,_,_,_⟩; omega⟩

end RhoFloor.Track92
