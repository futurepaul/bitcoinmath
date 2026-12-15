module

public import RhoFloor.Frontier.Track76Boundary
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section
namespace RhoFloor.Track76.Finite

abbrev Route := ℕ × List ℕ

def pairs (xs : List ℕ) : List Arc := xs.zip xs.tail
def ends (xs : List ℕ) : Arc := (xs.headD 0,xs.getLastD 0)
def same (e f : Arc) := e == f || e == f.swap

def load (P : List Route) (e : Arc) :=
  (P.map fun (w,xs) => w * (pairs xs).countP (same e)).sum

def delivery (P : List Route) (d : Arc) :=
  (P.map fun (w,xs) => if ends xs = d then w else 0).sum

def packed (E D : List Arc) (P : List Route) (num den : ℕ) : Bool :=
  P.all (fun r => r.2.length ≥ 2 && D.contains (ends r.2) &&
    (pairs r.2).all fun e => E.any (same e)) &&
  E.all (fun e => load P e ≤ den) && D.all (fun d => delivery P d == num)

def lipschitz (E : List Arc) (w u : List ℕ) : Bool :=
  (E.zip w).all fun ((a,b),c) =>
    decide (u[a]! ≤ u[b]! + c) && decide (u[b]! ≤ u[a]! + c)

def dual (E D : List Arc) (w : List ℕ) (U : List (List ℕ)) (num den : ℕ) : Bool :=
  w.length == E.length && U.length == D.length && w.sum == num &&
  U.all (lipschitz E w) && (D.zip U).all (fun ((a,_),u) => u[a]! == 0) &&
  ((D.zip U).map fun ((_,b),u) => u[b]!).sum == den

def cutLower (E D : List Arc) (a b m : ℕ) : Bool :=
  decide (a * crossCount D m ≤ b * crossCount E m)

def tight (E D : List Arc) (a b m : ℕ) : Bool :=
  crossCount D m != 0 && a * crossCount D m == b * crossCount E m

/-- Telescoping lower bound for the cost of every route. -/
theorem potential (p : ℕ → ℕ) (w : Arc → ℕ) (a : ℕ) (xs : List ℕ)
    (lip : ∀ e ∈ pairs (a::xs), p e.2 ≤ p e.1 + w e) :
    p ((a::xs).getLastD 0) ≤ p a + ((pairs (a::xs)).map w).sum := by
  induction xs generalizing a with
  | nil => simp [pairs]
  | cons b xs ih =>
    have e : pairs (a::b::xs) = (a,b) :: pairs (b::xs) := rfl
    rw [e] at lip ⊢
    have h : p b ≤ p a + w (a,b) := lip (a,b) (by simp)
    have t := ih b fun e he => lip e (List.mem_cons_of_mem _ he)
    rw [List.map_cons,List.sum_cons]
    change p ((b::xs).getLastD 0) ≤ _
    omega

def pet : List Arc := [(0,1),(0,5),(5,7),(1,2),(1,6),(6,8),(2,3),(2,7),
  (7,9),(3,4),(3,8),(8,5),(4,0),(4,9),(9,6)]
def three : List Arc := [(2,5),(1,3),(7,8)]
def petRoutes : List Route := [
  (8,[2,1,0,5]),(1,[2,1,6,9,4,0,5]),(1,[2,3,4,0,5]),(5,[2,3,8,5]),
  (5,[2,7,5]),(6,[2,7,9,4,0,5]),(7,[1,0,4,3]),(6,[1,2,3]),
  (6,[1,6,8,3]),(7,[1,6,9,4,3]),(11,[7,5,8]),(1,[7,2,1,6,8]),
  (4,[7,2,3,8]),(1,[7,9,4,3,8]),(1,[7,9,4,0,1,6,8]),(8,[7,9,6,8])]

theorem petersen_primal : packed pet three petRoutes 26 16 = true := by decide +kernel

theorem petersen_dual :
    dual pet three [1,1,2,1,0,1,1,1,1,1,1,1,0,0,1]
      [[2,1,0,1,2,3,1,1,2,2],[1,0,1,2,1,2,0,2,1,1],[1,2,1,2,1,2,2,0,3,1]] 13 8 = true := by
  decide +kernel

theorem petersen_cut : tight pet three 5 3 134 = true ∧
    ∀ m : Fin 512, cutLower pet three 5 3 m = true := by decide +kernel

def miss : List Arc := [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,4),(2,5)]
def triple : List Arc := [(0,1),(4,5),(2,3)]
def six : List Arc := [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]
def full : List Arc := (2,3) :: miss
def k23 : List Arc := [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]
def four : List Arc := [(0,1),(2,3),(3,4),(2,4)]

theorem planar_flow :
    packed miss triple [(6,[0,3,1]),(5,[0,4,1]),(5,[0,5,1]),(5,[4,0,5]),(5,[4,1,5]),
      (6,[4,2,5]),(4,[2,4,0,3]),(4,[2,4,1,3]),(4,[2,5,0,3]),(4,[2,5,1,3])] 16 14 = true ∧
    dual miss triple [1,1,1,1,1,1,1,1]
      [[0,2,2,1,1,1],[1,1,1,2,0,2],[2,2,0,3,1,1]] 8 7 = true ∧
    tight miss triple 4 3 21 = true ∧ ∀ m : Fin 32, cutLower miss triple 4 3 m = true := by
  decide +kernel

theorem k23_flow :
    packed k23 four [(2,[0,2,1]),(2,[0,3,1]),(2,[0,4,1]),(3,[2,0,3]),(3,[2,1,3]),
      (3,[3,0,4]),(3,[3,1,4]),(3,[2,0,4]),(3,[2,1,4])] 6 8 = true ∧
    tight k23 four 1 1 4 = true ∧ ∀ m : Fin 16, cutLower k23 four 1 1 m = true := by
  decide +kernel

theorem missing_flow :
    packed miss six [(2,[0,3,1]),(1,[0,4,1]),(1,[0,5,1]),(4,[0,4,2]),(4,[1,5,2]),
      (4,[3,1,4]),(4,[3,0,5]),(1,[4,0,5]),(1,[4,1,5]),(2,[4,2,5])] 4 6 = true ∧
    tight miss six 3 4 9 = true ∧ ∀ m : Fin 32, cutLower miss six 3 4 m = true := by
  decide +kernel

theorem full_flow :
    packed full six [(2,[0,3,1]),(1,[0,4,1]),(1,[0,3,2]),(1,[0,4,2]),(1,[0,5,2]),
      (1,[1,4,2]),(2,[1,5,2]),(1,[3,1,4]),(2,[3,2,4]),(1,[3,0,5]),(1,[3,1,5]),
      (1,[3,2,5]),(2,[4,0,5]),(1,[4,1,5])] 3 4 = true ∧
    tight full six 1 1 9 = true ∧ ∀ m : Fin 32, cutLower full six 1 1 m = true := by
  decide +kernel

theorem gaps :
    (13:ℚ)/8 < 5/3 ∧ (8:ℚ)/7 < 6/5 ∧ (6:ℚ)/5 < 4/3 ∧
    (2:ℚ)/3 < 3/4 ∧ (3:ℚ)/4 < 11/13 ∧ (11:ℚ)/13 < 1 := by norm_num

end RhoFloor.Track76.Finite
