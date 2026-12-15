module

public import RhoFloor.Frontier.Track76Matus
public import RhoFloor.Frontier.Track76Finite

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Shannon

/-- Bit order X0 X1 X2 O2 I2 O3 I3 MAB MBA. -/
def rules : List (BitVec 9 × BitVec 9) := [(7,511),(64,36),(20,8),(289,192),(138,272),
  (288,1),(136,2),(11,511),(257,228),(134,280),(24,4),(384,4),(504,7)]

def close (m : BitVec 9) := (List.range 4).foldl
  (fun a _ => rules.foldl (fun b r => if b &&& r.1 = r.1 then b ||| r.2 else b) a) m

def six (h : Rank 9) :=
  cmi h 8 64 4 + cmi h 8 128 0 + cmi h 16 32 0 + cmi h 16 256 0 +
    cmi h 32 256 16 + cmi h 64 128 12

def budget (h : Rank 9) := h 8 + h 16 + h 32 + h 64 + h 128 + h 256

theorem nine_terms (h : Rank 9) (R : ℝ) (p : Poly h) (cl : ∀ m, h m = h (close m))
    (source : h 4 = R) (joint : h 7 = 3*R) :
    budget h - six h = 7*R := by
  have c1 : h 64 = h 68 := (cl 64).trans (cl 68).symm
  have c2 : h 136 = h 140 := (cl 136).trans (cl 140).symm
  have c3 : h 304 = h 7 := (cl 304).trans (cl 7).symm
  have c4 : h 204 = h 7 := (cl 204).trans (cl 7).symm
  have eq : budget h - six h = h 64 - h 68 + h 136 - h 140 +
      h 304 + h 204 + h 4 + 3*h 0 := by
    unfold budget six cmi
    ring!
  linarith [p.zero]

theorem directional (h : Rank 9) (R : ℝ) (p : Poly h) (cl : ∀ m, h m = h (close m))
    (source : h 4 = R) (joint : h 7 = 3*R)
    (c2 : h 8 + h 16 ≤ 2) (c3 : h 32 + h 64 ≤ 2) (cm : h 128 + h 256 ≤ 4) :
    R ≤ 8/7 := by
  have eq := nine_terms h R p cl source joint
  unfold budget six at eq
  linarith [p.sub 8 64 4,p.sub 8 128 0,p.sub 16 32 0,p.sub 16 256 0,
    p.sub 32 256 16,p.sub 64 128 12]

/-- Capacities in the two directions of each edge in miss order.
Rows come from the six displayed progressive cuts. -/
theorem planar_pde (x : ℕ → ℝ) (R : ℝ)
    (cap : ∀ e : Fin 8, x (2*e.val) + x (2*e.val+1) ≤ 1) (nonneg : ∀ i, 0 ≤ x i)
    (a : 2*R ≤ x 3 + x 5 + x 6 + x 10 + x 13)
    (b : 2*R ≤ x 0 + x 2 + x 11 + x 12)
    (c : 3*R ≤ x 0 + x 3 + x 9 + x 11 + x 13)
    (d : 2*R ≤ x 2 + x 5 + x 7 + x 11 + x 12)
    (e : 3*R ≤ x 4 + x 7 + x 9 + x 12 + x 14)
    (f : 3*R ≤ x 0 + x 2 + x 4 + x 6 + x 10 + x 13) : R ≤ 6/5 := by
  linarith! [cap 0,cap 1,cap 2,cap 3,cap 4,cap 5,cap 6,cap 7,nonneg 1,nonneg 8,nonneg 15]

def potentials : List (List ℕ) := [[1,3,2,1,3,2],[3,2,3,2,2,3],[2,1,2,1,3,2],
  [2,1,3,2,1,3],[2,1,3,2,2,1],[3,2,1,0,2,1]]

def arcs := Finite.miss.flatMap fun e => [e,e.swap]
def down (L : List ℕ) (e : Arc) := decide (L[e.2]! < L[e.1]!)

def row (L : List ℕ) :=
  (Finite.triple.countP (down L), (List.range 16).filter fun i => down L arcs[i]!)

theorem pde_rows : potentials.map row =
    [(2,[3,5,6,10,13]),(2,[0,2,11,12]),(3,[0,3,9,11,13]),
     (2,[2,5,7,11,12]),(3,[4,7,9,12,14]),(3,[0,2,4,6,10,13])] := by decide +kernel

def split10 : List ℕ := [10,0,5,5,6,4,4,6,0,10,5,5,4,6,10,0]

def feasible (m : ℕ) : Bool :=
  let L := (List.range 6).map (fun i => (m / 4^i) % 4)
  let r := row L
  decide (12*r.1 ≤ (r.2.map fun i => split10[i]!).sum)

theorem pde_feasible : (List.range 4096).all feasible = true := by decide +kernel

/-- Peeling the lowest remaining source. A surviving arc can never
decrease the level along a walk. -/
theorem peel {V : Type} (L : V → ℕ) (s t u : V) (target : L t < L s)
    (remaining : L s ≤ L u) (walk : Relation.ReflTransGen (fun a b => L a ≤ L b) u t) :
    False := by
  have h : L u ≤ L t := by
    clear target
    induction walk with
    | refl => exact le_rfl
    | tail _ h ih => exact le_trans ih h
  omega

end RhoFloor.Track76.Shannon
