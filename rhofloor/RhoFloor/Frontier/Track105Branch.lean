module
public import RhoFloor.Frontier.Track105Dual

@[expose] public section
namespace RhoFloor.Track105
open Finset Module

theorem support_split (t : Port) :
    weight t = (if t = (0,0,0) then 2 else 0) + (if t.1 = 1 then 1 else 0) := by
  revert t
  unfold weight Port Bit
  decide

theorem support_partition {X : Type} (s : Finset X) (t : X → Port) (f : X → ℤ) :
    (∑ x ∈ s, weight (t x) * f x) =
    2 * (∑ x ∈ s with t x = (0,0,0), f x) + ∑ x ∈ s with (t x).1 = 1, f x := by
  simp only [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [support_split]
  split_ifs <;> ring

theorem automatic_line (p q : Port) (line : p.1 ≠ q.1) (h : p.1 = 0) :
    weight q = 1 ∧ (p = 0 ∧ weight p = 2 ∨ p ≠ 0 ∧ weight p = 0) := by
  have ne : q.1 ≠ 0 := fun e => line (h.trans e.symm)
  by_cases hp : p = 0
  · subst p; simp [weight,ne]; rfl
  have np : p.2 ≠ (0,0) := fun e => hp (Prod.ext h e)
  simp [weight,ne,h,np,hp]

theorem rank_losses {V E : Type} [AddCommGroup V] [Module Bit V] [FiniteDimensional Bit V]
    [AddCommGroup E] [Module Bit E] (L : V →ₗ[Bit] E) (r : ℕ) (h : finrank Bit L.range = r) :
    finrank Bit L.ker + r = finrank Bit V := by
  rw [← h,add_comm,L.finrank_range_add_finrank_ker]

/-- Points, unordered pairs, the two translates of each nonzero normal, and the cube. -/
theorem affine_inventory :
    Fintype.card Port = 8 ∧ 8 + Nat.choose 8 2 + (8-1)*2 + 1 = 51 := by
  simp [Port,Bit,ZMod.card]
  decide

/-- The decision tree operates directly on a list of feasible frequencies.
Both children remove their tested tuple. -/
def branch {X : Type} (phase : X → ℤ) (ts : List (X → Port)) : List X → ℤ :=
  ts.foldr (fun t next xs =>
    2 * next (xs.filter fun x => t x == (0,0,0)) +
      next (xs.filter fun x => (t x).1 == 1)) (fun xs => (xs.map phase).sum)

theorem branch_correct {X : Type} (phase : X → ℤ) (ts : List (X → Port)) (xs : List X) :
    branch phase ts xs = (xs.map (fun x => (ts.map (fun t => weight (t x))).prod * phase x)).sum := by
  induction ts generalizing xs with
  | nil => simp [branch]
  | cons t ts ih =>
    rw [show branch phase (t :: ts) xs =
      2 * branch phase ts (xs.filter fun x => t x == (0,0,0)) +
      branch phase ts (xs.filter fun x => (t x).1 == 1) by rfl]
    simp only [ih,List.map_cons,List.prod_cons]
    induction xs with
    | nil => simp
    | cons x xs h =>
      simp only [List.filter_cons,List.map_cons,List.sum_cons,support_split (t x)]
      by_cases a : t x = (0,0,0) <;> by_cases b : (t x).1 = 1 <;>
        simp [a,b] <;> linarith only [h]

/-- Three gates xy, (xy)y, ((xy)y)x. Free coordinates are a₂,b₂,a₃,b₃. -/
def paths : List (Bit × Bit × Bit × Bit) :=
  [0,1].flatMap fun a => [0,1].flatMap fun b => [0,1].flatMap fun c => [0,1].map fun d => (a,b,c,d)

theorem branch_witness :
    let result := branch (fun z : Bit × Bit × Bit × Bit =>
      signBit (z.2.2.2*z.2.1 + z.1*z.2.1 + z.2.2.1*z.2.2.2))
      [fun z => (z.1,z.2.2.2,z.2.1), fun z => (z.2.2.1,z.1,z.2.1),
       fun z => (1,z.2.2.1,z.2.2.2)] paths
    result = 4 ∧ 4*result = 2^3 * (∑ x : Bit, ∑ y : Bit, signBit (x*y*y*x)) := by
  decide +kernel

/-- A nonempty subset is affine precisely when translating by one of
its points gives an XOR-closed set. Bit i of the mask denotes point i. -/
def affineMask (mask : ℕ) : Bool :=
  let points := (List.range 8).filter (fun i => mask.testBit i)
  let a := points.headD 0
  !points.isEmpty && points.all fun x => points.all fun y => mask.testBit (a ^^^ x ^^^ y)

theorem masks_checked : ((List.range 256).filter affineMask).length = 51 := by
  decide +kernel

end RhoFloor.Track105
