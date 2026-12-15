module

public import RhoFloor.Frontier.Track76Shannon
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace RhoFloor.Track76.Fano
open Finset

def flag (p l : ℕ) : Bool := [0,1,3].contains ((p + 7 - l) % 7)
def edge (i : ℕ) : Arc := ((i/3 + [0,1,3][i%3]!) % 7, 7 + i/3)
def demand (i : ℕ) : Arc :=
  let e := ((i/4 + [2,4,5,6][i%4]!) % 7, 7 + i/4)
  if i%4 < 2 then e else e.swap

def level (k : ℕ) (second : Bool) (v : ℕ) : ℕ :=
  let p := (4+k)%7
  let l := (5+k)%7
  if v == p || (v ≥ 7 && flag p (v-7)) then (if second then 0 else 2)
  else if v == l+7 || (v < 7 && flag v l) then (if second then 1 else 0)
  else if second then 2 else 1

def dropAt (k : ℕ) (b : Bool) (e : Arc) : ℕ :=
  if level k b e.2 < level k b e.1 then 1 else 0

def charge (k : ℕ) (e : Arc) := dropAt k false e + 3 * dropAt k true e

theorem flag_audit :
    ((List.range 28).filter (fun i => (demand i).1 < 7)).length = 14 ∧
    (∀ i : Fin 21, flag (edge i).1 ((edge i).2-7) = true) ∧
    ∀ k : Fin 7, ∀ b : Bool, ((List.range 28).map fun i => dropAt k b (demand i)).sum = 14 := by
  decide +kernel

theorem edge_audit : ∀ i : Fin 21,
    (∑ k ∈ range 7, charge k (edge i)) = 6 ∧
    (∑ k ∈ range 7, charge k (edge i).swap) = 6 := by decide +kernel

noncomputable def payment (x y : ℕ → ℝ) (k : ℕ) (b : Bool) :=
  ∑ i ∈ range 21, (dropAt k b (edge i) * x i + dropAt k b (edge i).swap * y i)

theorem balanced (x y : ℕ → ℝ) (R : ℝ) (cap : ∀ i < 21, x i + y i ≤ 1)
    (pde : ∀ k < 7, ∀ b, 14 * R ≤ payment x y k b) :
    R ≤ 9/28 := by
  have row (k : ℕ) (hk : k ∈ range 7) :
      56 * R ≤ ∑ i ∈ range 21, ((charge k (edge i) : ℝ)*x i + charge k (edge i).swap*y i) := by
    have h1 := pde k (mem_range.mp hk) false
    have h2 := pde k (mem_range.mp hk) true
    unfold payment at *
    simp only [charge,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum] at *
    linarith
  have h := sum_le_sum row
  rw [sum_comm (s := range 7) (t := range 21)] at h
  have col (i : ℕ) (hi : i ∈ range 21) :
      (∑ k ∈ range 7, ((charge k (edge i) : ℝ)*x i + charge k (edge i).swap*y i)) ≤ 6 := by
    obtain ⟨ha,hb⟩ := edge_audit ⟨i,mem_range.mp hi⟩
    change ∑ k ∈ range 7, charge k (edge i) = 6 at ha
    change ∑ k ∈ range 7, charge k (edge i).swap = 6 at hb
    rw [sum_add_distrib,← sum_mul,← sum_mul,← Nat.cast_sum,← Nat.cast_sum,ha,hb]
    norm_num
    linarith [cap i (mem_range.mp hi)]
  have all := h.trans (sum_le_sum col)
  norm_num at all
  linarith

/-- For fixed point bits, minimize the signed slack separately on
each line. This reduces 16384 cuts to 128 short rows. -/
def lineSlack (m l : ℕ) (b : Bool) : ℤ :=
  ∑ p ∈ range 7, if m.testBit p = b then 0 else if flag p l then 3 else -1

def worst (m : ℕ) (l : ℕ) := min (lineSlack m l false) (lineSlack m l true)

theorem fano_min : ∀ m : Fin 128, (0 : ℤ) ≤ ∑ l ∈ range 7, worst m l := by decide +kernel

theorem fano_cut (m : Fin 128) (b : ℕ → Bool) :
    (0 : ℤ) ≤ ∑ l ∈ range 7, lineSlack m l (b l) := by
  refine (fano_min m).trans (sum_le_sum fun i _ => ?_)
  cases b i
  · exact min_le_left ..
  exact min_le_right ..

theorem fano_tight :
    crossCount ((List.range 21).map edge) 910 = 6 ∧
    crossCount ((List.range 28).map demand) 910 = 18 := by decide +kernel

end RhoFloor.Track76.Fano
