module
public import RhoFloor.Frontier.Track111Bias
public import RhoFloor.Frontier.Track111Encoding
public import RhoFloor.Frontier.Track111Certificates
public import RhoFloor.Frontier.Track111Quadratic
public import RhoFloor.Frontier.Track111Counting
public import RhoFloor.Frontier.Track111Degree
public import RhoFloor.Frontier.Track111Reverse
public import RhoFloor.Frontier.Track111Growth
public import RhoFloor.Frontier.Track111Tests
public import RhoFloor.Frontier.Track111Schedule
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- A genuine one-bit marginal. The identity has no dual dependency. -/
theorem identity_projection (x y : Bit) :
    Nat.card {v : Bit // v = x} = Nat.card {v : Bit // v = y} := by
  have h := uniform_projection (LinearMap.id (R := Bit) (M := Bit)) (by norm_num : (0:ℝ)<1)
    (by intro φ ne dep; exact (ne dep).elim)
  exact h.2 x y

theorem complete_bit_graph :
    ∃ (lang : Bool → Finset Bool) (route : Bool → Unit → Unit),
      (∀ x, x ∈ lang x) ∧ (∀ x, route x () = ()) ∧
      2^0 ≤ (1*Fintype.card Unit*2^(2*0))^Fintype.card Unit := by
  let L := fun _ : Bool => (univ : Finset Bool)
  let R := fun (_ : Bool) (_ : Unit) => ()
  refine ⟨L,R,fun x => mem_univ _,fun _ => rfl,?_⟩
  exact adaptive_bound (M := 1) (fun _ => (univ : Finset Bool)) (fun _ => id)
    (fun _ => 1) univ R L (by decide) (by simp) (by simp)
    (by intro x _ z; exact ⟨(z ()).val,mem_univ _,by simp⟩)
    (by intro x _; decide) (by intro e; decide) univ_nonempty

theorem one_record_walk :
    walk (fun (n : ℕ) (b : Bool) => if b then 0 else n) (fun n => n) 1 1 = 0 := by rfl

theorem odd_seven : topANF (legal (a := 4) ⟨7,by decide⟩) = 1 :=
  odd_top _ (by decide)

theorem counter_path : 3*(∑ i ∈ range 3, if i < 2 then 1 else 0) ≤ 2*3 := by
  let m := fun i : ℕ => 2^(48*(2-i))
  apply mass_telescope 3 m _ (by decide) (by decide)
  intro i hi
  interval_cases i <;> decide

theorem quadratic_split (x : Space23) :
    quadratic x =
      (∑ i : Fin 11 with i.val < 7, x.1.1 i*x.1.2 i) +
      (∑ i : Fin 11 with ¬ i.val < 7, x.1.1 i*x.1.2 i) :=
  (sum_filter_add_sum_filter_not _ _ _).symm

theorem parent_once (S : Finset (Fin 512)) (out parent : ℕ) (different : out ≠ parent)
    (cross : Fin 512 → Finset ℕ) (narrow : ∀ i, (cross i).card ≤ 1)
    (output : ∀ i, i.val < 511 → out ∈ cross i)
    (retained : ∀ i ∈ S, ∀ j ∈ S, i < j → parent ∈ cross i) : S.card ≤ 1 := by
  apply card_le_one.mpr
  have h (i j : Fin 512) (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) : False := by
    have a := card_le_one.mp (narrow i)
      out (output i (by omega)) parent (retained i hi j hj lt)
    exact different a
  intro i hi j hj
  exact le_antisymm (le_of_not_gt (h j i hj hi)) (le_of_not_gt (h i j hi hj))

theorem mixed_example :
    ∃ j f u c o : Fin 3 → ℕ,
      (∑ i, j i) = 2 + (∑ i, forward (j i) (f i)) ∧
      (∑ i, merger (j i)) = 1 ∧ (∑ i, sideCost (j i) (u i) (c i)) = 3 ∧
      (∑ i, o i) = 1 ∧ 3*5 ≥ 5*2-5 := by
  let j : Fin 3 → ℕ := fun i => if i.val = 2 then 2 else 1
  let f : Fin 3 → ℕ := fun i => if i.val = 2 then 0 else 1
  let u : Fin 3 → ℕ := fun i => if i.val = 2 then 3 else 0
  let c : Fin 3 → ℕ := fun _ => 0
  let o : Fin 3 → ℕ := fun i => if i.val = 2 then 1 else 0
  refine ⟨j,f,u,c,o,by decide,by decide,by decide,by decide,?_⟩
  apply mixed_lower_bound (n := 2) (s := 5) (pins := 3) (h := 6) (k := 12) j f u c o
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  · intro i hj ho
    fin_cases i <;> simp [j,o] at hj ho
  · intro i _ hk
    fin_cases i <;> simp [j] at hk
  intro i hi
  fin_cases i <;> simp [j,u,c] at hi ⊢

theorem simulation_example (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (2:ℝ)^(ε*n) := by
  apply subexponential (fun (_ : Unit) (_ : ℕ) => 1) (α := 1/2)
    (by norm_num) (by norm_num) _ _ () ε h
  · intro i
    refine ⟨i,i,fun n => n/2,fun n => n/2,1,0,by norm_num,?_,?_,?_⟩
    · exact tendsto_atTop.2 fun k => (eventually_ge_atTop (2*k)).mono fun n hn => by omega
    · exact tendsto_atTop.2 fun k => (eventually_ge_atTop (2*k)).mono fun n hn => by omega
    filter_upwards with n
    have b : (↑(n/2 : ℕ):ℝ)*2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
    norm_num
    linarith
  intro _
  refine ⟨1,0,by norm_num,?_⟩
  filter_upwards with n
  simpa using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)

end RhoFloor.Track111
