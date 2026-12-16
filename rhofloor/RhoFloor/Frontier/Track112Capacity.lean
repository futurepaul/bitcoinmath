module
public import RhoFloor.Frontier.Track112Wires

@[expose] public section
noncomputable section
namespace RhoFloor.Track112
open Finset Track105
open scoped Classical

-- Constants, five raw columns and every pair of distinct columns,
-- represented by the bits of their 32-row truth tables.
def rawFive : List ℕ := [2863311530,3435973836,4042322160,4278255360,4294901760]

def opposite (x : ℕ) := x ^^^ 4294967295

def basisPair (x y : ℕ) :=
  [x &&& y,opposite x &&& y,x &&& opposite y,opposite x &&& opposite y,x ^^^ y]

def binaryImage : List ℕ :=
  let reps := 0 :: (rawFive ++ rawFive.flatMap fun x =>
    (rawFive.filter fun y => decide (x < y)).flatMap (basisPair x))
  reps ++ reps.map opposite

def modImage := (List.range 4).map fun i => ([0,4294967295] ++ rawFive)[i%8]?.getD 0

theorem modular_overflow :
    let N := 1
    let s := 1
    let a := 2
    let b := 10
    let d := 5
    s^10 = N^11 ∧ 2^(a-1) < s+N+2 ∧ s+N+2 ≤ 2^a ∧ b = (2*s+1)*a+4*s ∧
    2^(d-1) < 2*b ∧ 2*b ≤ 2^d ∧ 2^a < s+d+2 ∧ modImage.eraseDups.length = 4 ∧
    4042322160 ∉ modImage ∧ 4042322160 ∈ binaryImage ∧ binaryImage.eraseDups.length = 112 := by
  decide +kernel

def pairCode (x y : Bool) : List Bool :=
  [false,x,y,x && y,!x && y,x && !y,!x && !y,x ^^ y]

theorem pair_classification :
    let codes := fun x y => pairCode x y ++ (pairCode x y).map Bool.not
    ∀ f : Fin 4 → Bool, ∃ i : Fin 16,
      (codes false false)[i.val]? = some (f 0) ∧ (codes true false)[i.val]? = some (f 1) ∧
      (codes false true)[i.val]? = some (f 2) ∧ (codes true true)[i.val]? = some (f 3) := by
  intro codes f
  generalize f 0 = a
  generalize f 1 = b
  generalize f 2 = c
  generalize f 3 = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def reps (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => reps d t * (5*((d+t)*(d+t-1)/2))

def capacity (d : ℕ) : ℕ → ℕ
  | 0 => 2*(d+1)
  | t+1 => capacity d t + 2*reps d (t+1)

theorem capacity_formula (d s : ℕ) :
    capacity d s = 2*(d+1)+2*∑ t ∈ range s, ∏ i ∈ range (t+1), 5*(d+i).choose 2 := by
  have count (t : ℕ) : reps d t = ∏ i ∈ range t, 5*(d+i).choose 2 := by
    induction t with
    | zero => simp [reps]
    | succ t ih => rw [reps,ih,prod_range_succ,Nat.choose_two_right]
  induction s with
  | zero => simp [capacity]
  | succ s ih => rw [capacity,ih,count,sum_range_succ]; ring

theorem normalized_capacity {X : Type} (d s : ℕ) (tables : Finset X)
    (direct : Fin (2*(d+1)) → X)
    (gates : ∀ t : Fin s, Bool × Fin (reps d (t.val+1)) → X)
    (cover : ∀ x ∈ tables, (∃ i, direct i = x) ∨ ∃ t i, gates t i = x) :
    #tables ≤ capacity d s := by
  let names := Sum.elim direct (fun u : Σ t : Fin s, Bool × Fin (reps d (t.val+1)) =>
    gates u.1 u.2)
  have sub : tables ⊆ univ.image names := by
    intro x hx
    rcases cover x hx with ⟨i,rfl⟩|⟨t,i,rfl⟩
    · exact mem_image_of_mem names (mem_univ (.inl i))
    exact mem_image_of_mem names (mem_univ (.inr ⟨t,i⟩))
  apply (card_le_card sub).trans (card_image_le.trans _)
  rw [card_univ,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rw [← Finset.sum_range (fun i => 2*reps d (i+1))]
  clear sub cover names gates
  induction s with
  | zero => simp [capacity]
  | succ s ih => rw [sum_range_succ,capacity,← add_assoc]; gcongr

-- The first and second components are the last product and cumulative count.
def tally (d s : ℕ) := Nat.rec (motive := fun _ => ℕ × ℕ) (1,2*(d+1))
  (fun i u => let a := u.1 * (5*((d+i)*(d+i-1)/2)); (a,u.2+2*a)) s

theorem tally_eq (d s : ℕ) : tally d s = (reps d s,capacity d s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change (let a := (tally d s).1 * (5*((d+s)*(d+s-1)/2)); (a,(tally d s).2+2*a)) = _
    rw [ih]; rfl

def smallChecks : List (ℕ × ℕ × ℕ × ℕ) := [
  (1,1,5,10),(1,5,7,53),(2,3,7,33),(2,10,8,124),(5,25,10,355),(6,8,8,100)]

theorem fallback_capacity :
    ∀ row ∈ smallChecks, capacity row.2.2.1 row.2.1 ≤ 2^row.2.2.2 := by
  have h : smallChecks.all (fun r => decide ((tally r.2.2.1 r.2.1).2 ≤ 2^r.2.2.2)) = true := by
    decide +kernel
  simpa only [List.all_eq_true,tally_eq,decide_eq_true_eq] using h

theorem total_decoder {X : Type} [Fintype X] [Nonempty X] (a b d s : ℕ)
    (modular : Fin (2^b) → X)
    (adequate : s+d+2 ≤ 2^a → Function.Surjective modular)
    (small : 2^a < s+d+2 → Fintype.card X ≤ capacity d s ∧ capacity d s ≤ 2^b) :
    ∃ decode : Fin (2^b) → X, Function.Surjective decode ∧
      (s+d+2 ≤ 2^a → decode = modular) := by
  by_cases ok : s+d+2 ≤ 2^a
  · exact ⟨modular,adequate ok,fun _ => rfl⟩
  obtain ⟨h,k⟩ := small (by omega)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card X ≤ Fintype.card (Fin (2^b))
    by rw [Fintype.card_fin]; exact h.trans k)
  exact ⟨Function.invFun j,Function.invFun_surjective j.injective,fun h => (ok h).elim⟩

end RhoFloor.Track112
