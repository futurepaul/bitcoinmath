module
-- Shared finite lemmas adapted from Track 109. See the Track 113 proof draft.
public import RhoFloor.Frontier.Track113Cycle
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace RhoFloor.Track113

open Finset

def volume (vertices inside legs : ℕ) := vertices + inside + legs

def cell {R : Type} (a b c d : R) (i j : Bool) :=
  if i then (if j then d else c) else (if j then b else a)

def unit2 : Bool → Bool → ℚ := cell 1 0 0 1
def signedA (x : Bool) := if x then cell (0:ℚ) (-1) 1 (-1) else unit2
def signedB (x : Bool) := if x then cell (-1:ℚ) (-1) (-1) 0 else unit2
def signedC (x : Bool) := if x then cell (0:ℚ) 1 (1/2) (-1) else cell 1 0 0 0
def signedD (x : Bool) := if x then cell (0:ℚ) (-1) (1/2) (-1) else cell 1 (-1) 0 (-1/2)

def overBit {R : Type} [Add R] (f : Bool → R) := f false + f true

def square {R : Type} [Add R] [Mul R] (A B C D : Bool → Bool → Bool → R)
    (a b c d : Bool) :=
  overBit fun i => overBit fun j => overBit fun u => overBit fun v =>
    A a i u * B b u j * C c i v * D d v j

theorem signed_witness : volume 4 4 4 = 12 ∧
    ∀ a b c d, square signedA signedB signedC signedD a b c d =
      ((target a b c d).toNat : ℚ) := by decide +kernel

def switch (lo hi : ℕ) (x i j : Bool) :=
  ((if x then hi else lo).testBit (2*i.toNat + j.toNat)).toNat

def six (a b c d : Bool) :=
  overBit fun i => overBit fun j => overBit fun k => overBit fun l =>
    overBit fun u => overBit fun v => overBit fun w =>
      switch 9 4 a i u * switch 9 2 b u j *
      switch 12 1 i k v * switch 2 9 j v l *
      switch 3 9 d k w * switch 6 8 c w l

theorem positive_witness : volume 6 7 4 = 17 ∧
    (∀ a b c d, six a b c d = (target a b c d).toNat) ∧
    ∀ lo hi x i j, switch lo hi x i j = 0 ∨ switch lo hi x i j = 1 := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  intros
  unfold switch
  cases Nat.testBit .. <;> decide

theorem tensor_witness (t : ℕ) (x : Fin t → Bool × Bool × Bool × Bool) :
    volume (4*t) (4*t) (4*t) = 12*t ∧ volume (6*t) (7*t) (4*t) = 17*t ∧
    (∏ i, square signedA signedB signedC signedD (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2) =
      ∏ i, ((target (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2).toNat : ℚ) ∧
    (∏ i, six (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2) =
      ∏ i, (target (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2).toNat := by
  simp [volume,signed_witness.2,positive_witness.2.1]
  omega

noncomputable section

abbrev Weight := Bool → Bool → Bool → ℝ
def PositiveCycle (f : Four) : Prop :=
  ∃ A B C D : Weight, (∀ x i j, 0 ≤ A x i j ∧ 0 ≤ B x i j ∧ 0 ≤ C x i j ∧ 0 ≤ D x i j) ∧
    ∀ a b c d, (∑ i, ∑ j, ∑ u, ∑ v, A a i u * B b u v * C c v j * D d j i) =
      ((f a b c d).toNat : ℝ)

theorem support_of_cycle (f : Four) (h : PositiveCycle f) : HasCycle f := by
  classical
  obtain ⟨A,B,C,D,H,E⟩ := h
  refine ⟨fun x i j => decide (0 < A x i j), fun x i j => decide (0 < B x i j),
    fun x i j => decide (0 < C x i j), fun x i j => decide (0 < D x i j),?_⟩
  intro a b c d
  have np (i j u v) := mul_nonneg (mul_nonneg (mul_nonneg (H a i u).1 (H b u v).2.1)
    (H c v j).2.2.1) (H d j i).2.2.2
  rw [show f a b c d = true ↔ 0 < ((f a b c d).toNat : ℝ) by cases f a b c d <;> simp,
    ← E]
  simp only [decide_eq_true_eq]
  have pos {I : Type} [Fintype I] (g : I → ℝ) (hg : ∀ i, 0 ≤ g i) :
      0 < ∑ i, g i ↔ ∃ i, 0 < g i := by
    simp [sum_pos_iff_of_nonneg (fun i _ => hg i)]
  rw [pos _ (fun i => sum_nonneg fun j _ => sum_nonneg fun u _ => sum_nonneg fun v _ => np i j u v)]
  apply exists_congr; intro i
  rw [pos _ (fun j => sum_nonneg fun u _ => sum_nonneg fun v _ => np i j u v)]
  apply exists_congr; intro j
  rw [pos _ (fun u => sum_nonneg fun v _ => np i j u v)]
  apply exists_congr; intro u
  rw [pos _ (np i j u)]
  apply exists_congr; intro v
  have ha := (H a i u).1
  have hb := (H b u v).2.1
  have hc := (H c v j).2.2.1
  have hd := (H d j i).2.2.2
  simp only [mul_pos_iff, not_lt_of_ge ha, not_lt_of_ge hb,
    not_lt_of_ge hc, not_lt_of_ge hd, and_false, or_false, and_assoc]

theorem cycle_rotation (f : Four) (h : HasCycle f) : HasCycle (fun b c d a => f a b c d) := by
  obtain ⟨A,B,C,D,H⟩ := h
  refine ⟨B,C,D,A,fun b c d a => ?_⟩
  rw [H]
  constructor
  · rintro ⟨i,j,u,v,p,q,r,s⟩; exact ⟨u,i,v,j,q,r,s,p⟩
  · rintro ⟨i,j,u,v,p,q,r,s⟩; exact ⟨j,v,i,u,s,p,q,r⟩

theorem cycle_reversal (f : Four) (h : HasCycle f) : HasCycle (fun d c b a => f a b c d) := by
  obtain ⟨A,B,C,D,H⟩ := h
  let flip := fun T : Site => fun x i j => T x j i
  refine ⟨flip D,flip C,flip B,flip A,fun d c b a => ?_⟩
  rw [H]
  constructor <;> rintro ⟨i,j,u,v,p,q,r,s⟩ <;> exact ⟨i,u,j,v,s,r,q,p⟩


def around (f : Four) : List Four :=
  [f, fun b c d a => f a b c d, fun c d a b => f a b c d, fun d a b c => f a b c d,
   fun d c b a => f a b c d, fun c b a d => f a b c d,
   fun b a d c => f a b c d, fun a d c b => f a b c d]

def orders : List Four :=
  around target ++ around (fun a b d c => target a b c d) ++ around (fun a c b d => target a b c d)

private theorem no_around {f g : Four} (h : ¬ HasCycle f) (hg : g ∈ around f) :
    ¬ HasCycle g := by
  intro H
  simp only [around,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h H
  · exact h (cycle_rotation _ (cycle_rotation _ (cycle_rotation _ H)))
  · exact h (cycle_rotation _ (cycle_rotation _ H))
  · exact h (cycle_rotation _ H)
  · exact h (cycle_reversal _ H)
  · exact h (cycle_rotation _ (cycle_reversal _ H))
  · exact h (cycle_rotation _ (cycle_rotation _ (cycle_reversal _ H)))
  · exact h (cycle_rotation _ (cycle_rotation _ (cycle_rotation _ (cycle_reversal _ H))))

def allViews (f : Four) :=
  around f ++ around (fun a b d c => f a b c d) ++ around (fun a c b d => f a b c d)

def Tested (f : Four) := f ∈ orders ∨ ∃ x, f ∈ allViews (punctured x)

theorem all_orders (f : Four) (hf : Tested f) : ¬ HasCycle f := by
  rcases hf with hf|⟨x,hf⟩
  · simp only [orders,List.mem_append] at hf
    rcases hf with (h|h)|h
    · exact no_around forbidden_cycle.1 h
    · exact no_around forbidden_cycle.2.1 h
    · exact no_around forbidden_cycle.2.2 h
  simp only [allViews,List.mem_append] at hf
  rcases hf with (h|h)|h
  · exact no_around (forbidden_punctured x).1 h
  · exact no_around (forbidden_punctured x).2.1 h
  · exact no_around (forbidden_punctured x).2.2 h

theorem no_positive_cycle (f : Four) (hf : Tested f) : ¬ PositiveCycle f :=
  fun h => all_orders f hf (support_of_cycle f h)

end

def treeG (a b c d : Bool) : ℤ :=
  cell 1 1 1 0 a b * cell 0 1 1 1 c d + cell 1 0 0 1 a b * cell 1 0 0 (-1) c d

def sixG (a b c d : Bool) :=
  overBit fun i => overBit fun j => overBit fun k => overBit fun l =>
    overBit fun u => overBit fun v => overBit fun w =>
      switch 2 9 a i u * switch 9 4 b u j *
      switch 2 4 i k v * switch 9 4 j v l *
      switch 9 2 c k w * switch 13 11 d w l

theorem promised_witness :
    volume 2 1 4 = 7 ∧ treeG true true true true = -1 ∧ sixG true true true true = 0 ∧
    ∀ a b c d, sixG a b c d = (punctured false a b c d).toNat ∧
      ((a && b && c && d) = false → treeG a b c d = (sixG a b c d : ℤ)) := by decide +kernel

theorem batch_g (t : ℕ) (a b c d : Fin t → Bool)
    (h : ∀ i, (a i && b i && c i && d i) = false) :
    volume (2*t) t (4*t) = 7*t ∧
    (∏ i, treeG (a i) (b i) (c i) (d i)) = ∏ i, ((sixG (a i) (b i) (c i) (d i)) : ℤ) ∧
    (∏ i, sixG (a i) (b i) (c i) (d i)) = ∏ i, (punctured false (a i) (b i) (c i) (d i)).toNat := by
  refine ⟨by unfold volume; omega,prod_congr rfl fun i _ => ?_,prod_congr rfl fun i _ => ?_⟩
  · exact (promised_witness.2.2.2 ..).2 (h i)
  · exact (promised_witness.2.2.2 ..).1

end RhoFloor.Track113
