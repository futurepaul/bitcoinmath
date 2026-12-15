module

public import RhoFloor.Frontier.Track74Parameters
public import RhoFloor.Frontier.Track74Generator
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.Powerset

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

variable {n s : ℕ}

abbrev Weights (n s : ℕ) := F × Cube n × (Fin s → Cube n) × (Fin s → Cube n)

def dense (w : Weights n s) (x : Cube n) : F :=
  w.1 + dot w.2.1 x + ∑ k, dot (w.2.2.1 k) x * dot (w.2.2.2 k) x

def polar (u v : Weights n s) : Table n := dense (u+v) + dense u + dense v

def polarSpan (n s : ℕ) :=
  Submodule.span F {p : Table n | ∃ u v : Weights n s, polar u v = p}

def linearSpan (n : ℕ) :=
  Submodule.span F {p : Table n | ∃ (c : F) (a : Cube n), (fun x => c + dot a x) = p}

theorem dot_left (a b x : Cube n) : dot (a+b) x = dot a x + dot b x := by
  simp [dot,add_mul,sum_add_distrib]

@[simp] theorem dot_unit (i : Fin n) (x : Cube n) : dot (Pi.single i 1) x = x i := by
  simp [dot,Pi.single_apply,ite_mul]

@[simp] theorem dot_zero (x : Cube n) : dot 0 x = 0 := by simp [dot]

def leftWeight (k : Fin s) (i : Fin n) : Weights n s :=
  (0,0,Pi.single k (Pi.single i 1),0)

def rightWeight (k : Fin s) (i : Fin n) : Weights n s :=
  (0,0,0,Pi.single k (Pi.single i 1))

theorem cross_term (k : Fin s) (i j : Fin n) :
    polar (leftWeight k i) (rightWeight k j) = fun x => x i * x j := by
  funext x
  simp [polar,dense,leftWeight,rightWeight]
  rw [sum_eq_single k]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem dense_parameter_upper (s : ℕ) (x : Cube n) :
    Deg 2 (fun w : Weights n s => dense w x) := by
  unfold dense
  apply Deg.add
  · apply Deg.mono (d := 1) _ (by decide)
    apply Deg.add
    · exact .linear fun _ _ => rfl
    · apply Deg.linear; intro a b; exact dot_left _ _ _
  · refine Deg.sum (d := 2) (V := Weights n s) (univ : Finset (Fin s)) (fun k w => dot (w.2.2.1 k) x * dot (w.2.2.2 k) x) ?_
    intro k _
    apply Deg.mul (d := 1) (e := 1)
    · apply Deg.linear; intro a b; exact dot_left _ _ _
    · apply Deg.linear; intro a b; exact dot_left _ _ _

theorem dense_parameter_exact (k : Fin s) {x : Cube n} (hx : x ≠ 0) :
    Exact 2 (fun w : Weights n s => dense w x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have he : x i = 1 := (bit _).resolve_left hi
  refine ⟨dense_parameter_upper _ _,?_⟩
  intro d hd
  by_contra! h
  let u := leftWeight k i
  let v := rightWeight k i
  have ha := hd.mono (show d ≤ 1 by omega) v u 0
  simp only [diff,zero_add,show dense (0 : Weights n s) x = 0 by simp [dense],add_zero] at ha
  have hp := congrFun (cross_term k i i) x
  change dense (u+v) x + dense u x + dense v x = x i * x i at hp
  simp [ha,he] at hp

theorem dense_layer (w : Weights n s) : Layer (Cube n) 1 (dense w) := by
  have hd (a : Cube n) : Layer (Cube n) 0 (dot a) := .base (.linear (dot_add _))
  have h (t : Finset (Fin s)) : Layer (Cube n) 1
      (fun x => ∑ k ∈ t, dot (w.2.2.1 k) x * dot (w.2.2.2 k) x) := by
    induction t using Finset.induction_on with
    | empty => simp only [sum_empty]; exact .lift (.base (.const _ _))
    | @insert k t hk ih =>
      simp only [sum_insert hk]; exact .xor (.gate (hd _) (hd _)) ih
  exact .xor (.lift (.xor (.base (.const _ _)) (hd _))) (h univ)

theorem dense_avoid (hn : 3 ≤ n) (w : Weights n s) : dense w ≠ mon univ := by
  intro he
  have hd : Deg 2 (dense w) := (dense_layer w).degree
  rw [he] at hd
  have h := (mon_exact _).2 2 hd
  simp at h; omega

/-- Squarefree truth tables are independent. Evaluate the putative relation
on the indicator of a smallest nonzero coefficient. -/
theorem mon_independent (B : Finset (Finset (Fin n))) :
    LinearIndependent F (fun t : B => mon t.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! hn
  let T := univ.filter (fun t => c t ≠ 0)
  obtain ⟨t,ht,hm⟩ := exists_min_image T (fun t => t.val.card)
    (by simpa [T,filter_nonempty_iff] using hn)
  let x : Cube n := fun i => if i ∈ t.val then 1 else 0
  have he := congrFun hc x
  simp only [Finset.sum_apply, Pi.smul_apply,Pi.zero_apply] at he
  rw [sum_eq_single t] at he
  · have hx : mon t.val x = 1 := prod_eq_one fun i hi => by simp [x,hi]
    exact (mem_filter.mp ht).2 (by simpa [hx] using he)
  · intro b _ hb
    by_cases h : c b = 0
    · simp [h]
    have hsub : ¬b.val ⊆ t.val := fun hbt =>
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hbt,fun e => hb (Subtype.ext e)⟩)).not_ge
        (hm b (mem_filter.mpr ⟨mem_univ _,h⟩))
    obtain ⟨i,hi,hni⟩ := not_subset.mp hsub
    have hx : mon b.val x = 0 := prod_eq_zero hi (by simp [x,hni])
    simp [hx]
  · simp

end RhoFloor.Track74
