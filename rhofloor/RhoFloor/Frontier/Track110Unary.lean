module
public import RhoFloor.Frontier.Track110Routing

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def linearScore (w : I → ℚ) (x : I → Bool) := ∑ i, if x i then w i else 0
def best (w : I → ℚ) := ∑ i, min 0 (w i)
def minimizer (w : I → ℚ) (i : I) := decide (w i < 0)

theorem sign_floor (w : I → ℚ) (x : I → Bool) : best w ≤ linearScore w x := by
  apply sum_le_sum
  intro i _
  split <;> simp

theorem sign_rule (w : I → ℚ) (x : I → Bool) :
    linearScore w x = best w ↔ ∀ i, w i ≠ 0 → x i = minimizer w i := by
  unfold linearScore best
  rw [eq_comm,sum_eq_sum_iff_of_le (fun i _ => show min 0 (w i) ≤ if x i then w i else 0 by
      split <;> simp)]
  simp only [mem_univ,forall_true_left]
  apply forall_congr'
  intro i
  unfold minimizer
  rcases lt_trichotomy (w i) 0 with h|h|h <;> cases hx : x i <;>
    simp [h,ne_of_lt,ne_of_gt] <;> grind

theorem optimum (w : I → ℚ) : linearScore w (minimizer w) = best w :=
  (sign_rule _ _).mpr fun _ _ => rfl

def zeroSet (b : ℚ) (w : I → ℚ) (v : J → ℚ) : Set (I → Bool) :=
  {x | ∃ y, b + linearScore w x + linearScore v y = 0}

def Subcube (S : Set (I → Bool)) : Prop :=
  ∃ (pins : Set I) (a : I → Bool), ∀ x, x ∈ S ↔ ∀ i ∈ pins, x i = a i

theorem empty_or_subcube (b : ℚ) (w : I → ℚ) (v : J → ℚ)
    (nn : ∀ x y, 0 ≤ b + linearScore w x + linearScore v y) :
    zeroSet b w v = ∅ ∨ Subcube (zeroSet b w v) := by
  have h := nn (minimizer w) (minimizer v)
  rw [optimum,optimum] at h
  rcases h.eq_or_lt with e|e
  · right
    refine ⟨{i | w i ≠ 0},minimizer w,fun x => ?_⟩
    change (∃ y, b + linearScore w x + linearScore v y = 0) ↔ ∀ i, w i ≠ 0 → _
    rw [← sign_rule]
    constructor
    · rintro ⟨y,hy⟩
      linarith [sign_floor w x,sign_floor v y]
    intro hx
    exact ⟨minimizer v,by rw [optimum,hx,← e]⟩
  left
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨y,hy⟩
  linarith [sign_floor w x,sign_floor v y]

theorem constant_one :
    let w := (0 : Fin 1 → ℚ)
    let v := (0 : Fin 0 → ℚ)
    (∀ x y, 1 + linearScore w x + linearScore v y = 1) ∧
    zeroSet 1 w v = ∅ ∧ ¬ Subcube (zeroSet 1 w v) := by
  intro w v
  have e : zeroSet 1 w v = ∅ := by ext; simp [zeroSet,linearScore,w,v]
  refine ⟨by simp [linearScore,w,v],e,?_⟩
  rw [e]
  rintro ⟨p,a,h⟩
  exact (h a).mpr fun _ _ => rfl

theorem pins_realized (p : Set I) (a x : I → Bool) :
    (∑ i, if i ∈ p ∧ x i ≠ a i then (1:ℕ) else 0) = 0 ↔ ∀ i ∈ p, x i = a i := by
  simp

omit [Fintype I] in
theorem free_cube (S : Set (I → Bool)) (cube : Subcube S)
    (free : ∀ i, ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i) : ∀ x, x ∈ S := by
  obtain ⟨p,a,h⟩ := cube
  intro x
  apply (h x).mpr
  intro i hi
  obtain ⟨u,hu,v,hv,ne⟩ := free i
  exact (ne (((h u).mp hu i hi).trans ((h v).mp hv i hi).symm)).elim

theorem unary_obstructions (b : ℚ) (v : J → ℚ) (w : Fin 2 → ℚ) (u : Fin 3 → ℚ)
    (nw : ∀ x y, 0 ≤ b + linearScore w x + linearScore v y)
    (nu : ∀ x y, 0 ≤ b + linearScore u x + linearScore v y) :
    zeroSet b w v ≠ {x | x 0 = x 1} ∧ zeroSet b u v ≠ {x | ∃ i, x i = true} := by
  constructor
  · intro eq
    have e := empty_or_subcube _ _ _ nw
    rw [eq] at e
    rcases e with e|e
    · exact (Set.nonempty_iff_ne_empty.mp ⟨fun _ => true,rfl⟩) e
    have h := free_cube _ e (fun _ => ⟨fun _ => true,rfl,fun _ => false,rfl,by simp⟩)
    exact (show true ≠ false by decide) (h ![true,false])
  intro eq
  have e := empty_or_subcube _ _ _ nu
  rw [eq] at e
  rcases e with e|e
  · have h : (fun _ : Fin 3 => true) ∈ ({x | ∃ i, x i = true} : Set (Fin 3 → Bool)) := ⟨0,rfl⟩
    rw [e] at h
    exact h
  have h := free_cube _ e (fun i => ⟨fun _ => true,⟨0,rfl⟩,fun j => decide (j ≠ i),
    by fin_cases i <;> first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩,by simp⟩)
  obtain ⟨_,bad⟩ := h (fun _ => false)
  contradiction

theorem order_two : (∀ a b c z : Bit, value (a*b*c) ≤ penalty a b c z ∧
    penalty a b c (a*b) = value (a*b*c)) ∧
    ¬ ∃ x y z : ℚ, x = 0 ∧ x+y = 0 ∧ x+z = 0 ∧ x+y+z = 1 := by
  refine ⟨fun a b c z => ⟨(clause_gap a b c z).1,(clause_gap a b c z).2.1⟩,?_⟩
  rintro ⟨x,y,z,h,i,j,k⟩
  linarith

theorem one_query {A S : Type} (addr : S → A) (ok : S → Bool → Prop) :
    (¬ ∃ w : A → Bool, ∀ s, ok s (w (addr s))) ↔
    ∃ s t, addr s = addr t ∧ ¬ ok s false ∧ ¬ ok t true := by
  constructor
  · intro h
    by_contra! none
    apply h
    refine ⟨fun a => decide (∃ s, addr s = a ∧ ¬ok s false),fun t => ?_⟩
    by_cases k : ∃ s, addr s = addr t ∧ ¬ok s false
    · simp only [decide_eq_true k]
      obtain ⟨s,es,fs⟩ := k
      exact none s t es fs
    simp only [decide_eq_false k]
    exact of_not_not (fun bad => k ⟨t,rfl,bad⟩)
  rintro ⟨s,t,e,l,r⟩ ⟨w,h⟩
  have k := h s
  rw [e] at k
  have j := h t
  cases hw : w (addr t) <;> rw [hw] at k j <;> contradiction

theorem sat_score (V : I → ℕ) :
    best (fun i => (V i : ℚ)-1) = -(#{i | V i = 0} : ℚ) := by
  unfold best
  rw [← sum_boole (R := ℚ),← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  cases e : V i <;> simp [e]

theorem majority_padding (a threshold cap : ℕ) (h : threshold ≤ cap) :
    threshold < a ↔ 2*cap < 2*(a+(cap-threshold)) := by omega

end
end RhoFloor.Track110
