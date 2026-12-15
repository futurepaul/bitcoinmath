module

public import RhoFloor.Frontier.Track81Dual

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {J : Type} [DecidableEq J]

def toggle (S : Finset J) (i : J) := if i ∈ S then S.erase i else insert i S

def phase (s : Cube J) (S : Finset J) := ∏ i ∈ S, sign (s i)

theorem phase_toggle (s : Cube J) (S : Finset J) (i : J) :
    phase s (toggle S i) = sign (s i) * phase s S := by
  unfold toggle phase
  split
  · next h =>
    rw [← mul_prod_erase S (fun j => sign (s j)) h,← mul_assoc,← sq,sign_square,one_mul]
  exact prod_insert ‹_›

theorem toggle_size (S : Finset J) (i : J) :
    (toggle S i).card = if i ∈ S then S.card - 1 else S.card + 1 := by
  unfold toggle; split
  · exact card_erase_of_mem ‹_›
  exact card_insert_of_notMem ‹_›

abbrev Kernel (J : Type) := Finset J → ℚ
abbrev Potential (J : Type) := Kernel J → ℚ

def initial (J : Type) [DecidableEq J] : Kernel J := fun S => if S = ∅ then 1 else 0

def conditionOn (F : Finset J) (s : Cube J) : Kernel J :=
  fun S => if S ⊆ F then phase s S else 0

def Splits (P : Potential J) :=
  ∀ a b c : Kernel J, (∀ S, a S + b S = 2*c S) → P a + P b = 2*P c

omit [DecidableEq J] in
theorem split_sum {I : Type} (s : Finset I) (P : I → Potential J)
    (h : ∀ i ∈ s, Splits (P i)) : Splits (fun a => ∑ i ∈ s, P i a) := by
  intro a b c hab
  rw [← sum_add_distrib,Finset.mul_sum]
  exact sum_congr rfl (fun i hi => h i hi a b c hab)

private theorem branch (F : Finset J) (i : J) (hi : i ∉ F) (s : Cube J) (S : Finset J) :
    conditionOn (insert i F) (Function.update s i false) S +
    conditionOn (insert i F) (Function.update s i true) S = 2 * conditionOn F s S := by
  by_cases h : i ∈ S
  · have h' : ¬ S ⊆ F := fun hsf => hi (hsf h)
    have e (b : Bool) : phase (Function.update s i b) S = sign b * phase s (S.erase i) := by
      unfold phase
      rw [← mul_prod_erase S _ h,Function.update_self]
      exact congrArg (sign b * ·) (prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (mem_erase.mp hj).1])
    simp only [conditionOn,ite_eq_right h',e]
    split <;> norm_num [sign]
  have e (b : Bool) : phase (Function.update s i b) S = phase s S := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  have eq : S ⊆ insert i F ↔ S ⊆ F := by
    refine ⟨fun hs j hj => (mem_insert.mp (hs hj)).resolve_left ?_,fun hs => hs.trans (subset_insert ..)⟩
    rintro rfl; contradiction
  simp only [conditionOn,eq,e,two_mul]

/-- Exact conditional expectations. Each step compares two rational numbers. -/
def greedy (P : Potential J) : Finset J → List J → Cube J → Cube J
  | _,[],s => s
  | F,i::l,s =>
    let u := Function.update s i false
    let v := Function.update s i true
    let G := insert i F
    greedy P G l (if P (conditionOn G u) ≤ P (conditionOn G v) then u else v)

private theorem descent (P : Potential J) (hp : Splits P) (l : List J)
    (hl : l.Nodup) (F : Finset J) (hf : ∀ j ∈ l, j ∉ F) (s : Cube J) :
    P (conditionOn (F ∪ l.toFinset) (greedy P F l s)) ≤ P (conditionOn F s) := by
  induction l generalizing F s with
  | nil => simp [greedy]
  | cons i l ih =>
    have hh := List.nodup_cons.mp hl
    have hf' : ∀ j ∈ l, j ∉ insert i F := by
      intro j hj h
      rcases mem_insert.mp h with rfl|h
      · exact hh.1 hj
      exact hf j (List.mem_cons_of_mem _ hj) h
    have he := hp _ _ _ (branch F i (hf i (by simp)) s)
    rw [List.toFinset_cons,union_insert,← insert_union,greedy]
    apply (ih hh.2 _ hf' _).trans
    split <;> linarith

theorem greedy_bound [Fintype J] (P : Potential J) (hp : Splits P) :
    P (phase (greedy P ∅ univ.toList (fun _ => false))) ≤ P (initial J) := by
  have start (s : Cube J) : conditionOn ∅ s = initial J := by
    funext S; by_cases h : S = ∅ <;> simp [conditionOn,initial,h,phase]
  have finish (s : Cube J) : conditionOn univ s = phase s := by
    funext S; simp [conditionOn]
  simpa only [start,finish,toList_toFinset,empty_union] using
    descent P hp univ.toList (nodup_toList _) ∅ (by simp) (fun _ => false)
