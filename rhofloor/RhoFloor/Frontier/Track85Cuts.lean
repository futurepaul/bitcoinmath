module

public import RhoFloor.Frontier.Track85Rates
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace RhoFloor.Track85.Cuts
open Track76

abbrev Paint := ℕ → Bool
abbrev Star := ℕ × List ℕ

def marked (c : Paint) (xs : List ℕ) := xs.countP c
def size (c : Paint) (es : List Arc) := es.countP fun e => c e.1 != c e.2
def flip (c : Paint) : Paint := fun i => !(c i)
def pair (i j : ℕ) : Arc := (min i j,max i j)
def fan (i : ℕ) (xs : List ℕ) := xs.map (pair i)
def complete (xs ys : List ℕ) := ys.flatMap fun j => fan j xs

def clique : List ℕ → List Arc
  | [] => []
  | i::xs => fan i xs ++ clique xs

def stars (S : List Star) := S.flatMap fun t => fan t.1 t.2
def blocks (S : List Star) := S.flatMap fun t => clique t.2
def leaves (S : List Star) := S.flatMap Prod.snd
def hubs (S : List Star) := S.map Prod.fst

variable (c : Paint)

theorem marked_add (xs ys : List ℕ) :
    marked c (xs ++ ys) = marked c xs + marked c ys := List.countP_append

theorem size_add (xs ys : List Arc) :
    size c (xs ++ ys) = size c xs + size c ys := List.countP_append

theorem complement (xs : List ℕ) :
    marked c xs + marked (flip c) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold marked flip at *
    cases e : c i <;> simp [e] at * <;> omega

theorem unchanged (es : List Arc) : size (flip c) es = size c es := by
  simp [size,flip]

theorem fan_size (i : ℕ) (xs : List ℕ) :
    size c (fan i xs) = if c i then marked (flip c) xs else marked c xs := by
  induction xs with
  | nil => simp [size,marked,fan]
  | cons j xs ih =>
    change size c (pair i j :: fan i xs) = _
    unfold size marked flip at *
    simp only [List.countP_cons,ih]
    rcases le_total i j with h|h
    · cases e : c i <;> cases f : c j <;> simp [pair,min_eq_left h,max_eq_right h,e,f]
    cases e : c i <;> cases f : c j <;> simp [pair,min_eq_right h,max_eq_left h,e,f]

theorem complete_size (xs ys : List ℕ) :
    size c (complete xs ys) =
      marked c xs * marked (flip c) ys + marked c ys * marked (flip c) xs := by
  induction ys with
  | nil => simp [complete,marked,size]
  | cons j ys ih =>
    change size c (fan j xs ++ complete xs ys) = _
    rw [size_add,fan_size,ih]
    unfold marked flip
    cases e : c j <;> simp [e] <;> ring

theorem clique_size (xs : List ℕ) :
    size c (clique xs) = marked c xs * marked (flip c) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [clique,size_add,fan_size,ih]
    unfold marked flip
    cases e : c i <;> simp [e] <;> ring

theorem repeated {xs ys : List ℕ} {d : ℕ}
    (h : xs.isPerm (List.replicate d ys).flatten) :
    marked c xs = d * marked c ys := by
  have eq : marked c xs = marked c (List.replicate d ys).flatten :=
    (List.isPerm_iff.mp h).countP_eq _
  rw [eq]
  clear h eq
  induction d with
  | zero => simp [marked]
  | succ d ih => rw [List.replicate_succ,List.flatten_cons,marked_add,ih,Nat.succ_mul,add_comm]

theorem perm {xs ys : List Arc} (h : xs.isPerm ys) : size c xs = size c ys :=
  (List.isPerm_iff.mp h).countP_eq _

theorem decompose (s : Star) (S : List Star) :
    size c (stars (s::S)) = size c (fan s.1 s.2) + size c (stars S) ∧
    size c (blocks (s::S)) = size c (clique s.2) + size c (blocks S) ∧
    marked c (leaves (s::S)) = marked c s.2 + marked c (leaves S) ∧
    marked c (hubs (s::S)) = marked c (hubs S) + (if c s.1 then 1 else 0) := by
  refine ⟨size_add c _ _,size_add c _ _,marked_add c _ _,?_⟩
  simp [marked,hubs,List.countP_cons]

end RhoFloor.Track85.Cuts
