module

public import RhoFloor.Frontier.Track80Walsh
public import Mathlib.Data.Fin.VecNotation

/-! Delete the last vertex and join two reflected copies with two bridges. -/

@[expose] public section
namespace RhoFloor.Track80.Coil
open Walsh

variable {n L i j : ℕ}

def hd (x y : Bits n) := ∑ i, if x i = y i then 0 else 1
theorem hd_self (x : Bits n) : hd x x = 0 := by simp [hd]
theorem hd_comm (x y : Bits n) : hd x y = hd y x := by simp [hd,eq_comm]

def put (a : Bool) (x : Bits n) : Bits (n+1) := Fin.cons a x

theorem hd_put (a b : Bool) (x y : Bits n) :
    hd (put a x) (put b y) = (if a = b then 0 else 1) + hd x y := by
  simp [hd,put,Fin.sum_univ_succ]

def edge (L i j : ℕ) := j = i+1 ∨ (i = 0 ∧ j+1 = L) ∨ i = j+1 ∨ (j = 0 ∧ i+1 = L)

def Induced (L : ℕ) (v : ℕ → Bits n) :=
  ∀ i j, i < j → j < L → 0 < hd (v i) (v j) ∧
    (hd (v i) (v j) = 1 ↔ j = i+1 ∨ i = 0 ∧ j+1 = L)

theorem adjacent {v : ℕ → Bits n} (hv : Induced L v) (hL : 6 ≤ L)
    (hi : i < L) (hj : j < L) : hd (v i) (v j) = 1 ↔ edge L i j := by
  unfold edge
  rcases lt_trichotomy i j with h|h|h
  · have := hv _ _ h hj; omega
  · subst j; rw [hd_self]; omega
  rw [hd_comm]; have := hv _ _ h hi; omega

def seed (i : ℕ) : Bits 3 :=
  match i with
  | 0 => ![false,false,false]
  | 1 => ![false,false,true]
  | 2 => ![false,true,true]
  | 3 => ![true,true,true]
  | 4 => ![true,true,false]
  | _ => ![true,false,false]

theorem seed_ok : Induced 6 seed := by
  have h : ∀ i j : Fin 6, i.val < j.val → 0 < hd (seed i.val) (seed j.val) ∧
      (hd (seed i.val) (seed j.val) = 1 ↔ j.val = i.val+1 ∨ i.val = 0 ∧ j.val+1 = 6) := by
    decide +kernel
  exact fun i j hij hj => h ⟨i,by omega⟩ ⟨j,hj⟩ hij

def lift (L : ℕ) (v : ℕ → Bits n) (i : ℕ) : Bits (n+2) :=
  if i < L-1 then put false (put false (v i))
  else if i < L then put false (put true (v (L-2)))
  else if i < 2*L-1 then put true (put true (v (2*L-2-i)))
  else put true (put false (v 0))

private theorem path {v : ℕ → Bits n} (hv : Induced L v)
    (hij : i < j) (hj : j < L-1) :
    0 < hd (v i) (v j) ∧ (hd (v i) (v j) = 1 ↔ j = i+1) := by
  have := hv i j hij (by omega); omega

private theorem bridge {v : ℕ → Bits n} (hv : Induced L v)
    (hi : i < L) (hj : j < L) : hd (v i) (v j) = 0 ↔ i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := hv i j h hj; omega
  · subst j; simp [hd_self]
  rw [hd_comm]; have := hv j i h hi; omega

theorem doubling {v : ℕ → Bits n} (hL : 6 ≤ L) (hv : Induced L v) :
    Induced (2*L) (lift L v) := by
  intro i j hij hj
  unfold lift
  split_ifs <;> try omega
  all_goals simp only [hd_put,ite_true, Bool.false_eq_true,Bool.true_eq_false,ite_false,zero_add]
  · exact (path hv hij (by omega)).imp_right fun h => by omega
  · have := bridge (i := i) (j := L-2) hv (by omega) (by omega); omega
  · omega
  · have := bridge (i := i) (j := 0) hv (by omega) (by omega); omega
  · have := bridge (i := L-2) (j := 2*L-2-j) hv (by omega) (by omega); omega
  · omega
  · rw [hd_comm]
    have := path (i := 2*L-2-j) (j := 2*L-2-i) hv (by omega) (by omega)
    omega
  · have := bridge (i := 2*L-2-i) (j := 0) hv (by omega) (by omega); omega

theorem pad {v : ℕ → Bits n} (hv : Induced L v) :
    Induced L (fun i => put false (v i)) := by
  intro i j hij hj
  simpa only [hd_put,ite_true,zero_add] using hv i j hij hj

theorem odd_coils (k : ℕ) : ∃ v : ℕ → Bits (3+2*k), Induced (6*2^k) v := by
  induction k with
  | zero => exact ⟨seed,seed_ok⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    have := Nat.two_pow_pos k
    rw [show 3+2*(k+1) = 3+2*k+2 by omega,show 6*2^(k+1) = 2*(6*2^k) by ring]
    exact ⟨_,doubling (by omega) hv⟩

theorem all_coils (n : ℕ) (hn : 3 ≤ n) :
    ∃ v : ℕ → Bits n, Induced (6*2^((n-3)/2)) v := by
  obtain ⟨v,hv⟩ := odd_coils ((n-3)/2)
  generalize he : (n-3)/2 = k at *
  rcases (show n = 3+2*k ∨ n = 3+2*k+1 by omega) with h|h
  · rw [h]; exact ⟨v,hv⟩
  · rw [h]; exact ⟨_,pad hv⟩

end RhoFloor.Track80.Coil
