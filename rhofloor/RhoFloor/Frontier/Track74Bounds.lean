module

public import RhoFloor.Frontier.Track74Generator
public import RhoFloor.Frontier.Track74Parameters

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

structure Top (n d M : ℕ) where
  outer : Cube M → F
  inner : Fin M → Table n
  valid : ∀ i, Layer (Cube n) d (inner i)

variable {n d M : ℕ}

def Top.eval (C : Top n d M) := composite C.outer C.inner

def indicator (P : Fin M → Table n) (y : Cube M) (x : Cube n) :=
  ∏ i, (1 + y i + P i x)

theorem indicator_spec (P : Fin M → Table n) (y : Cube M) (x : Cube n) :
    indicator P y x = if y = (fun i => P i x) then 1 else 0 := by
  split
  next h => subst y; exact prod_eq_one fun _ _ => cancel _ _
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i)
      ((show ∀ a b : F, a ≠ b → 1+a+b = 0 by decide) _ _ hi)

theorem indicator_degree (C : Top n d M) (y : Cube M) :
    Deg (M * 2^d) (indicator C.inner y) := by
  have h (s : Finset (Fin M)) :
      Deg (s.card * 2^d) (fun x => ∏ i ∈ s, (1 + y i + C.inner i x)) := by
    induction s using Finset.induction_on with
    | empty => simp only [prod_empty]; exact .const _ _
    | @insert i s hi ih =>
      simp only [prod_insert hi,card_insert_of_notMem hi,Nat.add_mul,Nat.one_mul]
      rw [Nat.add_comm]
      exact ((Deg.const (1+y i) _).add (C.valid i).degree).mul ih
  have hu := h univ
  rw [card_univ,Fintype.card_fin] at hu
  exact hu

/-- Even an unrestricted M-bit truth table has degree at most M. -/
theorem top_degree (C : Top n d M) : Deg (M * 2^d) C.eval := by
  have he : C.eval = fun x => ∑ y, C.outer y * indicator C.inner y x := by
    funext x; simp [indicator_spec,mul_ite, Top.eval,composite]
  rw [he]
  refine Deg.sum univ (fun y x => C.outer y * indicator C.inner y x) ?_
  intro y _
  simpa only [zero_add] using (Deg.const (C.outer y) 0 (V := Cube n)).mul
    (indicator_degree C y)

def conjunction : Language := fun _ => mon univ

theorem conjunction_hard (h : M * 2^d < n) (C : Top n d M) : C.eval ≠ conjunction n := by
  intro he
  have hd := top_degree C
  rw [he] at hd
  have := (mon_exact _).2 _ hd
  simp at this; omega

def widthOne (n : ℕ) := 8*n / 25
def scale (d : ℕ) := 2^d * 2^(2^d)
def widthDeep (d n : ℕ) := n / (4 * scale d)

theorem one_saving (n : ℕ) : 25 * (3 * widthOne n) ≤ 24*n := by unfold widthOne; omega

theorem deep_saving (d n : ℕ) : 4 * (3 * widthDeep d n * scale d) ≤ 3*n := by
  have h := Nat.div_mul_le_self n (4 * scale d)
  unfold widthDeep
  linarith

def Unlimited (d : ℕ) (W : ℕ → ℕ) : Set Language :=
  {L | ∃ N, ∀ n ≥ N, ∃ C : Top n d (W n), C.eval = L n}

def PolynomialMC (d : ℕ) (W : ℕ → ℕ) : Set Language :=
  {L | ∃ c N : ℕ, ∀ n ≥ N, ∃ C : Top n d (W n),
    C.eval = L n ∧ ∀ i, MC ((n+1)^c) (C.inner i)}

theorem polynomial_sub (d : ℕ) (W : ℕ → ℕ) : PolynomialMC d W ⊆ Unlimited d W := by
  rintro L ⟨_,N,h⟩
  exact ⟨N,fun n hn => (h n hn).imp fun _ he => he.1⟩

theorem direct_separation (d : ℕ) :
    conjunction ∉ Unlimited 1 widthOne ∧ conjunction ∉ PolynomialMC d (widthDeep d) := by
  constructor
  · rintro ⟨N,h⟩
    obtain ⟨C,hC⟩ := h (N+1) (by omega)
    exact conjunction_hard (by unfold widthOne; rw [pow_one]; omega) C hC
  · intro he
    obtain ⟨N,h⟩ := polynomial_sub _ _ he
    obtain ⟨C,hC⟩ := h (N+1) (by omega)
    apply conjunction_hard _ C hC
    have ht : 2^d ≤ scale d := Nat.le_mul_of_pos_right _ (by positivity)
    have := Nat.mul_le_mul_left (widthDeep d (N+1)) ht
    have := deep_saving d (N+1)
    rw [mul_assoc 3] at this
    omega

theorem singleton_sparse (p : Table n) :
    ({p} : Finset (Table n)).card * 2^n < Fintype.card (Table n) := by
  rw [card_singleton,one_mul]
  unfold Table
  rw [Fintype.card_fun,cube_size,ZMod.card]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_two_pow_self)

end RhoFloor.Track74
