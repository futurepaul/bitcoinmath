module

public import RhoFloor.Frontier.Track77Reach
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section
namespace RhoFloor.Track77

variable {V Alphabet State : Type} {k T f lanes : ℕ}

/-- A trace semantics for deterministic protocols. A is adjacency after
deletion. For extra latitude every vertex can read the entire cut
transcript. Outside the cut, information still moves one hop per round. -/
structure Protocol (A : V → V → Prop) (X Y : Fin k → V)
    (Alphabet State : Type) (T f lanes : ℕ) where
  state : (Fin k → Alphabet) → ℕ → V → State
  trace : (Fin k → Alphabet) → Fin T → Fin f → Fin lanes → Alphabet
  initial : ∀ x y v, (∀ i, X i ≠ v) → state x 0 v = state y 0 v
  update : ∀ x y t v, t < T → trace x = trace y → state x t v = state y t v →
    (∀ u, A u v → state x t u = state y t u) → state x (t+1) v = state y (t+1) v
  recover : ∀ x y i, state x T (Y i) = state y T (Y i) → x i = y i

variable {A : V → V → Prop} {X Y : Fin k → V}

theorem cone_induction (P : Protocol A X Y Alphabet State T f lanes)
    (x y : Fin k → Alphabet) (h : P.trace x = P.trace y)
    (t : ℕ) (ht : t ≤ T) (v : V) (far : ¬ Reach A (fun u => ∃ i, X i = u) t v) :
    P.state x t v = P.state y t v := by
  induction t generalizing v with
  | zero => exact P.initial x y v (fun i hi => far ⟨i,hi⟩)
  | succ t ih =>
    apply P.update x y t v ht h (ih (by omega) v (fun hv => far (Or.inl hv)))
    exact fun u hu => ih (by omega) u (fun hx => far (Or.inr ⟨u,hx,hu⟩))

theorem trace_injective (P : Protocol A X Y Alphabet State T f lanes)
    (far : ∀ i, ¬ Reach A (fun u => ∃ i, X i = u) T (Y i)) : Function.Injective P.trace := by
  intro x y h
  funext i
  exact P.recover x y i (cone_induction P x y h T le_rfl _ (far i))

theorem light_cone [Fintype Alphabet] (size : 1 < Fintype.card Alphabet)
    (P : Protocol A X Y Alphabet State T f lanes)
    (far : ∀ i, ¬ Reach A (fun u => ∃ i, X i = u) T (Y i)) : k ≤ lanes*f*T := by
  have hc := Fintype.card_le_of_injective P.trace (trace_injective P far)
  simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul] at hc
  exact (Nat.pow_le_pow_iff_right size).mp hc

theorem shift_impossible [Fintype Alphabet] [NeZero k] (size : 1 < Fintype.card Alphabet)
    (P : ∀ r : Fin k, Protocol A X (fun i => Y (i+r)) Alphabet State T f 2)
    (far : ∀ i, ¬ Reach A (fun u => ∃ i, X i = u) T (Y i)) :
    k ≤ 2*f*T ∧ ¬24*f*T < k := by
  have h := light_cone size (P 0) (fun i => far (i+0))
  rw [mul_assoc] at h
  rw [mul_assoc,mul_assoc 24]
  omega

end RhoFloor.Track77
