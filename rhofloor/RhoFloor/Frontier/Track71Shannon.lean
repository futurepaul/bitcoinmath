module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace RhoFloor.Track71
open Finset
noncomputable section

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B]
variable {k l : ℕ}

def fiber {U V : Type} [Fintype U] [DecidableEq V] (f : U → V) (v : V) :=
  univ.filter fun i => f i = v

theorem fiber_total {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]
    (f : U → V) (r : ℝ) : ∑ v, (#(fiber f v) : ℝ) * r = Fintype.card U * r := by
  rw [← sum_mul,← Nat.cast_sum]
  simp [fiber,sum_card_fiberwise_eq_card_filter]

/-- A Shannon projection for the ordered broadcasts. Condition throughout
on all of A. For each b, hide just the independent sources at b as well
as conditioning on every other source. Other senders then have zero
conditional entropy given the past. This avoids assuming transcript recovery. -/
structure BroadcastEntropy (p : Fin l → B × B) (R total : ℝ) where
  steps : ℕ
  sender : ℕ → Option B
  entropy : ℕ → ℝ
  hidden : B → ℕ → ℝ
  chain : ∑ t ∈ range steps, entropy t = total
  conditioning : ∀ t < steps, ∀ b, hidden b t ≤ entropy t
  nonneg : ∀ t < steps, 0 ≤ entropy t
  causal : ∀ t < steps, ∀ b, sender t ≠ some b → hidden b t = 0
  /-- Each sink knows its source data under this conditioning. Chain rule
  and zero-error decoding give the entropy of all data originating at b. -/
  decode : ∀ b, (∀ i, (p i).1 = b → (p i).2 ≠ b) →
    ∑ t ∈ range steps, hidden b t = (#(fiber (fun i => (p i).1) b) : ℝ) * R

theorem broadcast_lower {p : Fin l → B × B} {R total : ℝ}
    (h : BroadcastEntropy p R total) (sep : ∀ i, (p i).1 ≠ (p i).2) :
    l * R ≤ total := by
  have hs (b : B) := h.decode b (fun i hi => by rw [← hi]; exact (sep i).symm)
  calc
    _ = ∑ b, ∑ t ∈ range h.steps, h.hidden b t := by
      simp_rw [hs,fiber_total,Fintype.card_fin]
    _ = ∑ t ∈ range h.steps, ∑ b, h.hidden b t := sum_comm
    _ ≤ ∑ t ∈ range h.steps, h.entropy t := by
      refine sum_le_sum fun t ht => ?_
      have he := mem_range.mp ht
      cases e : h.sender t with
      | none =>
        rw [sum_eq_zero fun b _ => h.causal t he b (by simp [e])]
        exact h.nonneg t he
      | some b =>
        rw [sum_eq_single_of_mem b (mem_univ _) fun c _ hc =>
          h.causal t he c (by simp [e,Ne.symm hc])]
        exact h.conditioning t he b
    _ = total := h.chain

/-- H(view on edges | own sources except the hidden indices). Incoming
entropies bound this joint conditional entropy whenever all locally
originating sources are known, since the replies can then be replayed. -/
structure DirectionalEntropy (atVertex : E → A) (p : Fin k → A × A)
    (q : Fin l → B × B) (R : ℝ) where
  incoming : E → ℝ
  view : Finset E → Finset (Fin k) → ℝ
  causal : ∀ a hidden, (∀ i ∈ hidden, (p i).1 ≠ a) →
    view (fiber atVertex a) hidden ≤ ∑ e ∈ fiber atVertex a, incoming e
  decode : ∀ a, (∀ i, (p i).2 = a → (p i).1 ≠ a) →
    let sinks := fiber (fun i => (p i).2) a
    view (fiber atVertex a) sinks = #sinks * R + view (fiber atVertex a) ∅
  subadd : view univ ∅ ≤ ∑ a, view (fiber atVertex a) ∅
  broadcast : BroadcastEntropy q R (view univ ∅)

theorem directional_lower {a : E → A} {p : Fin k → A × A} {q : Fin l → B × B} {R : ℝ}
    (h : DirectionalEntropy a p q R)
    (hp : ∀ i, (p i).1 ≠ (p i).2) (hq : ∀ i, (q i).1 ≠ (q i).2) :
    (k + (l : ℝ)) * R ≤ ∑ e, h.incoming e := by
  have bound (v : A) : (#(fiber (fun i => (p i).2) v) : ℝ) * R + h.view (fiber a v) ∅ ≤
      ∑ e ∈ fiber a v, h.incoming e := by
    have sep : ∀ i, (p i).2 = v → (p i).1 ≠ v := fun i hi => hi ▸ hp i
    rw [← h.decode v sep]
    exact h.causal _ _ fun i hi => sep i (mem_filter.mp hi).2
  have hc := sum_le_sum (s := univ) fun v _ => bound v
  rw [sum_add_distrib,fiber_total,Fintype.card_fin] at hc
  unfold fiber at hc
  rw [sum_fiberwise] at hc
  rw [add_mul]
  exact (add_le_add le_rfl ((broadcast_lower h.broadcast hq).trans h.subadd)).trans hc

/-- Variables and Shannon constraints only. No comparison with routing
is a field of the code. Both orientations share each physical capacity. -/
structure BipartiteIntraPartCode (A B E : Type) [Fintype A] [Fintype B] [Fintype E]
    [DecidableEq A] [DecidableEq B] {kA kB : ℕ}
    (a : E → A) (b : E → B) (p : Fin kA → A × A) (q : Fin kB → B × B)
    (cap : E → ℝ) (R : ℝ) where
  sepA : ∀ i, (p i).1 ≠ (p i).2
  sepB : ∀ i, (q i).1 ≠ (q i).2
  toA : DirectionalEntropy a p q R
  toB : DirectionalEntropy b q p R
  capacity : ∀ e, toA.incoming e + toB.incoming e ≤ cap e

theorem bipartite_shannon {a : E → A} {b : E → B} {p : Fin k → A × A}
    {q : Fin l → B × B} {cap : E → ℝ} {R : ℝ}
    (C : BipartiteIntraPartCode A B E a b p q cap R) :
    2 * (k + (l : ℝ)) * R ≤ ∑ e, cap e := by
  have h := sum_le_sum (s := univ) fun e _ => C.capacity e
  rw [sum_add_distrib] at h
  linarith [directional_lower C.toA C.sepA C.sepB,directional_lower C.toB C.sepB C.sepA]

end
end RhoFloor.Track71
