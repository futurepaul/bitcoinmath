module

public import RhoFloor.Frontier.Track71Bipartite
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

namespace RhoFloor.Track71
open Finset

variable {m n e k l : ℕ}

/-- After conditioning on the local side, count the first transmissions of
the other side's independent blocks in source order. All their forwarded
copies have entropy zero given that history. -/
noncomputable def forwardedBroadcast (p : Fin l → Fin n × Fin n) {r : ℝ} (hr : 0 ≤ r) :
    BroadcastEntropy p r (l * r) where
  steps := l
  sender t := if ht : t < l then some (p ⟨t,ht⟩).1 else none
  entropy _ := r
  hidden b t := if (if ht : t < l then some (p ⟨t,ht⟩).1 else none) = some b then r else 0
  chain := by simp
  nonneg := fun _ _ => hr
  conditioning := by
    intro t ht b
    simp only [ht,↓reduceDIte]
    split
    · exact le_rfl
    · exact hr
  causal := by intro t ht b hn; simp only [hn,↓reduceIte]
  decode := by
    intro b _
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [Fin.isLt,↓reduceDIte,Fin.eta,Option.some.injEq]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl

namespace BiInstance

variable (T : BiInstance m n e k l)

def swapSides : BiInstance n m e l k where
  edge i := (T.edge i).swap
  left := T.right
  right := T.left

/-- One independent piece per demand and intermediate vertex.
Each piece contributes to the entropy of a set of edges at most once. -/
def visible (X : Finset (Fin e)) (i : Fin k) (v : Fin n) :=
  ∃ j ∈ X, (T.edge j).2 = v ∧
    ((T.edge j).1 = (T.left i).1 ∨ (T.edge j).1 = (T.left i).2)

instance (X : Finset (Fin e)) (i : Fin k) (v : Fin n) : Decidable (T.visible X i v) := by
  unfold visible
  infer_instance

variable (p : Fin k → Fin n → ℚ) (q : Fin l → Fin m → ℚ)

def incoming (j : Fin e) :=
  (∑ i, if (T.edge j).1 = (T.left i).2 then p i (T.edge j).2 else 0) +
  (∑ i, if (T.edge j).2 = (T.right i).1 then q i (T.edge j).1 else 0)

def pieceView (X : Finset (Fin e)) (hidden : Finset (Fin k)) :=
  (∑ i ∈ hidden, ∑ v, if T.visible X i v then p i v else 0) +
  (∑ i, ∑ v, if T.swapSides.visible X i v then q i v else 0)

def star (a : Fin m) := fiber (fun j => (T.edge j).1) a

def checkView (r : ℚ) : Prop :=
  (∀ a hidden, (∀ i ∈ hidden, (T.left i).1 ≠ a) →
    T.pieceView p q (T.star a) hidden ≤ ∑ j ∈ T.star a, T.incoming p q j) ∧
  (∀ a, let sinks := fiber (fun i => (T.left i).2) a
        T.pieceView p q (T.star a) sinks =
          #sinks * r + T.pieceView p q (T.star a) ∅) ∧
  T.pieceView p q univ ∅ = l * r ∧
  T.pieceView p q univ ∅ ≤ ∑ a, T.pieceView p q (T.star a) ∅

noncomputable def forwardedSide {r : ℚ} (hr : 0 ≤ r) (h : T.checkView p q r) :
    DirectionalEntropy (fun j => (T.edge j).1) T.left T.right (r : ℝ) where
  incoming j := T.incoming p q j
  view X hidden := T.pieceView p q X hidden
  causal := by
    intro a hidden hs
    rw [← Rat.cast_sum]
    exact_mod_cast h.1 a hidden hs
  decode := by
    intro a _
    exact_mod_cast h.2.1 a
  subadd := by rw [← Rat.cast_sum]; exact_mod_cast h.2.2.2
  broadcast := by
    rw [h.2.2.1]
    push_cast
    exact forwardedBroadcast _ (by exact_mod_cast hr)

def checkForwarding (r : ℚ) : Prop :=
  0 ≤ r ∧ (∀ i, (T.left i).1 ≠ (T.left i).2) ∧
  (∀ i, (T.right i).1 ≠ (T.right i).2) ∧
  T.checkView p q r ∧ T.swapSides.checkView q p r ∧
  (∀ j, T.incoming p q j + T.swapSides.incoming q p j ≤ 1)

theorem forwarding_code {r : ℚ} (h : T.checkForwarding p q r) : Nonempty (T.Code r) := by
  obtain ⟨hr,ha,hb,hp,hq,hc⟩ := h
  refine ⟨⟨ha,hb,T.forwardedSide p q hr hp,T.swapSides.forwardedSide q p hr hq,?_⟩⟩
  intro j
  change (T.incoming p q j : ℝ) + (T.swapSides.incoming q p j : ℝ) ≤ 1
  exact_mod_cast hc j

end BiInstance

def missingPieces (i v : Fin 3) : ℚ :=
  if i = 0 then (if v = 2 then 1/3 else 1/6) else (if v = 2 then 0 else 1/3)

section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1024

theorem k23_shannon_attains : Nonempty (k23.Code (3/4)) := by
  have h : k23.checkForwarding (fun _ _ => 1/4) (fun _ _ => 3/8) (3/4) := by
    unfold BiInstance.checkForwarding BiInstance.checkView
    decide +kernel
  convert k23.forwarding_code _ _ h using 1
  norm_num

theorem k33minus_shannon_attains : Nonempty (k33minus.Code (2/3)) := by
  have h : k33minus.checkForwarding missingPieces missingPieces (2/3) := by
    unfold BiInstance.checkForwarding BiInstance.checkView
    decide +kernel
  convert k33minus.forwarding_code _ _ h using 1
  norm_num

theorem k33_shannon_attains : Nonempty (k33.Code (3/4)) := by
  have h : k33.checkForwarding (fun _ _ => 1/4) (fun _ _ => 1/4) (3/4) := by
    unfold BiInstance.checkForwarding BiInstance.checkView
    decide +kernel
  convert k33.forwarding_code _ _ h using 1
  norm_num

end
end RhoFloor.Track71
