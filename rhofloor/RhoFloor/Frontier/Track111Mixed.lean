module
public import RhoFloor.Frontier.Track111Merger

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- Local flow after trimming. Raw sources receive one virtual mark.
An unmarked wire has unit credit. A marked wire carries the accumulated
side cost of its path until the mark stops. -/
def forward (j f : ℕ) := if j = 1 ∧ f = 1 then 1 else 0
def merger (j : ℕ) := if 2 ≤ j then 1 else 0
def merged (j : ℕ) := if 2 ≤ j then j else 0
def sideCost (j u c : ℕ) := if 2 ≤ j then u+c else 0
def credit (j f u c : ℕ) := if j = 1 ∧ f = 1 then u+c else 0
def terminal (f : ℕ) := if f = 0 then 1 else 0

theorem fanout_excess (f : ℕ) (fork : 2 ≤ f) : f ≤ 2*(f-1) := by omega

theorem local_marks (j f : ℕ) :
    j ≤ forward j f + (f-1) + terminal f + merged j := by
  unfold forward terminal merged
  split_ifs <;> omega

theorem local_wires (j f u c : ℕ) (arity : 1 ≤ j+u) :
    f + credit j f u c + sideCost j u c ≤
      forward j f + u + c + 2*(f-1) + merger j := by
  unfold forward credit sideCost merger
  split_ifs <;> omega

theorem excess_identity {n gates ordinary oracle s pins wires r : ℕ}
    (kinds : gates = ordinary + oracle) (arity : wires + pins = ordinary + s)
    (excess : r + n + gates = pins + wires + 1) : r+oracle+n = s+1 := by omega

theorem marked_account {V : Type} [Fintype V] (j f : V → ℕ) {n : ℕ}
    (mark : ∑ i, j i = n + ∑ i, forward (j i) (f i))
    (sink : ∑ i, terminal (f i) = 1) :
    n ≤ (∑ i, (f i-1)) + 1 + ∑ i, merged (j i) := by
  have h := sum_le_sum (s := univ) fun i _ => local_marks (j i) (f i)
  simp only [sum_add_distrib,sink,mark] at h
  omega

theorem shared_account {V : Type} [Fintype V] (j f u c : V → ℕ) {pins : ℕ}
    (live : ∀ i, 1 ≤ j i+u i)
    (flow : (∑ i, forward (j i) (f i)) + ∑ i, u i = pins + ∑ i, f i)
    (carry : ∑ i, c i = ∑ i, credit (j i) (f i) (u i) (c i)) :
    ∑ i, sideCost (j i) (u i) (c i) ≤ 2*(pins+∑ i, (f i-1)) + ∑ i, merger (j i) := by
  have h := sum_le_sum (s := univ) fun i _ => local_wires _ (f i) _ (c i) (live i)
  simp only [sum_add_distrib,← mul_sum,flow,carry] at h
  omega

theorem local_merger {j o : ℕ}
    (ordinary : 2 ≤ j → o = 0 → ∃ op : Fin 16, realizes op 8 ∧ realizes op 6) :
    merger j ≤ o := by
  unfold merger
  split
  · rename_i h
    by_contra! bad
    obtain ⟨op,p⟩ := ordinary h (by omega)
    exact binary_orbit op p
  omega

theorem merger_bill {j u c h k : ℕ} (low : 2 ≤ h) (large : 5*k ≤ 2^h)
    (cap : 2 ≤ j → j < k)
    (info : 2 ≤ j → 2^(2^(min j h)) ≤ 2^(u+c+(j-h)+1)+2) :
    4*merged j ≤ 5*merger j + sideCost j u c := by
  unfold merged merger sideCost
  split
  · rename_i a
    have p := (price_marks low large a (cap a) (info a)).2.2
    omega
  omega

theorem mixed_arithmetic {n s g r J m B : ℕ}
    (wire : r+g+n = s+1) (marks : n ≤ r+1+J)
    (kinds : m ≤ g) (price : 4*J ≤ 5*m+B) (sides : B ≤ 2*r+m) :
    5*n ≤ 3*s+5 := by omega

/-- A topological flow certificate uses only local incidences, the single
sink and the two restriction tests. No lower bound on r, m, or side
spending is an input. The arity ledger counts raw virtual marks too. -/
theorem mixed_lower_bound {V : Type} [Fintype V] (j f u c o : V → ℕ)
    {n s pins h k : ℕ}
    (live : ∀ i, 1 ≤ j i + u i)
    (sink : ∑ i, terminal (f i) = 1)
    (mark : ∑ i, j i = n + ∑ i, forward (j i) (f i))
    (wire : (∑ i, j i) + (∑ i, u i) = n + pins + ∑ i, f i)
    (charge : (∑ i, j i) + (∑ i, u i) + (∑ i, o i) = Fintype.card V + s)
    (carry : ∑ i, c i = ∑ i, credit (j i) (f i) (u i) (c i))
    (low : 2 ≤ h) (large : 5*k ≤ 2^h)
    (ordinary : ∀ i, 2 ≤ j i → o i = 0 → ∃ op : Fin 16, realizes op 8 ∧ realizes op 6)
    (cap : ∀ i, 2 ≤ j i → k ≤ j i → False)
    (test : ∀ i, 2 ≤ j i → 2^(2^(min (j i) h)) ≤ 2^(u i+c i+(j i-h)+1)+2) :
    3*s ≥ 5*n-5 := by
  have a := marked_account j f mark sink
  have b := shared_account j f u c (pins := pins) live (by omega) carry
  have d := sum_le_sum (s := univ) fun i _ => local_merger (ordinary i)
  have e := sum_le_sum (s := univ) fun i _ =>
    merger_bill low large (fun hj => lt_of_not_ge (cap i hj)) (test i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at e
  have id := sum_congr (s₁ := univ) (s₂ := univ) rfl fun i _ =>
    show f i-1+1 = f i+terminal (f i) by unfold terminal; split <;> omega
  rw [sum_add_distrib,sum_add_distrib,sink,sum_const,card_univ,smul_eq_mul,mul_one] at id
  have eq : (pins+∑ i, (f i-1)) + (∑ i, o i) + n = s+1 := by omega
  have := mixed_arithmetic eq (by exact a.trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.le_add_left _ pins) 1) _)) d e b
  omega

theorem above_budget {n s : ℕ} (large : 2*n < s) : 3*s ≥ 5*n-5 := by omega

theorem sharp_ledger (m : ℕ) :
    let n := 3*m+1
    let s := 5*m
    n ≤ 2*m+1+m ∧ 3*s = 5*n-5 ∧ 4*(2*m) = 5*m+3*m ∧
      m+m+n = s+1 ∧ 3*m = 2*m+m := by
  dsimp
  omega

end RhoFloor.Track111
