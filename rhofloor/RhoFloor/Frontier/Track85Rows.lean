module

public import RhoFloor.Frontier.Track85Partition

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Board
open Track76 Fintype

def color (k : ℕ) (colors : List ℕ) (i : ℕ) : Fin (k+1) :=
  Fin.ofNat (k+1) (colors[i]?.getD 0)

def valid (P : Board) (colors : List ℕ) (k : ℕ) (ms : List ℕ) (z cost : ℕ) : Bool :=
  let g := color k colors
  decide ((∀ j, P.fits g j (ms[j.val]?.getD 0) z) ∧
    card {e : P.Wire // P.between g e} = cost ∧ (∀ e : P.Wire, P.between g e → P.hasE z e))

def tally (h : ℕ → ℕ) (ms : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally h ms k + h (ms[k]?.getD 0)

private theorem tally_eq (h : ℕ → ℕ) (ms : List ℕ) (k : ℕ) :
    tally h ms k = ∑ j : Fin k, h (ms[j.val]?.getD 0) := by
  induction k with
  | zero => simp [tally]
  | succ k ih => rw [tally,ih,Fin.sum_univ_castSucc]; rfl

/-- A small interface for replaying integer combinations of rank inequalities.
Every rule comes from the same trace. -/
structure Rows (P : Board) (B M : ℕ) (h : ℕ → ℕ) : Prop where
  glue : ∀ cs k ms z c, P.valid cs k ms z c → tally h ms (k+1) ≤ h z + c*M
  combine : ∀ a b u i p q r,
    (P.entails (a ||| b) u p && P.entails a i q && P.entails b i r) →
    h u + h i ≤ h a + h b
  drop : ∀ a b p, P.entails a b p → h b ≤ h a
  count : ∀ a k, card {i : P.Item // P.hasD a i} = k → k*B ≤ h a
  cap : ∀ a k, (card {e : P.Wire // P.hasE a e} = k ∧ ∀ i : P.Item, P.hasD a i = false) →
    h a ≤ k*M

variable {P : Board} {B M : ℕ} {A : ℕ → Type} {F : Type} [Field F]
  [∀ v, AddCommGroup (A v)] [∀ v, Module F (A v)]

theorem rows (C : (P.ports B M).LinearND A F) : P.Rows B M (score C) where
  glue cs k ms z c ok := by
    rw [tally_eq]
    exact partition C (color k cs) (fun j => ms[j.val]?.getD 0) z c (of_decide_eq_true ok)
  combine := merge C
  drop := lower C
  count := independent C
  cap := supply C

theorem common {h : ℕ → ℕ} (R : P.Rows B M h)
    (a b u i k : ℕ) (p q r : List ℕ)
    (ok : (P.entails (a ||| b) u p && P.entails a i q && P.entails b i r) ∧
      card {j : P.Item // P.hasD i j} = k) :
    h u + k*B ≤ h a + h b :=
  (Nat.add_le_add_left (R.count i k ok.2) _).trans (R.combine a b u i p q r ok.1)

end RhoFloor.Track85.Board
