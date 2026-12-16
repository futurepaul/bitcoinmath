module
public import RhoFloor.Frontier.Track116Tails
public import Mathlib.Data.Sym.Card

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

def reachable (l i : ℕ) := Fintype.card (Sym (Row l) i)

theorem histogram_size (l i : ℕ) :
    reachable l i = (i+2^l-1).choose (2^l-1) := by
  unfold reachable
  rw [Sym.card_sym_eq_choose]
  simp only [Row,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [add_comm (2^l)]
  exact Nat.choose_symm_of_eq_add (by have : 0 < 2^l := (by positivity); omega)

theorem masks {l : ℕ} (part : Finset (Fin l)) (w : Row l) :
    ∃ a b : Row l, (∀ i ∉ part, a i = false) ∧ (∀ i ∈ part, b i = false) ∧
      ∀ i, (a i || b i) = w i := by
  exact ⟨fun i => decide (i ∈ part) && w i,fun i => decide (i ∉ part) && w i,
    by simp_all,by simp_all,fun i => by by_cases h : i ∈ part <;> simp [h]⟩

theorem all_histograms {l i : ℕ} (bank : Multiset (Row l))
    (attain : Finset (Multiset (Row l)))
    (write : ∀ xs : List (Row l), xs.length = i → bank + ↑xs ∈ attain) :
    reachable l i ≤ #attain := by
  let f := fun s : Sym (Row l) i => bank + (s : Multiset (Row l))
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (add_left_cancel e)
  have sub : univ.image f ⊆ attain := by
    intro v hv
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    simpa [f] using write s.val.toList (by simp)
  simpa [card_image_of_injective _ inj,reachable] using card_le_card sub

theorem choose_floor (n k a : ℕ) (fit : a*k ≤ n) : a^k ≤ n.choose k := by
  by_cases zero : a = 0
  · subst a; cases k <;> simp
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
      have : 0 < a*(k+1) := by positivity
      omega)
    rw [Nat.mul_succ] at fit
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [← Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm (m+1)]
    exact Nat.mul_le_mul (ih _ (by omega)) (by rw [Nat.mul_succ]; omega)

theorem linear_frontier (s N l C : ℕ) (budget : s ≤ 5*N) (few : 2^l ≤ C*N) :
    reachable l s ≤ 2^((5+C)*N) := by
  rw [histogram_size]
  exact (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide)
    (by rw [add_mul]; omega))

theorem power_frontier (s N l C q : ℕ) (budget : s+2^l ≤ 2^q) (few : q*2^l ≤ C*N) :
    reachable l s ≤ 2^(C*N) := by
  rw [histogram_size]
  apply (Nat.choose_le_pow ..).trans
  apply (Nat.pow_le_pow_left ((Nat.sub_le _ 1).trans budget) _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left q (Nat.sub_le ..)).trans few)

theorem many_states (t l q : ℕ) (large : 2^q*t ≤ t+2^l-1) :
    2^(q*t) ≤ reachable l t := by
  have : 0 < 2^l := by positivity
  rw [histogram_size,pow_mul,Nat.choose_symm_of_eq_add (show t+2^l-1 = (2^l-1)+t by omega)]
  exact choose_floor _ _ _ large

theorem power_states (t l q : ℕ) (large : 2^q*(2^l-1) ≤ t+2^l-1) :
    2^(q*(2^l-1)) ≤ reachable l t := by
  rw [histogram_size,pow_mul]
  exact choose_floor _ _ _ large

theorem hist_transition {W : Type} [Fintype W] [DecidableEq W] (op : Fin 16 → W → W → W)
    (z target : W) (extraOut : ℕ) (es : List ℕ) (p : List W) :
    rawFold op z target extraOut es p = histFold op z target extraOut es (hist p) :=
  histogram_dp ..

end RhoFloor.Track116
