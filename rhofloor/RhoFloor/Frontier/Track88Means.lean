module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open scoped BigOperators
variable {L : ℕ} {R : Type} [Fintype R]

def means (u v w z : R → F) : Fin 8 → ℝ := fun i =>
  match i.val with
  | 0 => 𝔼 r, val (u r)
  | 1 => 𝔼 r, val (v r)
  | 2 => 𝔼 r, val (z r)
  | 3 => 𝔼 r, val (w r)
  | 4 => 𝔼 r, val (u r + v r)
  | 5 => 𝔼 r, val (u r + z r)
  | 6 => 𝔼 r, val (v r + z r)
  | _ => 𝔼 r, val (z r + w r)

def readCost (s : Fin 8 → ℝ) := linearCost (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)

theorem eight_means (u v w z : R → F) (s : Fin 8 → ℝ) (η : ℝ)
    (hs : ∀ i, |s i-means u v w z i| ≤ η) :
    |readCost s - 𝔼 r, penalty (u r) (v r) (w r) (z r)| ≤ 6*η := by
  rw [penalty_mean]
  exact perturbation (hs 0) (hs 1) (hs 2) (hs 3) (hs 4) (hs 5) (hs 6) (hs 7)

theorem pair_verifier {P : Type} (hL : 0 < L) (yes : Prop)
    (u v w z : P → Fin L → R → F)
    (complete : yes → ∃ p, (∀ j r, u p j r * v p j r * w p j r = 0) ∧
      z p = fun j r => u p j r * v p j r)
    (reject : P → R → F)
    (localGap : ∀ p r, reject p r = 1 → ∃ j, u p j r * v p j r * w p j r = 1)
    (no : ¬yes → ∀ p, 1/2 ≤ 𝔼 r, val (reject p r))
    (s : P → Fin L → Fin 8 → ℝ)
    (accuracy : ∀ p j i, |s p j i - means (u p j) (v p j) (w p j) (z p j) i| ≤ 1/(48*L)) :
    Fintype.card (Fin L × Fin 8) = 8*L ∧ (yes ↔ ∃ p, ∑ j, readCost (s p j) < 1/4) := by
  refine ⟨by simp [mul_comm],simulation hL yes u v w z complete reject localGap no
    (fun p j => readCost (s p j)) ?_⟩
  exact fun p j => eight_means _ _ _ _ _ _ (accuracy p j)

theorem direct_error (hL : 0 < L) (s a : Fin L → ℝ) (h : ∀ j, |s j-a j| ≤ 1/(8*L)) :
    |∑ j, s j - ∑ j, a j| ≤ 1/8 := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (s := univ) (fun j _ => h j)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem clock_padding (m N a b cost calls : ℕ) (hm : 0 < m) (hp : m ≤ N)
    (pad : 2^(N-m) ≤ m^a) (poly : calls ≤ m^b)
    (fast : cost*N^(a+b+2) ≤ 2^N) :
    cost*calls*m^2 ≤ 2^m := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < m^a)
  calc
    _ ≤ cost*m^b*m^2*m^a := by gcongr
    _ = cost*m^(a+b+2) := by rw [pow_add,pow_add]; ring
    _ ≤ cost*N^(a+b+2) := by gcongr
    _ ≤ 2^N := fast
    _ = 2^m*2^(N-m) := by rw [← pow_add,Nat.add_sub_of_le hp]
    _ ≤ _ := by gcongr

end RhoFloor.Track88
