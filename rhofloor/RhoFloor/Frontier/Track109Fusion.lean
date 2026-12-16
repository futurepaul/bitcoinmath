module
public import RhoFloor.Frontier.Track109Scales

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Real
open scoped Classical

/-- A stage can depend on every earlier answer. The same limit defeats all
padded descriptions at every scheduled stage. -/
theorem advice_diagonal {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (bits cut rows : ℕ → ℕ) (ε : ℕ → ℝ)
    (large : ∀ n, 8*((bits n:ℝ)+1) < ε n*rows n)
    (mono : Monotone cut) (bound : ∀ n, n < cut n)
    (works : ∀ n, Fin (2^bits n) → (ℕ → Bool) → Prop)
    (locality : ∀ n a x y, (∀ i, i < cut n → x i = y i) → works n a x → works n a y)
    (q : ∀ n, (ℕ → Bool) → Ω n → ℝ)
    (hq : ∀ n x o, 0 ≤ q n x o) (unit : ∀ n x, ∑ o, q n x o = 1)
    (update : ∀ n, (ℕ → Bool) → Ω n → ℕ → Bool)
    (frozen : ∀ n x o i, i < cut n → update (n+1) x o i = x i)
    (tailBound : ∀ n x a, ∑ o, (if works n a (update n x o) then q n x o else 0) ≤
      2*exp (-(ε n*rows n)/8)) :
    ∃ A, ∀ n a, ¬works n a A := by
  have chooseStage (n) (x) : ∃ o, ∀ a, ¬works n a (update n x o) := by
    apply eliminate_advice (q n x) (hq n x) (unit n x)
      (fun a o => works n a (update n x o)) (tailBound n x)
    simpa using advice_exponent (ε n) (l := rows n) (bits := bits n) (large n)
  let pick := fun n x => Classical.choose (chooseStage n x)
  let step := fun n x => update n x (pick n x)
  let O := Nat.rec (motive := fun _ => ℕ → Bool) (step 0 (fun _ => false))
    (fun n x => step (n+1) x)
  have defeats (n) (a) : ¬works n a (O n) := by
    cases n with
    | zero => exact Classical.choose_spec (chooseStage 0 (fun _ => false)) a
    | succ n => exact Classical.choose_spec (chooseStage (n+1) (O n)) a
  exact single_oracle O cut mono bound (fun n i h => frozen n (O n) _ i h)
    (fun n A => ∀ a, ¬works n a A) (fun n x h a yes => defeats n a (locality n a x _ h yes))

theorem uniform_hiding {I : Type} [Fintype I] (seen : Finset I)
    (M D s : ℕ) (many : Fintype.card I = M) (tasks : #seen ≤ s) (pos : 0 < M)
    (r : I → ℝ) (unit : ∑ x, r x = D)
    (flat : ∀ x y, r x = r y) :
    ∑ x ∈ seen, r x ≤ s*D/(M:ℝ) := by
  have lb (x) : (M:ℝ)*r x = D := by
    rw [← unit]
    have eq := sum_congr (s₁ := univ) rfl (g := fun _ => r x) (fun i _ => flat i x)
    simpa [many] using eq.symm
  rw [le_div_iff₀ (by positivity),mul_comm, mul_sum]
  simp only [lb,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast tasks) (by positivity)

end RhoFloor.Track109
