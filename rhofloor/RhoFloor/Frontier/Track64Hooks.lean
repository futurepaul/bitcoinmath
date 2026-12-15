module

public import RhoFloor.Frontier.Track64WeightedFermat

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

variable {n d k : ℕ}

/-- Newton recurrence for elementary (σ = -1) and complete (σ = 1)
symmetric functions. The last summand uses the degree-zero value 1. -/
def newton (n : ℕ) (σ : ℂ) : ℕ → Vec n → ℂ
  | 0 => 1
  | k+1 => ((k:ℂ)+1)⁻¹ •
      (σ^k • fermat (k+1) + ∑ i : Fin k,
        σ^i.val • (fermat (i.val+1) * newton n σ (k-i.val)))

def elemSymForm (d n : ℕ) := newton n (-1) d
def compHomSymForm (d n : ℕ) := newton n 1 d

/-- Expansion of the hook Jacobi–Trudi determinant along its first row. -/
def hookSchurForm (d k n : ℕ) : Vec n → ℂ :=
  (-1:ℂ)^k • compHomSymForm d n + ∑ i : Fin k,
    (-1:ℂ)^i.val • (compHomSymForm (d-k+i.val) n * elemSymForm (k-i.val) n)

private theorem composite_sum {I : Type} [Fintype I] (hd : 0 < d)
    (g : I → Vec n → ℂ) (h : ∀ i, Power n d 0 (g i)) :
    Power n d 0 (∑ i, g i) := by
  classical
  generalize (univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Power.zero d hd
  | @insert a S ha ih =>
    rw [sum_insert ha]
    simpa using (h a).add ih

private theorem newton_power (σ : ℂ) (hd : 0 < d) :
    Power n d ((d:ℂ)⁻¹ * σ^(d-1)) (newton n σ d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero => omega
    | succ k =>
      rw [newton,Nat.cast_succ,Nat.add_sub_cancel]
      apply Power.scale
      have h0 : Power n (k+1) (σ^k) (σ^k • fermat (k+1)) := by
        simpa using (Power.atom (n := n) (k+1) hd).scale (σ^k)
      have h1 : Power n (k+1) 0 (∑ i : Fin k,
          σ^i.val • (fermat (i.val+1) * newton n σ (k-i.val))) := by
        apply composite_sum hd
        intro i
        have h := ((Power.atom (i.val+1) (by omega)).mul
          (ih (k-i.val) (by omega) (by omega))).scale (σ^i.val)
        rwa [mul_zero,show i.val+1+(k-i.val) = k+1 by omega] at h
      simpa using h0.add h1

theorem elementary_power (hd : 0 < d) :
    Power n d ((d:ℂ)⁻¹ * (-1)^(d-1)) (elemSymForm d n) := newton_power _ hd

theorem complete_power (hd : 0 < d) :
    Power n d (d:ℂ)⁻¹ (compHomSymForm d n) := by
  simpa [compHomSymForm] using newton_power (n := n) 1 hd

theorem hook_power (hk : k < d) :
    Power n d ((-1:ℂ)^k * (d:ℂ)⁻¹) (hookSchurForm d k n) := by
  have h1 : Power n d 0 (∑ i : Fin k, (-1:ℂ)^i.val •
      (compHomSymForm (d-k+i.val) n * elemSymForm (k-i.val) n)) := by
    apply composite_sum (by omega)
    intro i
    have h := ((complete_power (n := n) (by omega : 0 < d-k+i.val)).mul
      (elementary_power (by omega : 0 < k-i.val))).scale ((-1:ℂ)^i.val)
    rwa [mul_zero,show d-k+i.val+(k-i.val) = d by omega] at h
  simpa [hookSchurForm] using
    ((complete_power (by omega : 0 < d)).scale ((-1:ℂ)^k)).add h1

theorem complex_elemSym_border_dc_ge_threeFifths (d n : ℕ) (hd : 3 ≤ d) (hn : 2*d-1 ≤ n) :
    (((3*n+4)/5-(d-2) : ℕ) : ℕ∞) ≤ borderDC ℂ (elemSymForm d n) :=
  complex_symmetric_border_dc_ge_threeFifths hd hn (elementary_power (by omega))
    (by simp [show d ≠ 0 by omega])

theorem complex_compHomSym_border_dc_ge_threeFifths (d n : ℕ) (hd : 3 ≤ d) (hn : 2*d-1 ≤ n) :
    (((3*n+4)/5-(d-2) : ℕ) : ℕ∞) ≤ borderDC ℂ (compHomSymForm d n) :=
  complex_symmetric_border_dc_ge_threeFifths hd hn (complete_power (by omega))
    (by simp [show d ≠ 0 by omega])

theorem complex_hookSchur_border_dc_ge_threeFifths (d k n : ℕ) (hd : 3 ≤ d) (hk : k < d)
    (hn : 2*d-1 ≤ n) :
    (((3*n+4)/5-(d-2) : ℕ) : ℕ∞) ≤ borderDC ℂ (hookSchurForm d k n) :=
  complex_symmetric_border_dc_ge_threeFifths hd hn (hook_power hk) (by simp [show d ≠ 0 by omega])

end
end RhoFloor.Track64
