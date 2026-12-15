module

public import RhoFloor.Frontier.Track94Sampling
public import RhoFloor.Frontier.Track94Chain
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Equiv
variable {Ω I : Type} [Fintype Ω] [Fintype I]

/-- Even a bound on the sum of the three bad counts suffices. -/
theorem simultaneous_escape (p : Ω → ℚ) (bad : Fin 3 → I → Ω → ℚ)
    (nn : ∀ x, 0 ≤ p x) (norm : ∑ x, p x = 1) (pos : ∀ j i x, 0 ≤ bad j i x)
    {η ε L : ℚ} (_hL : 0 < L) (hm : 0 < Fintype.card I)
    (marginal : ∀ j i, ∑ x, p x * bad j i x ≤ η+L*ε)
    (gap : 3*(η+L*ε) < 1/L) :
    ∃ x, 0 < p x ∧ ∀ j, ∑ i, bad j i x ≤ Fintype.card I/L := by
  let Z (x : Ω) := ∑ j, ∑ i, bad j i x
  have hi : ∑ x, p x * Z x < Fintype.card I/L := by
    simp only [Z,mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : Fin 3, ∑ _i : I, (η+L*ε) := by
        apply sum_le_sum
        intro j _
        rw [sum_comm]
        exact sum_le_sum fun i _ => marginal j i
      _ < _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [div_eq_mul_one_div]
        linarith [mul_lt_mul_of_pos_left gap (by positivity : (0:ℚ) < Fintype.card I)]
  by_contra! h
  have lo (x) : p x*(Fintype.card I/L) ≤ p x * Z x := by
    rcases (nn x).eq_or_lt with e|e
    · rw [← e,zero_mul,zero_mul]
    obtain ⟨j,hj⟩ := h x e
    apply mul_le_mul_of_nonneg_left _ e.le
    exact hj.le.trans (single_le_sum (f := fun j => ∑ i, bad j i x)
      (fun j _ => sum_nonneg fun i _ => pos j i x) (mem_univ j))
  have := sum_le_sum (s := univ) fun x _ => lo x
  rw [← sum_mul,norm,one_mul] at this
  exact (not_le.mpr hi) this

theorem grade_sum (grade cod flag : I → ℚ) {D a L : ℚ}
    (localBound : ∀ i, grade i ≤ cod i/2+3*a+L*flag i)
    (tel : ∑ i, cod i = Fintype.card I*L-D)
    (rare : L*(∑ i, flag i) ≤ Fintype.card I) :
    ∑ i, grade i ≤ (Fintype.card I*L-D)/2+3*a*Fintype.card I+Fintype.card I := by
  have h := sum_le_sum (s := univ) fun i _ => localBound i
  simp only [div_eq_mul_inv,sum_add_distrib,← sum_mul,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul,tel] at h
  linarith

theorem actual_uniform_bound {n : ℕ} (F : Perm (Cube n)) (δ : ℚ)
    (price : 2*n+⌊(2/3-12*δ)*n⌋₊-n/3-2 ≤ Tclean F) :
    (7/3-12*δ)*n-3 ≤ Tclean F := by
  let k := ⌊(2/3-12*δ)*n⌋₊
  have h : 2*n+k ≤ Tclean F+n/3+2 := by unfold k; omega
  have d : (↑(n/3:ℕ):ℚ) ≤ n/3 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 3
  have p : 2*(n:ℚ)+k ≤ Tclean F+↑(n/3:ℕ)+2 := by exact_mod_cast h
  have l : (2/3-12*δ)*n < (k:ℚ)+1 := Nat.lt_floor_add_one _
  linarith

theorem center_escape {C G τ N p δ a m n L t D k e f : ℚ}
    (parts : n = f+m) (grade : G ≤ e+f*L/2+(m*L-D)/2+3*a*m+m)
    (rank : n*L-k-1-f*a ≤ D) (budget : k ≤ p*N)
    (scale : a*n ≤ δ*N) (fa : 0 ≤ f*a) (slack : e+m+1/2 < 2*δ*N)
    (cost : (n-m/L)*(L-t) ≤ C) (low : τ*N < (n-m/L)*(L-t))
    (hp : p = 2/3-12*δ) :
    τ*N < C ∧ G < (1/3-δ)*N := by
  have h := (grade_budget parts grade rank budget scale fa slack).2
  rw [show 1/3-δ = p/2+5*δ by linarith]
  exact ⟨low.trans_le cost,h⟩

end RhoFloor.Track94
