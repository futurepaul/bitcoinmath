module
public import RhoFloor.Frontier.Track105Degree
public import RhoFloor.Frontier.Track105Potential
public import RhoFloor.Frontier.Track105Tensor
public import RhoFloor.Frontier.Track105Slices

@[expose] public section
namespace RhoFloor.Track105
open Finset Module
open scoped Classical
variable {X : Type} [AddCommGroup X] [Module Bit X] {s : ℕ}
    (A B : Fin s → Dual Bit (X × Cube s)) (a b : Cube s)
    (L : Dual Bit (X × Cube s)) (c : Bit)

theorem eliminate_trace (u : Cube s × Cube s) :
    (∃! l : Cube s, rowSum A B L (fun i => (l i,u.1 i,u.2 i)) = 0) ↔
      rawMap (fun i => (A i).comp (LinearMap.inl Bit X (Cube s)))
        (fun i => (B i).comp (LinearMap.inl Bit X (Cube s))) u =
          -(L.comp (LinearMap.inl Bit X (Cube s))) := by
  have iff (l : Cube s) : rowSum A B L (fun i => (l i,u.1 i,u.2 i)) = 0 ↔
      ∀ x z, rowSum A B L (fun i => (0,u.1 i,u.2 i)) (x,z) + ∑ i, l i*z i = 0 := by
    constructor
    · intro h x z
      rw [← row_coordinates A B L u l (x,z),h]; rfl
    intro h
    apply LinearMap.ext
    rintro ⟨x,z⟩
    rw [row_coordinates A B L u l]
    exact h x z
  simp_rw [iff]
  rw [trace_coordinates,LinearMap.ext_iff]
  apply forall_congr'
  intro x
  rw [raw_equation A B L u (fun _ => 0),add_comm]
  exact ⟨eq_neg_of_add_eq_zero_left,fun h => by rw [h]; exact neg_add_cancel _⟩

theorem dual_size [FiniteDimensional Bit X] (P Q : Fin s → Dual Bit X) (u : Cube s × Cube s) :
    Nat.card {v // rawMap P Q v = rawMap P Q u} =
      2^(2*s-finrank Bit (rawMap P Q).range) := by
  obtain ⟨e⟩ := nonempty_fiber (rawMap P Q) u
  rw [← Nat.card_congr e,Module.natCard_eq_pow_finrank (K := Bit),dual_dimension,
    Nat.card_eq_fintype_card]
  rfl

theorem triangular_count [Fintype X]
    (tri : ∀ x i z w, (∀ j < i, (z : Cube s) j = (w : Cube s) j) →
      (A i (x,z)+a i)*(B i (x,z)+b i) = (A i (x,w)+a i)*(B i (x,w)+b i)) :
    ∃ run : X → Cube s,
      (∀ x i, run x i = (A i (x,run x)+a i)*(B i (x,run x)+b i)) ∧
      (∑ x, signBit (L (x,run x)+c)) * 2^s =
        Fintype.card X * ∑ t : Fin s → Port, if rowSum A B L t = 0 then
          (∏ i, weight (t i)) * signBit (phaseSum a b c t) else 0 := by
  have e (x : X) := trace_unique
    (fun i z => (A i (x,z)+a i)*(B i (x,z)+b i)) (tri x)
  choose run hr using fun x => (e x).exists
  refine ⟨run,hr,exact_count A B a b L c run ?_⟩
  exact fun x z => ⟨fun h => (e x).unique h (hr x),by rintro rfl; exact hr x⟩

theorem saving_clock (s r m n : ℕ) (hr : r ≤ 2*s) (hm : m ≤ s)
    (ratio : ℝ) (cut : ratio < 762/643) (cap : (s:ℝ) ≤ ratio*n) :
    ∃ ε : ℝ, 0 < ε ∧ min ((2:ℝ)^r) (2^budget (2*s-r) m) ≤ 2^((1-ε)*n) := by
  obtain ⟨ε,pos,h⟩ := ratio_window.2.2 ratio cut
  refine ⟨ε,pos,?_⟩
  have le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    ((primal_dual s r m hr hm).trans (h n s cap))
  rw [← Real.rpow_natCast]
  rcases le_total (r:ℝ) (budget (2*s-r) m) with h|h
  · rw [min_eq_left h] at le; exact min_le_of_left_le le
  rw [min_eq_right h] at le; exact min_le_of_right_le le

theorem all_flat_witness :
    let G := fun x : Bit × Bit => x.1*x.2
    (∑ x, G x) = 1 ∧ ∀ e : Cube 2 ≃ Bit × Bit, ¬ Degree 1 (fun x => G (e x)) := by
  intro G
  have odd : (∑ x, G x) = 1 := by unfold G Bit; decide +kernel
  refine ⟨odd,?_⟩
  intro e low
  have zero := cube_parity 2 1 id (fun _ _ => rfl) _ low (by decide)
  simp only [id_eq,Equiv.sum_comp,odd] at zero
  exact one_ne_zero zero

theorem projection_transfer (h k i : ℕ) (rank : h ≤ k+2) (D : ℕ → ℕ)
    (scales : ∀ r, r ≤ k → 2*D r+2 ≤ i) (r : ℕ) (inside : r+2 ≤ h) :
    2*D r+2 ≤ i := scales r (by omega)

end RhoFloor.Track105
