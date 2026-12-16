module
public import RhoFloor.Frontier.Track114Filtration
public import RhoFloor.Frontier.Track114Trace
public import RhoFloor.Frontier.Track114Streams

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

open Submodule

theorem history_dimension {s f b u : ℕ}
    {K W : Submodule Bit (Dual Bit (Cube s))} (h : Revealed K W f b u) :
    finrank Bit W.dualCoannihilator = s-u-f ∧
      ((2:ℝ)^(s-u-f) / 2^(s-u)) = (1/2:ℝ)^f := by
  have hw := (ranks h).2.2
  have ht := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hw,show finrank Bit (Cube s) = s by simp [Cube]] at ht
  refine ⟨by omega,?_⟩
  rw [show s-u = (s-u-f)+f by omega,Nat.add_sub_cancel,pow_add,div_mul_eq_div_div,
    div_self (by positivity),div_pow,one_pow]

variable {s f u : ℕ}

/-- Express the tested row as a functional of fresh and inactive coordinates.
There is no support restriction on the individual summands. -/
theorem substitute_rows (R : Cube s →ₗ[Bit] Cube f) (I : Cube s →ₗ[Bit] Cube u)
    (a : Dual Bit (Cube f)) (b : Dual Bit (Cube u)) (row : Dual Bit (Cube s))
    (rep : ∀ z, row z = a (R z) + b (I z)) (z z' : Cube s) (y w : Cube f)
    (first : R z = y) (diff : R (z+z') = w) (idle : I z' = I z) :
    row z = a y + b (I z) ∧ row z' = a (y+w) + b (I z) := by
  have h : y+w = R z' := by
    rw [← first,← diff,map_add,← add_assoc,show R z + R z = 0 by funext i; exact bit_cancel _,zero_add]
  rw [rep,rep,first,h,idle]
  exact ⟨rfl,rfl⟩

theorem span_representation {V : Type} [AddCommGroup V] [Module Bit V]
    (R : Fin f → Dual Bit V) (I : Fin u → Dual Bit V)
    (row : Dual Bit V) (known : row ∈ span Bit (Set.range R ∪ Set.range I)) :
    ∃ a : Cube f, ∃ b : Cube u, ∀ z, row z = (∑ i, a i * R i z) + ∑ j, b j * I j z := by
  induction known using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i,rfl⟩|⟨j,rfl⟩
    · exact ⟨Pi.single i 1,0,by simp [Pi.single_apply]⟩
    exact ⟨0,Pi.single j 1,by simp [Pi.single_apply]⟩
  | zero => exact ⟨0,0,by simp⟩
  | add x y _ _ h k =>
    obtain ⟨a,b,ha⟩ := h
    obtain ⟨c,d,hc⟩ := k
    exact ⟨a+c,b+d,by intro z; simp only [LinearMap.add_apply,ha,hc,Pi.add_apply,add_mul,
      sum_add_distrib]; abel⟩
  | smul t x _ h =>
    obtain ⟨a,b,ha⟩ := h
    exact ⟨t • a,t • b,by simp [ha,mul_add,mul_sum,mul_assoc]⟩

theorem later_cancellation : ∀ z : Cube 3,
    (z 0+z 2)+(z 1+z 2) = z 0+z 1 := by
  intro z
  rw [add_add_add_comm,bit_cancel,add_zero]

theorem inactive_substitution : ∀ x y x' y' : Bit, x = x' → y = y' →
    ∃! p : Bit, p = x ∧ p*y = x*y ∧ p*y = x'*y' := by
  intro x y x' y' hx hy
  exact ⟨x,⟨rfl,rfl,by rw [hx,hy]⟩,fun _ h => h.1⟩

/-- A leaf is a relation on raw inputs and *both* complete traces. The
constraints on the right are exactly (7), equal inactive wires and the
inactive pins. The cost of a readout can depend on both traces. -/
theorem raw_reduction {X : Type} [Fintype X]
    (R : Cube s →ₗ[Bit] Cube f) (I : Cube s →ₗ[Bit] Cube u) (w : Cube f)
    (pin : X → Cube f → Cube s → Cube u)
    (old : X → Cube s → Cube s → Prop)
    (new : X → Cube f → Cube u → Cube s → Cube s → Prop)
    (replace : ∀ x y p z v, R z = y → R (z+v) = w → I v = I z → p = pin x y z →
      (new x y p z v ↔ old x z v))
    (cost : X → Cube s → Cube s → ℤ) :
    (∑ x, ∑ z, ∑ v, ∑ y, ∑ p, if R z = y ∧ R (z+v) = w ∧ I v = I z ∧
      p = pin x y z ∧ new x y p z v then cost x z v else 0) =
    ∑ x, ∑ z, ∑ v, if R (z+v) = w ∧ I v = I z ∧ old x z v then cost x z v else 0 := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_congr rfl fun v _ => ?_
  by_cases hw : R (z+v) = w
  · by_cases hi : I v = I z
    · simp only [hw,hi,true_and,ite_and]
      simp [replace x (R z) (pin x (R z) z) z v rfl hw hi rfl]
    simp [hi]
  simp only [hw,false_and,and_false,ite_false,sum_const_zero]

theorem character_fold {X G : Type} [Fintype X] [AddCommGroup G] [Module Bit G]
    [Fintype G] [Fintype (Dual Bit G)] (R S : X → G) (w : G) (cost : X → G → ℤ) :
    (∑ x, ∑ y, ∑ a : Dual Bit G, ∑ b : Dual Bit G, cost x y *
      (signBit (a (R x))*signBit (a y)) * (signBit (b (S x))*signBit (b w))) =
    (∑ x, if S x = w then cost x (R x) else 0) * (Fintype.card (Dual Bit G):ℤ)^2 := by
  simp_rw [← mul_sum,fourier_indicator]
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  simp_rw [← sum_mul,← mul_sum,fourier_indicator]
  split <;> simp_all [mul_ite,sq,mul_assoc]

end
end RhoFloor.Track114
