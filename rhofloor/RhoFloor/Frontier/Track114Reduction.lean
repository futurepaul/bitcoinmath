module
public import RhoFloor.Frontier.Track114History

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

variable {s f u m : ℕ} {X : Type}

/-- A represented operand separates its raw input, fresh reads and
already pinned inactive values. Coefficients need only agree as maps. -/
def represented (raw : X → Bit) (a : Dual Bit (Cube f)) (b : Dual Bit (Cube u))
    (x : X) (y : Cube f) (v : Cube u) := raw x+a y+b v

theorem both_sides (R : Cube s →ₗ[Bit] Cube f) (I : Cube s →ₗ[Bit] Cube u)
    (a : Dual Bit (Cube f)) (b : Dual Bit (Cube u)) (row : Dual Bit (Cube s))
    (rep : ∀ z, row z = a (R z)+b (I z)) (raw : X → Bit) (x : X)
    (z z' : Cube s) (y w : Cube f) (flip : Bit)
    (first : R z = y) (diff : R (z+z') = w) (idle : I z' = I z) :
    raw x+row z = represented raw a b x y (I z) ∧
    raw x+row z'+flip = represented raw a b x y (I z)+(a w+flip) := by
  obtain ⟨l,r⟩ := substitute_rows R I a b row rep z z' y w first diff idle
  unfold represented
  rw [l,r,map_add]
  constructor <;> abel

/-- The two halves of a trace are indexed by active and inactive gates.
An active second operand is kept intact. The side-one first operands carry
exactly the differences certified by the history. -/
theorem pinned_bijection [Fintype X] (R : Cube s →ₗ[Bit] Cube f) (I : Cube s →ₗ[Bit] Cube u)
    (J : Cube s →ₗ[Bit] Cube m) (w : Cube f)
    (A : X → Cube f → Cube u → Cube m)
    (C D : X → Cube f → Cube u → Cube u)
    (B₀ B₁ : X → Cube s → Cube m)
    (cost : X → Cube s → Cube s → ℤ) :
    (∑ x, ∑ z, ∑ v, ∑ y, ∑ p : Cube u, if R z = y ∧ R (z+v) = w ∧ I v = I z ∧
      p = C x y (I z) ∧
      (I z = p * D x y (I z) ∧
       J z = A x y (I z) * B₀ x z ∧ J v = (A x y (I z)+1) * B₁ x v)
      then cost x z v else 0) =
    ∑ x, ∑ z, ∑ v, if R (z+v) = w ∧ I v = I z ∧
      (I z = C x (R z) (I z) * D x (R z) (I z) ∧
       I v = C x (R z) (I v) * D x (R z) (I v) ∧
       J z = A x (R z) (I z) * B₀ x z ∧ J v = (A x (R z) (I v)+1) * B₁ x v)
      then cost x z v else 0 := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_congr rfl fun v _ => ?_
  by_cases hw : R (z+v) = w
  · by_cases hi : I v = I z
    · simp only [hw,hi,true_and,ite_and]
      simp
      intro ne h; contradiction
    simp only [hi,false_and,and_false,ite_false,sum_const_zero]
  simp only [hw,false_and,and_false,ite_false,sum_const_zero]

theorem common_free {g : ℕ} (E : Fin s → Cube s) (c d α p : Cube s)
    (H : Cube g → Cube s) (h : Cube g) (A : Cube s)
    (ok : passes E (c+H h) (d+H h) α p A)
    (F : ℕ) (size : #{x : Cube g × Cube s |
       passes E (c+H x.1) (d+H x.1) α p x.2} = 2^(F+g)) :
    #{i | (c+d+pushRow E p) i = 0 ∧ p i = 0} ≤ F+g := by
  let S := univ.filter fun a => passes E (c+H h) (d+H h) α p a
  let T := univ.filter fun x : Cube g × Cube s => passes E (c+H x.1) (d+H x.1) α p x.2
  have le : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun a => (h,a))
    · exact fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    exact fun _ _ _ _ e => (Prod.mk.inj e).2
  let I := univ.filter fun i => (c+d+pushRow E p) i = 0 ∧ p i = 0
  have e : c+H h+(d+H h) = c+d := by
    rw [add_add_add_comm,show H h+H h = 0 by funext i; exact bit_cancel _,add_zero]
  let fill : (I → Bit) → S := fun y => ⟨fun i => if a : i ∈ I then y ⟨i,a⟩ else A i,
    mem_filter.mpr ⟨mem_univ _,skip_free _ _ _ _ _ _ _ ok (fun i => by
      rw [e]
      by_cases a : i ∈ I
      · exact Or.inr (mem_filter.mp a).2
      exact Or.inl (dite_eq_right a))⟩⟩
  have inj : Function.Injective fill := by
    intro y z h
    funext i
    simpa [fill,i.property] using congrArg (fun v : S => v.val i.val) h
  have bound := Fintype.card_le_of_injective fill inj
  simp only [Fintype.card_fun,Fintype.card_coe,show Fintype.card Bit = 2 by simp [Bit,ZMod.card]] at bound
  apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
  exact bound.trans (le.trans size.le)

theorem high_rank_count {g r : ℕ} {K : Type} [Fintype K] (P : Finset (Cube s))
    (e : Cube s ≃ (Fin r → Bit) × K) (z F U size : Cube s → ℕ)
    (pivot : ∀ x ∈ P, #{i | (e x).1 i = 0} ≤ z x)
    (tree : MaskTree z F U size s (2^(s+g)) 0 0 0 P)
    (free : ∀ x ∈ P, 2^(U x) ≤ size x) (rank : s ≤ 2*r+g) :
    (P.card : ℝ) ≤ (2:ℝ)^rawBill s g := by
  have mass := (common_fibers _ _ _ _ _ _ _ tree free).2.1
  exact (feasible_count P z s r g mass (rank_moment P e z pivot)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((meeting s r g (by positivity)).1 (by exact_mod_cast rank)))

end
end RhoFloor.Track114
