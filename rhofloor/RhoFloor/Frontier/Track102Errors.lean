module
public import RhoFloor.Frontier.Track102Adaptive

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Module Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V] {k r : ℕ}

def hits (Q : V → Cube k) (v x : V) : ℕ := if v ≠ 0 ∧ Q (x+v) = Q x then 1 else 0

def fiberSize (Q : V → Cube k) (y : Cube k) := #{x | Q x = y}

omit [Module Bit V] in
theorem ordered_count (Q : V → Cube k) (w : V → ℕ) :
    ∑ v, ∑ x, hits Q v x * w x =
      ∑ y, (∑ x with Q x = y, w x) * (fiberSize Q y - 1) := by
  classical
  have count (x : V) : ∑ v, hits Q v x = fiberSize Q (Q x) - 1 := by
    let S := univ.filter (fun z => Q z = Q x)
    have hx : x ∈ S := by simp [S]
    rw [show fiberSize Q (Q x) = S.card from rfl,← card_erase_of_mem hx,
      show #(S.erase x) = ∑ z, if z ∈ S.erase x then 1 else (0:ℕ) by
        rw [← sum_filter,show univ.filter (fun z => z ∈ S.erase x) = S.erase x by ext; simp]; simp]
    apply Fintype.sum_equiv (Equiv.addLeft x)
    intro v
    simp [hits,S]
  rw [sum_comm,← sum_fiberwise univ Q (fun x => ∑ v, hits Q v x * w x)]
  apply sum_congr rfl
  intro y _
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [← sum_mul,count,(mem_filter.mp hx).2,mul_comm]

theorem directional_count [FiniteDimensional Bit V] (Q : V → Cube k) (g f : V → Bit)
    (hq : Quad Q) (hg : Quad g) (star : Star r f) (small : k+r ≤ finrank Bit V)
    (T : Cube k → Bit) (v : V) :
    let e := fun x => if f x = g x + T (Q x) then 0 else 1
    ∑ x, hits Q v x ≤ 2^r * (2 * ∑ x, hits Q v x * e x) := by
  classical
  intro e
  let w := fun x => hits Q v x * e x
  by_cases existsHit : ∃ x, v ≠ 0 ∧ Q (x+v) = Q x
  · obtain ⟨x,ne,eq⟩ := existsHit
    obtain ⟨W,_,_,dim,hw⟩ := collision_cut Q hq x v eq ⊤ Submodule.mem_top
    simp only [Cube,finrank_pi,Fintype.card_fin,finrank_top] at dim
    let zero : V → Cube 0 := 0
    obtain ⟨U,sub,du,_⟩ := polar_growth zero ⟨0,by simp [zero]⟩ x W r (by simp; omega)
    have stable (a : V) (ha : Q (a+v) = Q a) (u : U) : Q (a+u+v) = Q (a+u) := by
      have h := (hw (a-x) Submodule.mem_top).mpr (by simpa)
      simpa [← add_assoc] using (hw _ Submodule.mem_top).mp (W.add_mem h (sub u.property))
    have atEach (a : V) : hits Q v a ≤ ∑ u : U, (w (a+u) + w (a+u+v)) := by
      by_cases ha : Q (a+v) = Q a
      · obtain ⟨L,hL⟩ := quad_change g hg a v
        obtain ⟨u,hu,bad⟩ := star v ne a U du.ge L (g (a+v)-g a)
        refine le_trans ?_ (single_le_sum (f := fun z : U => w (a+z) + w (a+z+v))
          (fun _ _ => Nat.zero_le _) (mem_univ (⟨u,hu⟩ : U)))
        have hu' := stable a ha ⟨u,hu⟩
        change Q (a+u+v) = Q (a+u) at hu'
        have h' : Q (a+u+v+v) = Q (a+u+v) := by rw [add_assoc,ZModModule.add_self,add_zero,hu']
        simp only [w,hits,ne,ha,hu',h',ne_eq,not_false_eq_true,and_self,↓reduceIte,one_mul,e]
        split_ifs <;> first | omega | (exfalso; apply bad; unfold derivBit; rw [← hL]; grind)
      simp [hits,ha]
    apply (sum_le_sum (s := univ) (fun a _ => atEach a)).trans
    rw [sum_comm]
    have shift (z : V) : ∑ a, w (a+z) = ∑ a, w a := Equiv.sum_comp (Equiv.addRight z) w
    simp_rw [sum_add_distrib,add_assoc,shift,← two_mul]
    rw [sum_const,card_univ,smul_eq_mul,Module.card_eq_pow_finrank (K := Bit) (V := U),
      du,show Fintype.card Bit = 2 from ZMod.card 2]
    rw [mul_left_comm]
  · have z (a : V) : hits Q v a = 0 := ite_eq_right (fun h => existsHit ⟨a,h⟩)
    simp [z]

theorem weighted_collisions [FiniteDimensional Bit V] (Q : V → Cube k) (g f : V → Bit)
    (hq : Quad Q) (hg : Quad g) (star : Star r f) (small : k+r ≤ finrank Bit V)
    (T : Cube k → Bit) :
    let e := fun y => #{x | Q x = y ∧ f x ≠ g x + T (Q x)}
    ∑ y, fiberSize Q y * (fiberSize Q y-1) ≤
      2^r * (2 * ∑ y, e y * (fiberSize Q y-1)) := by
  intro e
  have h := sum_le_sum (s := univ) (fun v _ => directional_count Q g f hq hg star small T v)
  dsimp only at h
  rw [← mul_sum,← mul_sum,ordered_count] at h
  have c := ordered_count Q (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at c
  rw [c] at h
  have count (y : Cube k) : (∑ x with Q x = y, if f x = g x + T (Q x) then 0 else (1:ℕ)) = e y := by
    unfold e
    rw [← filter_filter]
    simpa using sum_boole (s := univ.filter (fun x => Q x = y)) (p := fun x => f x ≠ g x + T (Q x)) (R := ℕ)
  simp only [count] at h
  exact h

end RhoFloor.Track102
