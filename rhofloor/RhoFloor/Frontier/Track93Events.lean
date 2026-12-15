module

public import RhoFloor.Frontier.Track93Uniform
public import RhoFloor.Frontier.Track93Projection

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open scoped Classical
variable {l t j : ℕ} {I Ω : Type} [Fintype Ω]

def flag (p : Prop) : ℝ := if p then 1 else 0

theorem flag_pos (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

theorem union_bound (s : Finset I) (bad : I → Ω → Prop) (risk : I → ℝ)
    (h : ∀ i ∈ s, avg (fair Ω) (fun w => flag (bad i w)) ≤ risk i) :
    (avg (fair Ω) fun w => flag (∃ i ∈ s, bad i w)) ≤ ∑ i ∈ s, risk i := by
  by_cases e : Nonempty Ω
  swap
  · have : IsEmpty Ω := not_nonempty_iff.mp e
    simpa [avg] using sum_le_sum h
  apply le_trans _ (sum_le_sum h)
  calc
    _ ≤ avg (fair Ω) (fun w => ∑ i ∈ s, flag (bad i w)) := by
      apply avg_mono fair_prob
      intro w
      unfold flag
      split
      next he =>
        obtain ⟨i,hi,hw⟩ := he
        exact (show (1:ℝ) = flag (bad i w) by simp [flag,hw]).le.trans
          (single_le_sum (f := fun i => flag (bad i w)) (fun _ _ => flag_pos _) hi)
      exact sum_nonneg fun _ _ => flag_pos _
    _ = _ := by simp only [avg,mul_sum]; rw [sum_comm]

def height (w : Cube l) := univ.sup fun i => if w i = 1 then i.val+1 else 0

theorem height_count (hj : j ≤ l) : (univ.filter (fun w : Cube l => height w ≤ j)).card = 2^j := by
  let pad (a : Cube j) (i : Fin l) : B := if h : i.val < j then a ⟨i,h⟩ else 0
  have eq (a : Cube j) (i : Fin j) : pad a (Fin.castLE hj i) = a i := by simp [pad]
  have inj : Function.Injective pad := by
    intro a b e; exact funext fun i => by rw [← eq a i,e,eq]
  have same : univ.filter (fun w : Cube l => height w ≤ j) = univ.image pad := by
    ext w
    rw [mem_filter,mem_image]
    constructor
    · intro h
      refine ⟨fun i => w (Fin.castLE hj i),mem_univ _,?_⟩
      ext i
      unfold pad
      split
      · rfl
      next he =>
        apply Eq.symm
        apply (bit _).resolve_right
        intro o
        have r := (Finset.sup_le_iff.mp (show (univ.sup fun i => if w i = 1 then i.val+1 else 0) ≤ j from h.2)) i (mem_univ _)
        rw [ite_eq_left o] at r
        omega
    rintro ⟨a,_,rfl⟩
    refine ⟨mem_univ _,Finset.sup_le fun i _ => ?_⟩
    by_cases e : i.val < j
    · split <;> omega
    simp [pad,e]
  rw [same,card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem height_prob (hj : j ≤ l) :
    (avg (fair (Cube l)) fun w => flag (height w ≤ j)) = 2^(j:ℕ)/(2:ℝ)^l := by
  rw [fair_avg,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have e : (∑ w : Cube l, flag (height w ≤ j)) = ((2^j:ℕ):ℝ) := by
    have e (w : Cube l) : flag (height w ≤ j) = if height w ≤ j then (1:ℝ) else 0 := by
      by_cases h : height w ≤ j <;> simp [flag,h]
    simp_rw [e]
    rw [sum_boole]
    exact congrArg Nat.cast (height_count hj)
  rw [e,div_eq_mul_inv,mul_comm]
  push_cast; rfl

theorem flat_tail (hl : 0 < l) (hj : j+t ≤ l) (S : Finset (Cube l))
    (size : S.card = 2^(l-j)) :
    (avg (fair (Lists l)) fun Q => flag (∀ x ∈ S, height (values Q x) > j+t)) ≤
    ((2*l^2:ℕ):ℝ)^(2*l^2) / ((2:ℝ)^t)^(l^2) := by
  let g (x : Cube l) := flag (height x ≤ j+t)
  let u (i : S) (Q : Lists l) := g (values Q i.val)
  let p := (2:ℝ)^(j+t)/2^l
  have mass : (Fintype.card S:ℝ)*p = (2:ℝ)^t := by
    rw [Fintype.card_coe,size]
    unfold p
    push_cast
    rw [← mul_div_assoc,← pow_add,show l-j+(j+t)=t+l by omega,pow_add]
    field_simp
  have bound := moment_tail (show 0 ≤ p by unfold p; positivity)
    (show p ≤ 1 by unfold p; exact div_le_one_of_le₀ (pow_le_pow_right₀ (by norm_num) hj) (by positivity))
    fair_prob (u := u) (m := 2*l^2)
    (by intro i Q; unfold u g flag; split <;> simp)
    (fun i => (single_fair hl i.val g).trans (height_prob hj))
    (independent_values (fun i : S => i.val) Subtype.val_injective hl le_rfl g p)
    (even_two_mul _) (by rw [mass]; exact one_le_pow₀ (by norm_num))
  rw [mass,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at bound
  apply le_trans _ bound
  apply avg_mono fair_prob
  intro Q
  unfold flag
  split
  next h =>
    have e : ∑ i, u i Q = 0 := sum_eq_zero fun i _ => by
      simp [u,g,flag,(h i i.property).not_ge]
    rw [ite_eq_left e]
  split <;> norm_num

end RhoFloor.Track93
