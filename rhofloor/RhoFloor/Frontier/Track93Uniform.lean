module

public import RhoFloor.Frontier.Track93Isolation
public import RhoFloor.Frontier.Track93Tail

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def fair (X : Type) [Fintype X] (_ : X) := (Fintype.card X:ℝ)⁻¹

theorem fair_prob [Nonempty X] : prob (fair X) := by
  constructor
  · intro i; unfold fair; positivity
  simp [fair,Fintype.card_ne_zero]

theorem fair_avg (f : X → ℝ) : avg (fair X) f = (Fintype.card X:ℝ)⁻¹ * ∑ i, f i := by
  simp [avg,fair,mul_sum]

theorem fair_translate [AddCommGroup X] [AddCommGroup Y] (v : X →+ Y)
    (onto : Function.Surjective v) (g : Y → ℝ) :
    avg (fair X) (g ∘ v) = avg (fair Y) g := by
  have left (y : Y) : ∑ x, g (v x+y) = ∑ x, g (v x) := by
    obtain ⟨w,rfl⟩ := onto y
    exact Fintype.sum_equiv (Equiv.addRight w) _ _ fun x => by simp
  have right (x : X) : ∑ y, g (v x+y) = ∑ y, g y :=
    Fintype.sum_equiv (Equiv.addLeft (v x)) _ _ fun _ => rfl
  have eq : (Fintype.card Y:ℝ) * (∑ x, g (v x)) = (Fintype.card X:ℝ) * ∑ y, g y := by
    have h := sum_comm (s := univ) (t := univ) (f := fun x y => g (v x+y))
    simpa [left,right] using h.symm
  rw [fair_avg,fair_avg]
  have hx : (Fintype.card X:ℝ) ≠ 0 := by positivity
  have hy : (Fintype.card Y:ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp
  rw [mul_comm]; exact eq

theorem fair_product [DecidableEq I] (f : I → Y → ℝ) :
    (avg (fair (I → Y)) fun y => ∏ i, f i (y i)) = ∏ i, avg (fair Y) (f i) := by
  simp only [fair_avg,prod_mul_distrib,prod_const,card_univ,Fintype.card_fun,
    Nat.cast_pow,inv_pow,Fintype.prod_sum]

variable {l m : ℕ}

abbrev Lists (l : ℕ) := Fin l → Poly l (Nat.clog 2 (2*l^2))

def values (Q : Lists l) (x : Cube l) : Cube l := fun i => (Q i).val x

theorem eval_fair (x : I → Cube l) (inj : Function.Injective x) (small : Fintype.card I ≤ 2*l^2)
    (f : I → Cube l → ℝ) :
    (avg (fair (Lists l)) fun Q => ∏ i, f i (values Q (x i))) =
      ∏ i, avg (fair (Cube l)) (f i) := by
  let v : Lists l →+ (I → Cube l) :=
    ⟨⟨fun Q i => values Q (x i),rfl⟩,fun _ _ => rfl⟩
  have onto : Function.Surjective v := by
    intro u
    let g (i : Fin l) := Function.extend x (fun a => u a i) 0
    have size : (univ.image x).card ≤ 2*l^2 :=
      card_image_le.trans (by simpa using small)
    choose Q hQ e using fun i => evaluation_onto l size (g i)
    refine ⟨fun i => ⟨Q i,hQ i⟩,?_⟩
    ext a i
    change Q i (x a) = _
    rw [e i _ (mem_image_of_mem _ (mem_univ a))]
    exact inj.extend_apply _ _ _
  exact (fair_translate v onto (fun y => ∏ i, f i (y i))).trans (fair_product f)

theorem single_fair (hl : 0 < l) (x : Cube l) (g : Cube l → ℝ) :
    (avg (fair (Lists l)) fun Q => g (values Q x)) = avg (fair (Cube l)) g := by
  have h := eval_fair (fun _ : Unit => x) (fun _ _ _ => Subsingleton.elim _ _)
    (by rw [Fintype.card_unit]; exact Nat.succ_le_of_lt (by positivity)) (fun _ => g)
  simpa using h

omit [Fintype I] in
theorem independent_values (x : I → Cube l) (inj : Function.Injective x) (hl : 0 < l)
    (hm : m ≤ 2*l^2) (g : Cube l → ℝ) (p : ℝ) :
    IndependentMoments (fair (Lists l)) (fun i Q => g (values Q (x i))) p m := by
  intro t
  let T := univ.image t
  let f (i : I) (y : Cube l) := (g y-p) ^ (univ.filter fun j => t j = i).card
  have e (Q : Lists l) :
      centered (fun i Q => g (values Q (x i))) p t Q = ∏ i ∈ T, f i (values Q (x i)) := by
    rw [centered,← prod_fiberwise_of_maps_to (t := T) (g := t) (fun j hj => mem_image_of_mem _ hj)]
    apply prod_congr rfl
    intro i _
    unfold f
    rw [← prod_const]
    exact prod_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  have card : Fintype.card T ≤ 2*l^2 := by
    rw [Fintype.card_coe]
    exact card_image_le.trans (by simpa using hm)
  have joint := eval_fair (fun i : T => x i) (inj.comp Subtype.val_injective) card (fun i => f i.val)
  calc
    _ = avg (fair (Lists l)) (fun Q => ∏ i : T, f i.val (values Q (x i))) := by
      congr 1; exact funext fun Q => (e Q).trans (prod_finset_coe (fun i => f i (values Q (x i))) T).symm
    _ = _ := by
      refine joint.trans ((prod_finset_coe (fun i => avg (fair (Cube l)) (f i)) T).trans ?_)
      exact prod_congr rfl fun i _ => (single_fair hl (x i) (f i)).symm

end RhoFloor.Track93
