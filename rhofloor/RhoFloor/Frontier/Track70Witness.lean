module

public import RhoFloor.Frontier.Track70Small

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable {a b e A B : BoolFn V}

def Fixed (A : BoolFn V) (x : V) := ∀ z, A (z+x) = A z
def Toggle (A : BoolFn V) (x : V) := ∀ z, A (z+x) = A z + 1
def ConstantStep (A : BoolFn V) (x : V) := ∀ z, diff x A z = diff x A 0

omit [Module Bit V] in
theorem fixed_mul {x : V} (h : Fixed B x) (A : BoolFn V) :
    diff x (A*B) = diff x A * B := by
  funext z
  simp only [diff_val,Pi.mul_apply,h z,add_mul]

omit [Module Bit V] in
theorem const_cases {x : V} (h : ConstantStep A x) : Fixed A x ∨ Toggle A x := by
  have he (z : V) : A (z+x) = A z + diff x A 0 := by
    rw [← h z,diff_val,add_comm (A z),add_assoc,twice,add_zero]
  rcases bit_cases (diff x A 0) with hh|hh
  · exact Or.inl (fun z => by rw [he,hh,add_zero])
  · exact Or.inr (fun z => by rw [he,hh])

omit [Module Bit V] in
theorem fixed_step {x : V} (h : Fixed A x) : ConstantStep A x := by
  intro z
  simp only [diff_val,h z,h 0,twice]

theorem affine_fixed (ha : a ∈ RM V 1) {x : V} (h : slope a ha x = 0) : Fixed a x :=
  fun z => by rw [slope_step ha,h,add_zero]

theorem mul_low (ha : a ∈ RM V 1) (hb : b ∈ RM V 1) : a*b ∈ RM V 2 := by
  rw [rm_succ]
  intro x
  have he : diff x (a*b) =
      slope a ha x • b + slope b hb x • a + (fun _ => slope a ha x * slope b hb x) := by
    funext z
    simp only [diff_val,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      slope_step ha z x,slope_step hb z x]
    ring_nf
    simp [show (2 : Bit) = 0 by decide]
  rw [he]
  exact add_mem (add_mem (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)) (by intro y z; simp [cube])

theorem polar_step (h : A ∈ RM V 2) (x y z : V) :
    diff x A (z+y) = diff x A z + polarMap A h x y := slope_step (rm_succ.mp h x) _ _

theorem const_polar (h : A ∈ RM V 2) (x : V) :
    ConstantStep A x ↔ ∀ y, polarMap A h x y = 0 := by
  constructor
  · intro hh y
    change diff x A y + diff x A 0 = 0
    rw [hh y,twice]
  · intro hh z
    simpa [hh] using polar_step h x z 0

variable [Fintype V]

/-- Split off the common kernel of four linear forms as dummy inputs. -/
theorem compress (f : BoolFn V) (l m n t : D V)
    (h : ∀ x, l x = 0 → m x = 0 → n x = 0 → t x = 0 → Fixed f x) :
    cGrMW f ≤ 1/2 := by
  classical
  let L := (l.prod m).prod (n.prod t)
  obtain ⟨U,hU⟩ := L.ker.exists_isCompl
  let E := U.prodEquivOfIsCompl L.ker hU.symm
  have hinj : Function.Injective (fun u : U => L u.val) := by
    intro u v huv
    change L u.val = L v.val at huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact Submodule.disjoint_def.mp hU.disjoint _ (LinearMap.mem_ker.mpr
      (by rw [map_sub,huv,sub_self])) (sub_mem u.property v.property)
  have hcard := Fintype.card_le_of_injective _ hinj
  have hd : Fintype.card U ≤ 16 := by simpa [Fintype.card_prod,show Fintype.card Bit = 2 by decide] using hcard
  let g : BoolFn U := fun u => f u
  have he : f ∘ E = fun z => g z.1 := by
    funext z
    have hz : L z.2.val = 0 := z.2.property
    have hh := h z.2.val (congrArg (fun v => v.1.1) hz) (congrArg (fun v => v.1.2) hz)
      (congrArg (fun v => v.2.1) hz) (congrArg (fun v => v.2.2) hz)
    exact hh z.1.val
  rw [← gl_invariance E,he,dummy]
  exact small_wall g hd

/-- On the joint kernel, the constant derivative of B is itself linear
in the shift. Extend it to obtain a fourth control. -/
theorem compress_steps (A B : BoolFn V) (l m n : D V)
    (h : ∀ x, l x = 0 → m x = 0 → n x = 0 → Fixed A x ∧ ConstantStep B x) :
    cGrMW (A*B) ≤ 1/2 := by
  let K := ((l.prod m).prod n).ker
  have hf (x : K) : Fixed A x.val ∧ ConstantStep B x.val := by
    have hx : (l.prod m).prod n x.val = 0 := x.property
    exact h _ (congrArg (fun v => v.1.1) hx) (congrArg (fun v => v.1.2) hx) (congrArg Prod.snd hx)
  let d : D K := {
    toFun x := B x.val + B 0
    map_add' x y := by
      have he := (hf y).2 x.val
      simp only [diff_val,zero_add] at he
      rw [Submodule.coe_add,← he]
      abel_nf
      simp [two_smul]
    map_smul' c x := by rcases bit_cases c with rfl|rfl <;> simp }
  apply compress _ l m n (Subspace.dualLift K d)
  intro x hx hy hz ht z
  have hk : x ∈ K := LinearMap.mem_ker.mpr (Prod.ext (Prod.ext hx hy) hz)
  rw [Subspace.dualLift_of_mem hk] at ht
  change B x + B 0 = 0 at ht
  obtain ⟨h1,h2⟩ := h x hx hy hz
  have he := h2 z
  simp only [diff_val,zero_add,ht] at he
  rw [← bit_sub,sub_eq_zero] at he
  simp only [Pi.mul_apply,h1 z,he]

omit [Module Bit V] in
theorem toggle_corr {x : V} (h : Toggle A x) : corr A = 0 := by
  have he := shift_mean x (fun z => phase (A z))
  simp only [show ∀ z, A (z+x) = A z + 1 from h,phase_add,phase_one,avg_mul] at he
  unfold corr
  linarith

theorem mass_adjust (f : BoolFn V) (x : V) (ha : a ∈ RM V 1) :
    mass f (x,slope a ha) = corr (diff x f + a) ^ 2 := by
  have ht (z : V) : test f (x,slope a ha) z = (diff x f + a) z + a 0 := add_assoc _ _ _ |>.symm
  simp only [mass,Xi,corr,ht,phase_add,avg_mul,mul_pow,sign_sq,mul_one]

theorem gate_heavy (f : BoolFn V) (x : V) (ha : a ∈ RM V 1) (hb : b ∈ RM V 1)
    (he : e ∈ RM V 1) (hx : diff x f = a*b+e) :
    ∃ u : D V, 1/4 ≤ mass f (x,u) := by
  obtain ⟨d,hd,hc⟩ := corr_gate a b
  have hd' : d ∈ RM V 1 := by
    rcases hd with rfl|rfl|rfl|rfl
    exacts [zero_mem _,ha,hb,add_mem ha hb]
  refine ⟨slope _ (add_mem he hd'),?_⟩
  rw [mass_adjust,hx,← add_assoc,cancel₂,← sq_abs]
  nlinarith

omit [Module Bit V] in
theorem branch_sum (A B : BoolFn V) :
    corr (A*B) + corr (A*B+A) = 1 + corr A := by
  have he (z : V) : phase ((A*B) z) + phase ((A*B+A) z) = 1 + phase (A z) := by
    rcases bit_cases (A z) with h|h <;> simp [h,phase_add,phase_zero,phase_one]
  unfold corr
  rw [← mean_add]
  simp only [he,mean_add,avg_const]

theorem branch_heavy (f : BoolFn V) (x : V) (ha : a ∈ RM V 1) (h : ¬ ConstantStep B x)
    (he : a = diff x B) (A : BoolFn V) (hx : diff x f = a*A) :
    ∃ u : D V, 1/4 ≤ mass f (x,u) := by
  have ht : ∃ y, slope a ha y = 1 := by
    by_contra! hn
    apply h
    intro z
    rw [← he]
    have hz := (bit_cases _).resolve_right (hn z)
    change a z + a 0 = 0 at hz
    rwa [← bit_sub,sub_eq_zero] at hz
  obtain ⟨y,hy⟩ := ht
  have hz := toggle_corr (A := a) (x := y) (fun z => by rw [slope_step ha,hy])
  have hb := branch_sum a A
  by_cases hh : 1/2 ≤ corr (a*A)
  · refine ⟨slope _ (show (0 : BoolFn V) ∈ RM V 1 from zero_mem _),?_⟩
    rw [mass_adjust,hx,add_zero]
    nlinarith
  · refine ⟨slope _ ha,?_⟩
    rw [mass_adjust,hx]
    nlinarith

/-- A balanced fixed factor and a toggled affine factor give two
Walsh coefficients of magnitude one half in a single row. -/
theorem balanced_pair (f : BoolFn V) (x y : V) (ha : a ∈ RM V 1) (hb : corr B = 0)
    (hy : Fixed B y) (ht : Toggle a y) (hx : diff x f = a*B) :
    1/4 ≤ mass f (x,0) ∧ 1/4 ≤ mass f (x,slope a ha) := by
  have hs := shift_mean y (fun z => phase ((a*B) z))
  have he (z : V) : phase ((a*B) z) + phase ((a*B) (z+y)) = 1 + phase (B z) := by
    simp only [Pi.mul_apply,hy z,ht z]
    rcases bit_cases (a z) with h|h <;> simp [h,phase_zero,add_comm]
  have hu := congrArg avg (funext he)
  rw [mean_add,mean_add,hs,avg_const] at hu
  have hv := branch_sum a B
  rw [toggle_corr ht] at hv
  have hh : corr (a*B) = 1/2 := by unfold corr at hb ⊢; linarith
  rw [mass_adjust,hx]
  have hm : mass f (x,0) = corr (a*B) ^ 2 := by simp only [mass,Xi,corr,test,hx,LinearMap.zero_apply,add_zero]
  rw [hm,hh]
  constructor <;> nlinarith

theorem Bad.blind (h : Bad (A*B)) (hA : A ∈ RM V 2) (hB : corr B = 0)
    (x y : V) (hx : Fixed B x) (hy : Fixed B y) : polarMap A hA x y = 0 := by
  by_contra hn
  have hp := (bit_cases _).resolve_left hn
  have hq := (polar_sym hA y x).trans hp
  have hu := balanced_pair (A*B) x y (rm_succ.mp hA x) hB hy
    (fun z => (polar_step hA x y z).trans (by rw [hp])) (fixed_mul hx A)
  have hv := balanced_pair (A*B) y x (rm_succ.mp hA y) hB hx
    (fun z => (polar_step hA y x z).trans (by rw [hq])) (fixed_mul hy A)
  have hc := h.commute _ _ hu.2 hv.1
  exact hn (by simpa only [area,LinearMap.zero_apply,add_zero,polarMap] using hc)

end
end RhoFloor.Track70
