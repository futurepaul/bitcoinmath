module

public import Mathlib

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

abbrev Bit := ZMod 2
abbrev BoolFn (V : Type) := V → Bit

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
@[simp] theorem twice (x : Bit) : x + x = 0 := by revert x; decide

def phase (a : Bit) : ℚ := if a = 0 then 1 else -1

theorem phase_add (a b : Bit) : phase (a + b) = phase a * phase b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [phase]

def avg {X : Type} [Fintype X] (g : X → ℚ) := (∑ x, g x) / Fintype.card X

theorem avg_const {X : Type} [Fintype X] [Nonempty X] (c : ℚ) :
    avg (fun _ : X => c) = c := by
  simp [avg, mul_div_cancel_left₀, Fintype.card_ne_zero]

theorem avg_mono {X : Type} [Fintype X] {f g : X → ℚ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem avg_swap {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y → ℚ) :
    avg (fun x => avg (g x)) = avg (fun y => avg fun x => g x y) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]

theorem avg_mul {X : Type} [Fintype X] (g : X → ℚ) (c : ℚ) :
    avg (fun x => g x * c) = avg g * c := by rw [avg, ← sum_mul, avg, div_mul_eq_mul_div]

theorem avg_sq {X : Type} [Fintype X] [Nonempty X] (g : X → ℚ) :
    (avg g) ^ 2 ≤ avg (fun x => (g x) ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ g (fun _ => (1 : ℚ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
  have hp : (0 : ℚ) < Fintype.card X := by positivity
  rw [avg, div_pow, avg, sq (Fintype.card X : ℚ), div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr h) hp.le

variable {V : Type} [AddCommGroup V]

def diff (a : V) : BoolFn V →ₗ[Bit] BoolFn V where
  toFun f x := f (x + a) - f x
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [mul_sub]

@[simp] theorem diff_apply (a : V) (f : BoolFn V) (x : V) :
    diff a f x = f (x + a) - f x := rfl

def cube : (d : ℕ) → (Fin d → V) → BoolFn V →ₗ[Bit] BoolFn V
  | 0, _ => LinearMap.id
  | d+1, y => (cube d (Fin.tail y)).comp (diff (y 0))

@[simp] theorem cube_cons (d : ℕ) (a : V) (y : Fin d → V) (f : BoolFn V) :
    cube (d+1) (Fin.cons a y) f = cube d y (diff a f) := by simp [cube]

theorem cube_diff {d : ℕ} (a : V) (y : Fin d → V) (f : BoolFn V) :
    cube d y (diff a f) = diff a (cube d y f) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    have hh : diff (y 0) (diff a f) = diff a (diff (y 0) f) := by
      ext x; simp only [diff_apply, add_right_comm x (y 0) a]; abel
    simp only [cube, LinearMap.comp_apply, hh, ih]

/-- Degree via independence of the base point of the iterated difference. -/
def RM (V : Type) [AddCommGroup V] (d : ℕ) : Submodule Bit (BoolFn V) where
  carrier := {f | ∀ (y : Fin d → V) x, cube d y f x = cube d y f 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg y x := by simp [hf y x, hg y x]
  smul_mem' c f hf y x := by simp [hf y x]

variable {d : ℕ} {f g : BoolFn V}

theorem rm_succ : f ∈ RM V (d+1) ↔ ∀ a, diff a f ∈ RM V d := by
  constructor
  · intro h a y x
    simpa only [cube_cons] using h (Fin.cons a y) x
  · exact fun h y x => h (y 0) (Fin.tail y) x

theorem last_add (hf : f ∈ RM V (d+1)) (y : Fin d → V) (a b : V) :
    cube d y (diff (a+b) f) 0 = cube d y (diff a f) 0 + cube d y (diff b f) 0 := by
  rw [← (rm_succ.mp hf b) y a]
  simp only [cube_diff, diff_apply, zero_add]
  abel

def Phi_d (d : ℕ) (f : BoolFn V) (y : Fin d → V) := cube d y f 0

theorem Phi_d_add (hf : f ∈ RM V d) (y : Fin d → V) (i : Fin d) (a b : V) :
    Phi_d d f (Function.update y i (a+b)) =
      Phi_d d f (Function.update y i a) + Phi_d d f (Function.update y i b) := by
  induction d generalizing f with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [Phi_d,cube,LinearMap.comp_apply,Fin.tail_update_zero,Function.update_self]
      exact last_add hf _ a b
    | succ i =>
      simp only [Phi_d,cube,LinearMap.comp_apply,Fin.tail_update_succ,
        Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      exact ih (rm_succ.mp hf (y 0)) (Fin.tail y) i

def Phi_multilinear [Module Bit V] (hf : f ∈ RM V d) : (Fin d → V) →ₘₗ[Bit] Bit where
  toFun := Phi_d d f
  map_update_add' := by
    let std : DecidableEq (Fin d) := inferInstance
    intro de y i a b
    obtain rfl := Subsingleton.elim std de
    exact Phi_d_add hf y i a b
  map_update_smul' := by
    let std : DecidableEq (Fin d) := inferInstance
    intro de y i c x
    obtain rfl := Subsingleton.elim std de
    rcases bit_cases c with rfl|rfl
    · have hz := Phi_d_add hf y i 0 0
      simp only [add_zero] at hz
      simpa using (add_left_cancel (hz.symm.trans (add_zero _).symm))
    · simp


variable [Fintype V]

def bias (d : ℕ) (f : BoolFn V) := avg fun y => phase (Phi_d d f y)

def corr (f : BoolFn V) := avg fun x => phase (f x)

omit [AddCommGroup V] in
theorem avg_cons (g : (Fin (d+1) → V) → ℚ) :
    avg g = avg fun a => avg fun y : Fin d → V => g (Fin.cons a y) := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => V)).sum_comp g, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, ← Finset.sum_div, Fintype.card_fun, Fintype.card_fin,
    pow_succ, Nat.cast_mul, div_mul_eq_div_div]

theorem bias_succ (f : BoolFn V) :
    bias (d+1) f = avg fun a => bias d (diff a f) := by
  unfold bias Phi_d
  rw [avg_cons]
  simp only [cube_cons]

theorem gowersSum_step_sq_le (f : BoolFn V) :
    (corr f)^2 = avg fun a => corr (diff a f) := by
  unfold corr
  rw [avg_swap]
  have ht (x : V) : avg (fun a => phase ((diff a f) x)) =
      avg (fun a => phase (f a)) * phase (f x) := by
    simp only [diff_apply, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, phase_add, avg_mul]
    rw [avg, avg, ← Equiv.sum_comp (Equiv.addLeft x) (fun a => phase (f a))]
    rfl
  simp only [ht, sq]
  simpa only [mul_comm] using (avg_mul (fun a => phase (f a)) (avg fun a => phase (f a))).symm

theorem jensen (n : ℕ) (u : V → ℚ) (hu : 0 ≤ avg u) :
    avg u ^ (2^n) ≤ avg (fun a => u a ^ (2^n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    simp only [pow_mul]
    exact le_trans (pow_le_pow_left₀ (pow_nonneg hu (2^n)) ih 2) (avg_sq (fun a => u a ^ (2^n)))

theorem gowers_mono (hf : f ∈ RM V d) : corr f ^ (2^d) ≤ bias d f := by
  induction d generalizing f with
  | zero =>
    have hc : ∀ x, f x = f 0 := fun x => hf Fin.elim0 x
    simp only [corr, hc, avg_const, pow_zero, pow_one, bias, Phi_d, cube, LinearMap.id_apply,
      le_refl]
  | succ d ih =>
    rw [bias_succ, pow_succ', pow_mul, gowersSum_step_sq_le]
    refine le_trans ?_ (avg_mono fun a => ih (rm_succ.mp hf a))

    exact jensen d (fun a => corr (diff a f)) (by rw [← gowersSum_step_sq_le]; positivity)

theorem char_avg {u : BoolFn V} (h : ∀ x y, u (x+y) = u x + u y) :
    avg (fun x => phase (u x)) = if ∀ x, u x = 0 then 1 else 0 := by
  classical
  split_ifs with hz
  · simp [hz, phase, avg_const]
  push Not at hz
  obtain ⟨a, ha⟩ := hz
  have he := Equiv.sum_comp (Equiv.addLeft a) (fun x => phase (u x))
  simp only [Equiv.coe_addLeft, h, phase_add, ← Finset.mul_sum] at he
  rw [show phase (u a) = -1 by simp [phase, ha]] at he
  unfold avg
  rw [show (∑ x, phase (u x)) = 0 by linarith, zero_div]

theorem char_pos_mul {u v : BoolFn V} (hu : ∀ x y, u (x+y) = u x + u y)
    (hv : ∀ x y, v (x+y) = v x + v y) :
    avg (fun x => phase (u x)) * avg (fun x => phase (v x)) ≤
      avg (fun x => phase (u x) * phase (v x)) := by
  classical
  have h : ∀ x y, (u+v) (x+y) = (u+v) x + (u+v) y := by
    intro x y; simp only [Pi.add_apply, hu, hv]; abel
  simp only [char_avg hu, char_avg hv, ← phase_add]
  change _ ≤ avg fun x => phase ((u+v) x)
  rw [char_avg h]
  split_ifs with h₁ h₂ h₃ <;> norm_num
  exact (h₃ fun x => by simp [h₁, h₂]).elim

theorem avg_prod {X Y : Type} [Fintype X] [Fintype Y] (u : X → ℚ) (v : Y → ℚ) :
    avg u * avg v = avg fun x => avg fun y => u x * v y := by
  simp only [avg, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
  ring

theorem multilin_tensorBias_mul_le_add (hf : f ∈ RM V d) (hg : g ∈ RM V d) :
    bias d f * bias d g ≤ bias d (f + g) := by
  induction d generalizing f g with
  | zero => simp [bias, Phi_d, cube, phase_add, avg_const]
  | succ d ih =>
    rw [bias_succ, bias_succ, bias_succ]
    simp only [map_add]
    refine le_trans ?_ (avg_mono fun a => ih (rm_succ.mp hf a) (rm_succ.mp hg a))
    let U (f : BoolFn V) (a : V) (y : Fin d → V) := phase (Phi_d d (diff a f) y)
    change avg (fun a => avg (U f a)) * avg (fun a => avg (U g a)) ≤
      avg (fun a => avg (U f a) * avg (U g a))
    rw [avg_swap (U f), avg_swap (U g), avg_prod]
    simp only [avg_prod (U f _) (U g _)]
    rw [avg_swap (fun a y => avg fun z => U f a y * U g a z)]
    apply avg_mono
    intro y
    rw [avg_swap (fun a z => U f a y * U g a z)]
    exact avg_mono fun z => char_pos_mul (last_add hf y) (last_add hg z)

theorem bias_nonneg (hf : f ∈ RM V (d+1)) : 0 ≤ bias (d+1) f := by
  refine le_trans ?_ (gowers_mono hf)
  rw [pow_succ, pow_mul]
  exact sq_nonneg _

theorem bias_zero (d : ℕ) : bias d (0 : BoolFn V) = 1 := by
  simp [bias, Phi_d, phase, avg_const]



variable [Module Bit V]

theorem avg_subspace (S : Submodule Bit V) [Fintype S] (u : V → ℚ) (h : ∀ x, 0 ≤ u x) :
    avg (fun a : S => u a) * ((Fintype.card S : ℚ) / Fintype.card V) ≤ avg u := by
  have hp : (Fintype.card S : ℚ) ≠ 0 := by positivity
  rw [avg, div_mul_div_comm, mul_comm _ (Fintype.card S : ℚ), mul_div_mul_left _ _ hp, avg]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let e : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  change ∑ x : S, u (e x) ≤ ∑ x, u x
  rw [← Finset.sum_map univ e u]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => h x

theorem bias_ge_subspace (S : Submodule Bit V) [Fintype S] (hd : 2 ≤ d)
    (hf : f ∈ RM V d) (hS : ∀ y : Fin d → S, Phi_d d f (fun i => y i) = 0) :
    ((Fintype.card S : ℚ) / Fintype.card V) ^ d ≤ bias d f := by
  induction d, hd using Nat.le_induction generalizing f with
  | base =>
    let u (a b : V) := diff b (diff a f) 0
    have hu (a : V) : bias 1 (diff a f) = avg (fun b => phase (u a b)) := by
      rw [bias_succ]
      simp [bias, Phi_d, cube, avg_const, u]
    rw [bias_succ]
    refine le_trans ?_ (avg_subspace S _ fun a => bias_nonneg (rm_succ.mp hf a))
    simp_rw [hu]
    rw [avg_swap, sq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hnon (b : V) : 0 ≤ avg (fun a : S => phase (u a b)) := by
      have ha (x y : S) : u (x+y : S) b = u x b + u y b :=
        last_add hf (fun _ => b) x y
      rw [char_avg ha]
      split <;> norm_num
    refine le_trans ?_ (avg_subspace S _ hnon)
    have hz (a b : S) : u a b = 0 := hS ![a,b]
    simp [hz, avg_const, phase]
  | succ d hd ih =>
    rw [bias_succ, pow_succ]
    refine le_trans ?_ (avg_subspace S _ fun a => ?_)
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← avg_const (X := S) (((Fintype.card S : ℚ) / Fintype.card V)^d)]
      apply avg_mono
      intro a
      apply ih (rm_succ.mp hf a)
      intro y
      have h := hS (Fin.cons a y)
      have he : Fin.tail (fun i => ((Fin.cons a y : Fin (d+1) → S) i : V)) = (fun i => (y i : V)) := by
        funext i; change ((Fin.cons a y : Fin (d+1) → S) i.succ : V) = _; rw [Fin.cons_succ]
      simpa [Phi_d, cube, he] using h
    · cases d with
      | zero => omega
      | succ _ => exact bias_nonneg (rm_succ.mp hf a)


omit [Fintype V] [Module Bit V] in
theorem affine_high (hd : 2 ≤ d) (h : f ∈ RM V 1) (y : Fin d → V) :
    cube d y f = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let a := y 0
  let b := (Fin.tail y) 0
  have hc (x : V) : diff a f x = diff a f 0 := h (fun _ => a) x
  have h0 : diff b (diff a f) = 0 := by
    funext x
    rw [diff_apply, hc (x+b), hc x, sub_self]; rfl
  change cube d _ (diff b (diff a f)) = _
  rw [h0, map_zero]

omit [Fintype V] [Module Bit V] in
theorem affine_low (hd : 2 ≤ d) : RM V 1 ≤ RM V d :=
  fun _ h y _ => by rw [affine_high hd h y]; rfl

omit [Module Bit V] in
theorem affine_bias (hd : 2 ≤ d) (h : f ∈ RM V 1) : bias d f = 1 := by
  simp [bias, Phi_d, affine_high hd h, phase, avg_const]

omit [Module Bit V] in
theorem corr_gate (u v : BoolFn V) :
    ∃ c : BoolFn V, (c = 0 ∨ c = u ∨ c = v ∨ c = u+v) ∧
      1/2 ≤ |corr (u*v + c)| := by
  have h (x y : Bit) :
      phase (x*y) + phase (x*y+x) + phase (x*y+y) - phase (x*y+(x+y)) = 2 := by
    rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
      simp [phase] <;> norm_num
  have ht : corr (u*v) + corr (u*v+u) + corr (u*v+v) - corr (u*v+(u+v)) = 2 := by
    unfold corr avg
    rw [← add_div, ← add_div, ← sub_div, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_sub_distrib]
    simp only [Pi.add_apply, Pi.mul_apply, h]
    exact avg_const (X := V) 2
  by_contra! hn
  have h0 := (abs_lt.mp (hn 0 (by simp))).2
  rw [add_zero] at h0
  linarith [(abs_lt.mp (hn u (by simp))).2, (abs_lt.mp (hn v (by simp))).2,
    (abs_lt.mp (hn (u+v) (by simp))).1]

omit [Module Bit V] in
theorem corrected_gate_bias (hd : 2 ≤ d) (hf : f ∈ RM V d) (hc : 1/2 ≤ |corr f|) :
    (1/2 : ℚ)^(2^d) ≤ bias d f := by
  refine le_trans ?_ (gowers_mono hf)
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/2) hc (2^d)
  rw [← abs_pow, abs_of_nonneg (show 0 ≤ corr f ^ (2^d) by
    cases d with
    | zero => omega
    | succ d => rw [pow_succ, pow_mul]; exact sq_nonneg _)] at ha
  exact ha

end
end RhoFloor.Track58
