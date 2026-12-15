module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Cuts
open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def divg (l r : E → V) (w : E → ℝ) (v : V) :=
  ∑ e, ((if v = l e then w e else 0) - (if v = r e then w e else 0))

def out (l r : E → V) (w : E → ℝ) (S : V → Bool) :=
  ∑ e, if S (l e) ∧ ¬ S (r e) then w e else 0

def cut (l r : E → V) (w : E → ℝ) (S : V → Bool) := out l r w S + out r l w S

def mass (S : V → Bool) (b : V → ℝ) := ∑ v, if S v then b v else 0

theorem flux (l r : E → V) (w : E → ℝ) (S : V → Bool) :
    mass S (divg l r w) = out l r w S - out r l w S := by
  unfold mass divg out
  rw [← sum_filter, ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib]
  simp
  cases S (l e) <;> cases S (r e) <;> simp

variable (l r : E → V) (b : V → ℝ)
def energy (w : E → ℝ) := ∑ v, (divg l r w v - b v)^2

omit [Fintype V] in
private theorem change_one [DecidableEq E] (w : E → ℝ) (e : E) (a : ℝ) (v : V) :
    divg l r (w + Pi.single e a) v = divg l r w v +
      ((if v = l e then a else 0) - (if v = r e then a else 0)) := by
  have aux : divg l r (w + Pi.single e a) v = divg l r w v + divg l r (Pi.single e a) v := by
    unfold divg
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    split_ifs <;> ring
  rw [aux]
  congr 1
  unfold divg
  rw [sum_eq_single e]
  · simp
  · intro i _ hi
    simp [hi]
  simp

private theorem energy_move [DecidableEq E] (w : E → ℝ) (e : E) (a : ℝ)
    (ne : l e ≠ r e) :
    energy l r b (w + Pi.single e a) = energy l r b w +
      (2*a*(divg l r w (l e)-b (l e))+a^2) + (-2*a*(divg l r w (r e)-b (r e))+a^2) := by
  let f := fun v => divg l r w v - b v
  have h (v : V) : (divg l r (w + Pi.single e a) v - b v)^2 =
      (f v)^2 + (if v = l e then 2*a*f v+a^2 else 0) +
        (if v = r e then -2*a*f v+a^2 else 0) := by
    rw [change_one]
    unfold f
    by_cases hl : v = l e
    · simp [hl,ne]; ring
    by_cases hr : v = r e <;> simp [hl,hr,Ne.symm ne]; ring
  unfold energy
  simp only [h,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,f]

private theorem saturation {c w : E → ℝ} (hw : w ∈ Set.Icc (-c) c)
    (opt : IsMinOn (energy l r b) (Set.Icc (-c) c) w) (e : E) :
    let f := fun v => divg l r w v - b v
    (f (r e) < f (l e) → w e = -c e) ∧ (f (l e) < f (r e) → w e = c e) := by
  classical
  let f := fun v => divg l r w v - b v
  have test (a : ℝ) (lo : -c e ≤ w e + a) (hi : w e + a ≤ c e) (ne : l e ≠ r e) :
      0 ≤ a * (a + f (l e) - f (r e)) := by
    have hm : w + Pi.single e a ∈ Set.Icc (-c) c := by
      constructor
      · intro i
        by_cases h : i = e
        · simpa [h] using lo
        simpa [Pi.single_apply,h] using hw.1 i
      intro i
      by_cases h : i = e
      · simpa [h] using hi
      simpa [Pi.single_apply,h] using hw.2 i
    have hh : energy l r b w ≤ energy l r b (w + Pi.single e a) := opt hm
    rw [energy_move l r b w e a ne] at hh
    unfold f
    linarith
  have hlo : -c e ≤ w e := hw.1 e
  have hhi : w e ≤ c e := hw.2 e
  constructor
  · intro h
    change f (r e) < f (l e) at h
    by_contra hn
    let t := min (w e + c e) ((f (l e)-f (r e))/2)
    have ht : 0 < t := lt_min (by linarith [lt_of_le_of_ne hlo (Ne.symm hn)]) (by linarith)
    have h1 : t ≤ w e + c e := min_le_left ..
    have h2 : t ≤ (f (l e)-f (r e))/2 := min_le_right ..
    exact (not_lt_of_ge (test (-t) (by linarith) (by linarith)
      (fun h' => by rw [h'] at h; exact lt_irrefl _ h)))
      (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  intro h
  change f (l e) < f (r e) at h
  by_contra hn
  let t := min (c e - w e) ((f (r e)-f (l e))/2)
  have ht : 0 < t := lt_min (by linarith [lt_of_le_of_ne hhi hn]) (by linarith)
  have h1 : t ≤ c e - w e := min_le_left ..
  have h2 : t ≤ (f (r e)-f (l e))/2 := min_le_right ..
  exact (not_lt_of_ge (test t (by linarith) (by linarith)
    (fun h' => by rw [h'] at h; exact lt_irrefl _ h)))
    (mul_neg_of_pos_of_neg ht (by linarith))

/-- Bounded transshipment via least squares. On the cut of positive
residual vertices every edge is saturated in the wrong direction. -/
theorem hoffman (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (hb : ∑ v, b v = 0)
    (cuts : ∀ S, -cut l r c S ≤ mass S b) :
    ∃ w ∈ Set.Icc (-c) c, divg l r w = b := by
  have hh : Continuous (energy l r b) := by
    unfold energy divg
    simp only [← sum_filter, sum_sub_distrib]
    fun_prop
  obtain ⟨w,hw,opt⟩ := (isCompact_Icc (a := -c) (b := c)).exists_isMinOn
    ⟨0,fun e => neg_nonpos.mpr (hc e),hc⟩ hh.continuousOn
  let f := fun v => divg l r w v - b v
  let S := fun v => decide (0 < f v)
  have hm : mass S (divg l r w) = -cut l r c S := by
    rw [flux]
    unfold cut out
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    obtain ⟨h1,h2⟩ := saturation l r b hw opt e
    change (f (r e) < f (l e) → _) at h1
    change (f (l e) < f (r e) → _) at h2
    by_cases hl : 0 < f (l e) <;> by_cases hr : 0 < f (r e)
    · simp [S,hl,hr]
    · simp [S,hl,hr,h1 (by linarith)]
    · simp [S,hl,hr,h2 (by linarith)]
    simp [S,hl,hr]
  have hle : mass S f ≤ 0 := by
    have hs : mass S f = mass S (divg l r w) - mass S b := by
      unfold mass f
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp
    rw [hs,hm]
    exact sub_nonpos.mpr (cuts S)
  have hnon : ∀ v, f v ≤ 0 := by
    intro v
    by_contra! hp
    have h := single_le_sum (f := fun i => if S i then f i else 0)
      (fun i _ => by unfold S; split <;> simp_all; exact le_of_lt (by assumption)) (mem_univ v)
    have hv := h.trans hle
    simp [S,hp,not_le.mpr hp] at hv
  have hzero : ∑ v, f v = 0 := by
    have h := flux l r w (fun _ => true)
    simp [mass,out] at h
    simp [f,sum_sub_distrib,h,hb]
  refine ⟨w,hw,?_⟩
  ext v
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonpos (fun i _ => hnon i)).mp hzero v (mem_univ _))

end RhoFloor.Track76.Cuts
