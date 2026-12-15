module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace RhoFloor.Track77
open Finset Real

def binary (γ b : ℝ) := log γ / (2 * log b)
def flat (γ b : ℝ) := log γ / log b
def seedGap (R demand b capacity : ℝ) := R * demand * b / capacity

theorem binary_ceiling {γ b : ℝ} (hb : 1 < b) (hg : 0 < γ) (h : γ ≤ b) :
    binary γ b ≤ 1/2 ∧ binary γ b / 2 ≤ 1/4 ∧ (1:ℝ)/2 < 1 := by
  have hl := log_pos hb
  have hc : binary γ b ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * log b)).mpr
    linarith [log_le_log hg h]
  exact ⟨hc, by linarith, by norm_num⟩

theorem flat_ceiling {γ b : ℝ} (hb : 1 < b) (hg : 0 < γ) (h : γ ≤ b/3) :
    flat γ b ≤ 1 - log 3 / log b ∧ 1 - log 3 / log b < 1 := by
  have hl := log_pos hb
  have h3 := log_pos (show (1:ℝ) < 3 by norm_num)
  have he := log_le_log hg h
  rw [log_div (by linarith) (by norm_num)] at he
  unfold flat
  constructor <;> field_simp <;> linarith

variable {V E I : Type}

def cross (s : V → Bool) (e : V × V) (c : ℝ) := if s e.1 = s e.2 then 0 else c

def cut [Fintype I] (s : V → Bool) (ends : I → V × V) (w : I → ℝ) :=
  ∑ i, cross s (ends i) (w i)

section
variable [Fintype V] [DecidableEq V]

def singleton (x : V) (u : V) := decide (u = x)

private theorem singleton_count (u v : V) (h : u ≠ v) (c : ℝ) :
    ∑ x, cross (singleton x) (u,v) c = 2*c := by
  have he (x : V) : cross (singleton x) (u,v) c =
      (if u = x then c else 0) + (if v = x then c else 0) := by
    by_cases hu : u = x
    · subst x
      simp [cross,singleton, h.symm]
    by_cases hv : v = x <;> simp [cross,singleton,hu,hv]
  simp [he,sum_add_distrib,two_mul]

theorem singleton_total [Fintype I] (D : I → V × V) (w : I → ℝ)
    (h : ∀ i, (D i).1 ≠ (D i).2) :
    ∑ x, cut (singleton x) D w = 2 * ∑ i, w i := by
  unfold cut
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i _ => singleton_count _ _ (h i) _

/-- Parallel edges are separate indices. Each terminal occurrence contributes
once, even when several demands share a vertex. -/
theorem singleton_bound [Fintype I] [Fintype E] (D : I → V × V) (A : E → V × V)
    (w : I → ℝ) (c : E → ℝ) (R : ℝ)
    (hd : ∀ i, (D i).1 ≠ (D i).2) (he : ∀ e, (A e).1 ≠ (A e).2)
    (h : ∀ v, R * cut (singleton v) D w ≤ cut (singleton v) A c) :
    R * ∑ i, w i ≤ ∑ e, c e := by
  have hh := sum_le_sum (s := univ) (fun v _ => h v)
  rw [← mul_sum,singleton_total D w hd,singleton_total A c he] at hh
  linarith

theorem singleton_gap [Fintype I] [Fintype E] (D : I → V × V) (A : E → V × V)
    (w : I → ℝ) (c : E → ℝ) (R b : ℝ)
    (hd : ∀ i, (D i).1 ≠ (D i).2) (he : ∀ e, (A e).1 ≠ (A e).2)
    (h : ∀ v, R * cut (singleton v) D w ≤ cut (singleton v) A c)
    (hc : 0 < ∑ e, c e) (hb : 0 < b) :
    seedGap R (∑ i, w i) b (∑ e, c e) ≤ b := by
  apply (div_le_iff₀ hc).mpr
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_right (singleton_bound D A w c R hd he h) hb.le

theorem network_ceiling [Fintype I] [Fintype E] (D : I → V × V) (A : E → V × V)
    (w : I → ℝ) (c : E → ℝ) (R b : ℝ)
    (hd : ∀ i, (D i).1 ≠ (D i).2) (he : ∀ e, (A e).1 ≠ (A e).2)
    (h : ∀ v, R * cut (singleton v) D w ≤ cut (singleton v) A c)
    (hc : 0 < ∑ e, c e) (hr : 0 < R * ∑ i, w i) (hb : 1 < b) :
    let γ := seedGap R (∑ i, w i) b (∑ e, c e)
    γ ≤ b ∧ binary γ b ≤ 1/2 ∧ binary γ b / 2 ≤ 1/4 ∧ (1:ℝ)/2 < 1 := by
  have bp : 0 < b := by linarith
  have le := singleton_gap D A w c R b hd he h hc bp
  exact ⟨le, binary_ceiling hb (div_pos (mul_pos hr bp) hc) le⟩

private def flipAt (u : V) : Equiv.Perm (V → Bool) where
  toFun s v := if v = u then !(s v) else s v
  invFun s v := if v = u then !(s v) else s v
  left_inv s := by funext v; by_cases h : v = u <;> simp [h]
  right_inv s := by funext v; by_cases h : v = u <;> simp [h]

theorem uniform_cut_count (u v : V) (h : u ≠ v) :
    2 * ∑ s : V → Bool, cross s (u,v) 1 = Fintype.card (V → Bool) := by
  rw [two_mul]
  conv_lhs => lhs; rw [← Equiv.sum_comp (flipAt u) (fun s => cross s (u,v) 1)]
  rw [← sum_add_distrib]
  have hp (s : V → Bool) : cross (flipAt u s) (u,v) 1 + cross s (u,v) 1 = 1 := by
    simp only [cross,flipAt,Equiv.coe_fn_mk,ite_true,h.symm,ite_false]
    cases s u <;> cases s v <;> norm_num
  simp [hp]

theorem averaged_cut [Fintype I] (D : I → V × V) (h : ∀ i, (D i).1 ≠ (D i).2) :
    2 * ∑ s : V → Bool, cut s D (fun _ => 1) =
      Fintype.card I * (Fintype.card (V → Bool) : ℝ) := by
  unfold cut
  rw [sum_comm,mul_sum]
  simp_rw [show ∀ i, 2 * ∑ s : V → Bool, cross s (D i) 1 =
      (Fintype.card (V → Bool) : ℝ) from fun i => uniform_cut_count _ _ (h i)]
  simp

theorem random_core_density [Fintype I] [Fintype E] (D : I → V × V) (A : E → V × V)
    (hd : ∀ i, (D i).1 ≠ (D i).2) (he : ∀ e, (A e).1 ≠ (A e).2)
    (h : ∀ s, cut s D (fun _ => 1) ≤ cut s A (fun _ => 1)) :
    3 * Fintype.card I ≤ Fintype.card E + 2 * Fintype.card I := by
  have hh := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun s _ => h s)
    (by norm_num : (0:ℝ) ≤ 2)
  rw [averaged_cut D hd,averaged_cut A he] at hh
  have hl : Fintype.card I ≤ Fintype.card E := by
    exact_mod_cast le_of_mul_le_mul_right hh (by positivity)
  omega

end

theorem dense_seed_flat {k m b : ℝ} (hk : 0 < k) (hm : 3*k ≤ m) (hb : 1 < b) :
    k*b/m ≤ b/3 ∧ flat (k*b/m) b ≤ 1 - log 3 / log b ∧ 1 - log 3 / log b < 1 := by
  have mp : 0 < m := by linarith
  have bp : 0 < b := by linarith
  have h : k*b/m ≤ b/3 := by
    field_simp
    nlinarith
  exact ⟨h,flat_ceiling hb (by positivity) h⟩

end RhoFloor.Track77
