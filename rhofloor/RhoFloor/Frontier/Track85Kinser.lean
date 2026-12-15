module

public import RhoFloor.Frontier.Track76Vamos
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Kinser
open Module Finset Filter Topology

variable {α : Type} [SemilatticeSup α] (r : α → ℝ) (a : α) (x : ℕ → α)

/-- There are m+2 variables, the hub a and the path x 0 through x m. -/
def pos (m : ℕ) :=
  (∑ i ∈ range (m+1), r (a ⊔ x i)) + ∑ i ∈ range m, r (x i ⊔ x (i+1))

def neg (m : ℕ) :=
  r a + ((∑ i ∈ range m, r (x i)) - r (x 0)) + r (x 0 ⊔ x m) +
    ∑ i ∈ range m, r (a ⊔ x i ⊔ x (i+1))

def info (b c : α) := r b + r c - r (b ⊔ c)
def step (b c : α) := r (a ⊔ b) + r (b ⊔ c) - r b - r (a ⊔ b ⊔ c)

theorem identity (m : ℕ) :
    pos r a x m - neg r a x m =
    (∑ i ∈ range m, step r a (x i) (x (i+1))) +
      info r (x 0) (x m) - info r a (x m) := by
  simp only [pos,neg,step,info,sum_range_succ,sum_sub_distrib,sum_add_distrib]
  ring

/-- Only the indicated Shannon rows are needed. This includes all
polymatroids on finite sets with union as join, and repeated labels. -/
structure Shannon (r : α → ℝ) : Prop where
  nonneg : ∀ b, 0 ≤ r b
  mono : Monotone r
  pair : ∀ b c, 0 ≤ info r b c
  cond : ∀ b c d, 0 ≤ step r b c d

theorem saturation (p : Shannon r) (m : ℕ) :
    neg r a x m ≤ pos r a x m + r a ∧
    ((m : ℝ)+1) * neg r a x m ≤ (m+2 : ℝ) * pos r a x m := by
  have h : neg r a x m ≤ pos r a x m + r a := by
    have he : info r a (x m) ≤ r a := by
      unfold info
      linarith [p.mono (show x m ≤ a ⊔ x m from le_sup_right)]
    have hs : 0 ≤ ∑ i ∈ range m, step r a (x i) (x (i+1)) :=
      sum_nonneg fun _ _ => p.cond ..
    linarith [identity r a x m,p.pair (x 0) (x m)]
  have hl : ((m : ℝ)+1) * r a ≤ pos r a x m := by
    have hl : (∑ _i ∈ range (m+1), r a) ≤ ∑ i ∈ range (m+1), r (a ⊔ x i) :=
      sum_le_sum fun i _ => p.mono le_sup_left
    simp only [sum_const, card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hl
    exact hl.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => p.nonneg _))
  exact ⟨h,by linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ m+1 by positivity)]⟩

theorem ratio (p : Shannon r) (m : ℕ) (hp : 0 < pos r a x m) :
    neg r a x m / pos r a x m ≤ ((m : ℝ)+2) / (m+1) := by
  rw [div_le_div_iff₀ hp (by positivity),mul_comm]
  exact (saturation r a x p m).2

theorem polymatroid {β : Type} [Lattice β] [OrderBot β] (f : β → ℝ)
    (hz : f ⊥ = 0) (hm : Monotone f)
    (hs : ∀ b c, f (b ⊔ c) + f (b ⊓ c) ≤ f b + f c) : Shannon f := by
  have hn (b : β) : 0 ≤ f b := hz ▸ hm (show ⊥ ≤ b from bot_le)
  refine ⟨hn,hm,fun b c => ?_,fun b c d => ?_⟩
  · unfold info
    linarith [hs b c,hn (b ⊓ c)]
  have h := hs (b ⊔ c) (c ⊔ d)
  rw [← sup_assoc,sup_right_idem] at h
  unfold step
  linarith [hm (show c ≤ (b ⊔ c) ⊓ (c ⊔ d) from le_inf le_sup_right le_sup_left)]

theorem decay : Tendsto (fun m : ℕ => ((m:ℝ)+2) / (m+1)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h
  exact h.congr (fun m => by field_simp; ring)

variable {F U : Type} [Field F] [AddCommGroup U] [Module F U] [FiniteDimensional F U]

def dim (b : Submodule F U) : ℝ := finrank F b

private theorem modular (a b : Submodule F U) :
    dim (a ⊔ b) + dim (a ⊓ b) = dim a + dim b := by
  unfold dim
  exact_mod_cast a.finrank_sup_add_finrank_inf_eq b

private theorem monotone : Monotone (dim (F := F) (U := U)) := by
  intro b c h
  unfold dim
  exact_mod_cast Submodule.finrank_mono h

private theorem increment (a b c t : Submodule F U) (ht : t ≤ a) :
    info dim t c - info dim t b ≤ step dim a b c := by
  have hm := modular (a ⊔ b) (t ⊔ b ⊔ c)
  rw [show (a ⊔ b) ⊔ (t ⊔ b ⊔ c) = a ⊔ b ⊔ c by
    rw [← sup_assoc, sup_eq_left.mpr (sup_le_sup_right ht _)]] at hm
  have hi := monotone (show t ⊔ b ≤ (a ⊔ b) ⊓ (t ⊔ b ⊔ c) from
    le_inf (sup_le_sup_right ht _) le_sup_left)
  have hn := modular (t ⊔ c) (b ⊔ c)
  rw [show (t ⊔ c) ⊔ (b ⊔ c) = t ⊔ b ⊔ c by simp [sup_comm,sup_left_comm]] at hn
  have hj := monotone (show c ≤ (t ⊔ c) ⊓ (b ⊔ c) from le_inf le_sup_right le_sup_right)
  unfold info step
  linarith

/-- The common subspace t of the hub and last vertex pays for every
increment along the path, over an arbitrary field. -/
theorem linear (a : Submodule F U) (x : ℕ → Submodule F U) (m : ℕ) :
    neg dim a x m ≤ pos dim a x m := by
  let t := a ⊓ x m
  have h : (∑ i ∈ range m, (info dim t (x (i+1)) - info dim t (x i))) ≤
      ∑ i ∈ range m, step dim a (x i) (x (i+1)) :=
    sum_le_sum fun _ _ => increment _ _ _ _ inf_le_left
  rw [sum_range_sub (fun i => info dim t (x i))] at h
  have ht : info dim t (x m) = info dim a (x m) := by
    unfold info t
    rw [sup_eq_right.mpr inf_le_right]
    linarith [modular a (x m)]
  have hu : info dim t (x 0) ≤ info dim (x 0) (x m) := by
    have hi := monotone (show t ⊓ x 0 ≤ x 0 ⊓ x m from
      le_inf inf_le_right (le_trans inf_le_left inf_le_right))
    unfold info
    linarith [modular t (x 0), modular (x 0) (x m)]
  linarith [identity dim a x m]

end RhoFloor.Track85.Kinser
