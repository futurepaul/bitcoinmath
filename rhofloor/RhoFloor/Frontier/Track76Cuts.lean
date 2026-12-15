module

public import RhoFloor.Frontier.Track76Circulation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Cuts
open Finset
variable {V E I : Type} [Fintype E] [Fintype I] (l r : E → V) (s t : I → V)

def BCS (c : E → ℝ) (d : I → ℝ) : Prop :=
  ∃ a b : E → ℝ, (∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ a e + b e ≤ c e) ∧
    ∀ S, out s t d S ≤ out l r a S + out r l b S

theorem complement (c : E → ℝ) (S : V → Bool) :
    out l r c (fun v => !(S v)) = out r l c S := by
  apply sum_congr rfl
  intro e _
  simp [and_comm]

theorem cut_necessary {c : E → ℝ} {d : I → ℝ} (h : BCS l r s t c d) (S : V → Bool) :
    cut s t d S ≤ cut l r c S := by
  obtain ⟨a,b,hcap,hh⟩ := h
  have h' := hh (fun v => !(S v))
  rw [complement,complement,complement] at h'
  have aux (u v : E → V) : out u v a S + out u v b S ≤ out u v c S := by
    unfold out
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro e _
    split
    · exact (hcap e).2.2
    simp
  unfold cut
  linarith [aux l r,aux r l,hh S]

private theorem half (c w : E → ℝ) (S : V → Bool) :
    out l r (fun e => (c e + w e)/2) S = (out l r c S + out l r w S)/2 := by
  unfold out
  rw [← sum_add_distrib,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro e _
  split <;> simp [div_eq_mul_inv]

/-- d includes the proposed common rate. -/
theorem bcs_iff [Fintype V] (c : E → ℝ) (d : I → ℝ)
    (hc : ∀ e, 0 ≤ c e) (hd : ∀ i, 0 ≤ d i) :
    BCS l r s t c d ↔ ∀ S, cut s t d S ≤ cut l r c S := by
  classical
  refine ⟨cut_necessary l r s t, fun h => ?_⟩
  have hz : ∑ v, divg s t d v = 0 := by
    simpa [mass,out] using flux s t d (fun _ => true)
  have hc' : ∀ S, -cut l r c S ≤ mass S (divg s t d) := by
    intro S
    rw [flux]
    have hn : 0 ≤ out s t d S := sum_nonneg fun i _ => by split; exact hd i; exact le_rfl
    have hh := h S
    unfold cut at *
    linarith
  obtain ⟨w,hw,he⟩ := hoffman l r _ c hc hz hc'
  refine ⟨fun e => (c e + w e)/2,fun e => (c e + (-w) e)/2,?_,?_⟩
  · intro e
    have h1 : -c e ≤ w e := hw.1 e
    have h2 : w e ≤ c e := hw.2 e
    simp only [Pi.neg_apply]
    exact ⟨by linarith,by linarith,by linarith⟩
  intro S
  have ff := flux l r w S
  rw [he,flux] at ff
  have hn : out r l (-w) S = -out r l w S := by
    unfold out
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    split <;> simp
  rw [half,half,hn]
  have hh := h S
  unfold cut at hh
  linarith

/-- Both numerator and denominator are evaluated on the same conic
combination of cut semimetrics. -/
theorem mediant {J : Type} [Fintype J] (c d : J → ℝ) (r : ℝ)
    (h : ∀ j, r * d j ≤ c j) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (pos : 0 < ∑ j, w j * d j) :
    r ≤ (∑ j, w j * c j) / (∑ j, w j * d j) := by
  rw [le_div_iff₀ pos,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h j) (hw j)

theorem cut_cone_min {J : Type} [Fintype J] (c d : J → ℝ) (r : ℝ)
    (h : ∀ j, r * d j ≤ c j) (k : J) (hk : 0 < d k) (hit : c k = r * d k) :
    IsLeast {x | ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ (0 < ∑ j, w j * d j) ∧
      x = (∑ j, w j * c j) / (∑ j, w j * d j)} r := by
  classical
  constructor
  · refine ⟨fun j => if j = k then 1 else 0,fun j => by dsimp; split <;> simp,?_⟩
    simp [ite_mul,hk,hit,mul_div_cancel_right₀ _ hk.ne']
  rintro _ ⟨w,hw,hp,rfl⟩
  exact mediant _ _ _ h _ hw hp

end RhoFloor.Track76.Cuts
