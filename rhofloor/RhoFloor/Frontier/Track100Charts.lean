module

public import RhoFloor.Frontier.Track67Degree
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset
variable {M b p : ℕ}

/-- (J) is the syndrome form of hitting. The two groups use this same
equivalence separately. A simultaneous check uses the very same chart
for inverse ranking and for testing membership. -/
theorem joint_syndrome (G : Set (Cube b)) (A : Cube b → Cube M ≃ₗ[B] Cube M)
    (f : Cube M → Cube b) (C : Cube M →ₗ[B] Cube p) (D : Cube b →ₗ[B] Cube p)
    (weight : Cube M → ℕ) (w : ℕ) :
    (∀ s, ∃ x y, C x + D y = s ∧ y + f x ∈ G ∧ weight (A (y+f x) x) ≤ w) ↔
    (∀ s, ∃ l ∈ G, ∃ z, weight z ≤ w ∧
      C ((A l).symm z) + D (l + f ((A l).symm z)) = s) := by
  constructor
  · intro h s
    obtain ⟨x,y,e,mem,hit⟩ := h s
    exact ⟨_,mem,_,hit,by simpa [add_assoc] using e⟩
  intro h s
  obtain ⟨l,mem,z,light,e⟩ := h s
  exact ⟨_,_,e,by simpa [add_assoc] using mem,by simpa [add_assoc] using light⟩

theorem spike_atom {I : Type} [Fintype I] (mass X : I → ℝ) (a : I) (q d : ℕ) (budget : ℝ)
    (hq : 0 < q) (pos : ∀ i, 0 ≤ mass i)
    (spike : (2:ℝ)^d ≤ 2*q*X a) (moment : ∑ i, mass i*(X i)^2 ≤ budget) :
    mass a ≤ (2*(q:ℝ))^2 * budget / (2:ℝ)^(2*d) := by
  have single := (single_le_sum (f := fun i => mass i*(X i)^2)
    (fun i _ => mul_nonneg (pos i) (sq_nonneg _)) (mem_univ a)).trans moment
  rw [le_div_iff₀ (by positivity),mul_comm 2 d,pow_mul]
  calc
    _ ≤ mass a * (2*(q:ℝ)*X a)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) spike _) (pos _)
    _ = (2*(q:ℝ))^2*(mass a*(X a)^2) := by ring
    _ ≤ _ := by gcongr

theorem chart_exponents :
    1 + (5/4)*Real.log (46/100)/Real.log 2 < -(40/100) ∧
    35/100 < 1 + (5/4)*Real.log (70/100)/Real.log 2 := by
  have pos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have lo := Real.log_lt_log (by positivity)
    (by norm_num : (46/100:ℝ)^25 * 2^28 < 1)
  have hi := Real.log_lt_log (by norm_num)
    (by norm_num : (1:ℝ) < (70/100:ℝ)^25 * 2^13)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_one] at lo hi
  norm_num at lo hi
  constructor <;> field_simp <;> linarith

def evalEight (x : Finset (Fin M)) (u : Finset (Fin M)) : B :=
  if u.card = 8 ∧ u ⊆ x then 1 else 0

open scoped Classical in
def closureEight (S : Finset (Finset (Fin M))) :=
  univ.filter fun x => evalEight x ∈ span B (evalEight '' (S : Set (Finset (Fin M))))

theorem shattered_rank (S : Finset (Finset (Fin M))) (t : Finset (Fin M))
    (sh : (closureEight S).Shatters t) : t.card.choose 8 ≤ S.card := by
  classical
  let I := t.powersetCard 8
  have points (i : I) : ∃ x ∈ closureEight S, t ∩ x = i.val :=
    sh ((mem_powersetCard.mp i.property).1)
  choose x hx he using points
  have delta (i j : I) : evalEight (x i) j.val = if j = i then 1 else 0 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp j.property
    have iff : j.val ⊆ x i ↔ j = i := by
      constructor
      · intro h
        have le := subset_inter sub h
        rw [he] at le
        exact Subtype.ext (eq_of_subset_of_card_le le (by rw [sz,(mem_powersetCard.mp i.property).2]))
      rintro rfl
      exact (he j) ▸ (inter_subset_right (s₁ := t) (s₂ := x j))
    simp [evalEight,sz,iff]
  have li : LinearIndependent B (evalEight ∘ x) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq i
    simpa [sum_apply,delta] using congrFun eq i.val
  have inc : span B (Set.range (evalEight ∘ x)) ≤
      span B (evalEight '' (S : Set (Finset (Fin M)))) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := hx i
    unfold closureEight at h
    exact (mem_filter.mp h).2
  have le := finrank_mono inc
  rw [finrank_span_eq_card li,Fintype.card_coe] at le
  let v := fun s : S => evalEight s.val
  have ran : evalEight '' (S : Set (Finset (Fin M))) = Set.range v := by
    ext z; simp [v]
  rw [ran] at le
  simpa [I] using le.trans (finrank_range_le_card v)

theorem sauer_closure (S : Finset (Finset (Fin M))) (a : ℕ) (gap : S.card < (a+1).choose 8) :
    (closureEight S).card ≤ ∑ j ∈ range (a+1), M.choose j := by
  have vc : (closureEight S).vcDim ≤ a := by
    apply Finset.sup_le_iff.mpr
    intro t ht
    by_contra! lt
    exact gap.not_ge ((Nat.choose_le_choose _ lt).trans (shattered_rank S t (mem_shatterer.mp ht)))
  have le := (card_le_card_shatterer (closureEight S)).trans card_shatterer_le_sum_vcDim
  rw [Fintype.card_fin] at le
  exact le.trans (sum_le_sum_of_subset_of_nonneg (fun _ h => mem_range.mpr (Nat.lt_succ_of_le ((mem_Iic.mp h).trans vc))) (by intros; omega))

theorem degree_twelve (g h : Word (Cube 64)) (hg : g ∈ aff (coords id)^8)
    (hh : h ∈ aff (coords id)^4) :
    g*h ∈ aff (coords id)^12 ∧ ∑ x, (g*h) x = 0 := by
  have prod : g*h ∈ aff (coords id)^12 := by
    rw [show (12:ℕ) = 8+4 by decide,pow_add]
    exact Submodule.mul_mem_mul hg hh
  exact ⟨prod,low_sum prod (by simp)⟩

theorem corrected_miss {X L : Type} (f : X → L) (T : Set X) (G : Set L) (star : L)
    (light : L → X → Prop) (outside : star ∉ G) (label : ∀ x ∈ T, f x = star)
    (only : ∀ x, ∀ l ∈ G, light l x → x ∈ T) :
    ¬∃ x, f x ∈ G ∧ light (f x) x := by
  rintro ⟨x,hg,hx⟩
  exact outside (label x (only x _ hg hx) ▸ hg)

theorem chart_examples :
    (∃ mass X : Unit → ℝ, (∀ i, 0 ≤ mass i) ∧ (2:ℝ)^3 ≤ 2*2*X () ∧
      ∑ i, mass i*(X i)^2 ≤ 4) ∧
    (∃ T G : Set Bool, true ∉ G ∧ (∀ x ∈ T, x = true) ∧
      (∀ x, ∀ _l ∈ G, x = true → x ∈ T) ∧ (∀ l ∈ G, ∃ x ∈ T, x ≠ l)) ∧
    (1 : Word (Cube 64)) ∈ aff (coords id)^8 ∧
    (1 : Word (Cube 64)) ∈ aff (coords id)^4 := by
  refine ⟨⟨fun _ => 1,fun _ => 2,by norm_num⟩,⟨{true},{false},by simp⟩,?_,?_⟩
  all_goals exact one_le.mp (one_le_pow₀ (aff_one _))

end RhoFloor.Track100
