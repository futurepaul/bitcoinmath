module

public import RhoFloor.Frontier.Track87Cuts

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Finset
open scoped Classical

variable {V E I J : Type} [Fintype E] [Fintype I] [Fintype J]
variable (G : Pairs V E) (D : Pairs V I) {c : ℝ}

def load (C : J → Set V) := ∑ j, touch G (C j)
def excess (C : J → Set V) := (∑ j, forced G D (C j)) - Fintype.card I
def ratio (C : J → Set V) := (load G C - Fintype.card E) / excess G D C
def multiplicity (C : J → Set V) := load G C / Fintype.card E
def eta (c : ℝ) := c * Fintype.card I / Fintype.card E

private theorem quotient_floor {T m i a : ℝ} (hm : 0 < m) (ht : m < T)
    (hi : c*i ≤ m) (hd : 0 < a) (ha : c*a ≤ T-c*i) :
    c * ((T/m-1)/(T/m-c*i/m)) ≤ (T-m)/a := by
  rw [← sub_div,show T/m-1 = (T-m)/m by rw [sub_div,div_self hm.ne'],
    div_div_div_cancel_right₀ hm.ne',← mul_div_assoc,div_le_div_iff₀ (by linarith) hd]
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.le)]

variable [Fintype V]

theorem cover_wall (C : J → Set V) (hc : CutBound G D c)
    (hm : 0 < Fintype.card E) (ht : 1 < multiplicity G C) (hd : 0 < excess G D C) :
    eta (E := E) (I := I) c ≤ 1 ∧
    c*((multiplicity G C-1)/(multiplicity G C-eta (E := E) (I := I) c)) ≤ ratio G D C := by
  have hm' : (0:ℝ) < Fintype.card E := by exact_mod_cast hm
  have he := normalization G D hc
  have hs := sum_le_sum (s := univ) (fun j _ => subset_bound G D hc (C j))
  rw [← mul_sum] at hs
  exact ⟨(div_le_one hm').mpr he,quotient_floor hm' ((one_lt_div hm').mp ht)
    he hd (by unfold excess load; rw [mul_sub]; linarith)⟩

theorem half_wall (C : J → Set V) (hc : CutBound G D c) (h₀ : 0 ≤ c)
    (hm : 0 < Fintype.card E) (ht : 2 ≤ multiplicity G C) (hd : 0 < excess G D C) :
    c/2 ≤ ratio G D C := by
  obtain ⟨he,h⟩ := cover_wall G D C hc hm (by linarith) hd
  let a := eta (E := E) (I := I) c
  have ha : 0 ≤ a := by unfold a eta; positivity
  change a ≤ 1 at he
  apply le_trans _ h
  rw [← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by change 0 < multiplicity G C-a; linarith)]
  change c*(multiplicity G C-a) ≤ _
  nlinarith

theorem centered_wall (C : V → Set V) (hc : CutBound G D c) (h₀ : 0 ≤ c)
    (hm : 0 < Fintype.card E) (hC : ∀ v, v ∈ C v) (hd : 0 < excess G D C) :
    2 ≤ multiplicity G C ∧ c/2 ≤ ratio G D C := by
  have ht : 2 ≤ multiplicity G C := by
    rw [multiplicity,le_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < Fintype.card E)]
    have e := partition_touch G id
    simp only [crossing,id_eq,G.ne,ne_eq,not_false_eq_true,ite_true,sum_const,card_univ,
      nsmul_eq_mul,mul_one] at e
    have h : ∑ j, touch G {v | v = j} ≤ load G C := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro a _
      split
      · next h =>
        have hx : G.l a ∈ C j ∨ G.r a ∈ C j := by
          rcases h with hl|hr
          · exact .inl ((show G.l a = j from hl).symm ▸ hC j)
          exact .inr ((show G.r a = j from hr).symm ▸ hC j)
        rw [ite_eq_left hx]
      split <;> norm_num
    rw [e] at h
    linarith
  exact ⟨ht,half_wall G D C hc h₀ hm ht hd⟩

def size (S : Set V) : ℝ := ∑ v : V, if v ∈ S then 1 else 0

theorem degree_bound {d : ℝ} (hd : ∀ v, touch G {v} ≤ d) (S : Set V) :
    touch G S ≤ d * size S := by
  have h : (∑ v : V, if v ∈ S then touch G {v} else 0) ≤ d * size S := by
    rw [size,mul_sum]
    apply sum_le_sum
    intro v _
    split <;> simp [hd]
  apply le_trans _ h
  rw [← sum_filter]
  unfold touch
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  split
  · next he =>
    obtain ⟨v,hv,hh⟩ : ∃ v ∈ S, G.l e = v ∨ G.r e = v := by
      rcases he with he|he
      · exact ⟨_,he,.inl rfl⟩
      exact ⟨_,he,.inr rfl⟩
    apply le_trans _ (single_le_sum (fun _ _ => by split <;> norm_num)
      (mem_filter.mpr ⟨mem_univ _,hv⟩ : v ∈ univ.filter (· ∈ S)))
    simp [hh]
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem expander_wall (p : V → J) {d φ : ℝ} (hd : 0 < d) (he : ∀ v, touch G {v} ≤ d)
    (hφ : 0 ≤ φ) (expand : ∀ S : Set V, 2*size S ≤ Fintype.card V → φ*size S ≤ edgeCut G S)
    (hc : CutBound G D c) (h₀ : 0 ≤ c)
    (ha : 0 < excess G D (fun j => {v | p v = j})) :
    φ/(2*d)*c ≤ ratio G D (fun j => {v | p v = j}) := by
  let C (j : J) := {v | p v = j}
  let H j := φ*(c*forced G D (C j))-d*edgeCut G (C j)
  have small (j) (hj : 2*size (C j) ≤ Fintype.card V) : H j ≤ 0 := by
    apply sub_nonpos.mpr
    have h := (subset_bound G D hc (C j)).trans (degree_bound G he _)
    nlinarith only [mul_le_mul_of_nonneg_left h hφ,mul_le_mul_of_nonneg_left (expand _ hj) hd.le]
  have ub : (∑ j, H j) ≤ φ*(c*Fintype.card I) := by
    by_cases h : ∀ j, 2*size (C j) ≤ Fintype.card V
    · exact (sum_nonpos (fun j _ => small j (h j))).trans (by positivity)
    push Not at h
    obtain ⟨a,ha'⟩ := h
    have hl (j) (hj : j ≠ a) : H j ≤ 0 := by
      apply small
      have hi : size (C a)+size (C j) ≤ Fintype.card V := by
        unfold size C
        rw [← sum_add_distrib,← show (∑ _ : V, (1:ℝ)) = Fintype.card V by simp]
        apply sum_le_sum
        intro v _
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> norm_num
        exact hj (by simp_all)
      linarith
    rw [← sum_erase_add _ _ (mem_univ a)]
    have hh : (∑ j ∈ univ.erase a, H j) ≤ 0 :=
      sum_nonpos fun j hj => hl j (mem_erase.mp hj).1
    have hu : forced G D (C a) ≤ Fintype.card I := by
      rw [← show (∑ _ : I, (1:ℝ)) = Fintype.card I by simp]
      exact sum_le_sum fun _ _ => by split <;> norm_num
    have hn : 0 ≤ edgeCut G (C a) := sum_nonneg fun _ _ => by split <;> norm_num
    apply (add_le_of_nonpos_left hh).trans
    exact (sub_le_self _ (mul_nonneg hd.le hn)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu h₀) hφ)
  unfold H at ub
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at ub
  change φ*(c*_) - d*(∑ j, edgeCut G {v | p v = j}) ≤ _ at ub
  rw [partition_cuts] at ub
  rw [ratio,load,partition_touch,add_sub_cancel_left,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) ha]
  change φ*c*excess G D C ≤ _
  unfold excess
  linarith

end RhoFloor.Track87
